#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(_WIN32) && !defined(__wasi__)
#include <pthread.h>
#include <unistd.h>
#endif

#define KEEL_ASYNC_WORKER_STACK_SIZE (2u * 1024u * 1024u)

static void ready_push_internal(KeelRt *rt, KeelReadyAction act, bool credit_new);
static bool mpsc_push_counted(KeelExecState *exec, KeelMpscInbox *inbox, KeelMpscMsg *msg);
static void task_cancel_with_span(KeelRt *rt, KeelObjTask *task, KeelSpan at);

#include "keel_sched_internal.h"

/* ============================================================================
 * Per-Shard Wake Bell (Refcounted, Lost-Wakeup-Free)
 * ============================================================================ */

KeelShardWake *keel_shard_wake_create(void) {
    KeelShardWake *w = (KeelShardWake *)calloc(1, sizeof(KeelShardWake));
    if (!w) abort();
    keel_atomic_store_u32(&w->refs, 1u);
    w->wake_lock = keel_os_lock_alloc();
    w->wake_cv = keel_os_cv_alloc();
    return w;
}

KeelShardWake *keel_shard_wake_retain(KeelShardWake *w) {
    if (w) (void)keel_atomic_fetch_add_u32(&w->refs, 1u);
    return w;
}

void keel_shard_wake_release(KeelShardWake *w) {
    if (!w) return;
    if (keel_atomic_fetch_sub_u32(&w->refs, 1u) != 1u) return;
    keel_os_cv_free(w->wake_cv);
    keel_os_lock_free(w->wake_lock);
    w->wake_cv = NULL;
    w->wake_lock = NULL;
    free(w);
}

void keel_shard_wake_signal(KeelShardWake *w) {
    if (!w) return;
    keel_os_lock_acquire(w->wake_lock);
    w->pending = 1u;
    keel_os_cv_signal(w->wake_cv);
    keel_os_lock_release(w->wake_lock);
}

void keel_shard_wake_wait(KeelShardWake *w) {
    if (!w) return;
    keel_os_lock_acquire(w->wake_lock);
    while (!w->pending && !w->stopped) {
        keel_os_cv_wait(w->wake_cv, w->wake_lock);
    }
    w->pending = 0u;
    keel_os_lock_release(w->wake_lock);
}

void keel_shard_wake_stop(KeelShardWake *w) {
    if (!w) return;
    keel_os_lock_acquire(w->wake_lock);
    w->stopped = 1u;
    w->pending = 1u;
    keel_os_cv_broadcast(w->wake_cv);
    keel_os_lock_release(w->wake_lock);
}

/* ============================================================================
 * Ready Queue & Task Waiter Helpers
 * ============================================================================ */

static void ready_push_internal(KeelRt *rt, KeelReadyAction act, bool credit_new) {
    if (credit_new && rt && rt->exec) {
        KeelExecState *exec = rt->exec;
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->mt_active != 0u) {
            act.counted_work = 1u;
            exec->q_pending_work++;
            exec->q_epoch++;
            exec->q_candidate_epoch = 0u;
        }
        keel_os_lock_release(exec->sched_lock);
    }
    if (rt->ready_len == rt->ready_cap) {
        size_t new_cap = rt->ready_cap ? rt->ready_cap * 2 : 32;
        KeelReadyAction *nb = (KeelReadyAction *)malloc(new_cap * sizeof(KeelReadyAction));
        if (!nb) abort();
        for (size_t i = 0; i < rt->ready_len; i++) {
            nb[i] = rt->ready_buf[(rt->ready_head + i) % rt->ready_cap];
        }
        free(rt->ready_buf);
        rt->ready_buf = nb;
        rt->ready_head = 0;
        rt->ready_cap = new_cap;
    }
    size_t tail = (rt->ready_head + rt->ready_len) % rt->ready_cap;
    rt->ready_buf[tail] = act;
    rt->ready_len++;
}

static void ready_push(KeelRt *rt, KeelReadyAction act) {
    ready_push_internal(rt, act, true);
}

static KeelReadyAction ready_pop(KeelRt *rt) {
    KeelReadyAction act = rt->ready_buf[rt->ready_head];
    rt->ready_head = (rt->ready_head + 1) % rt->ready_cap;
    rt->ready_len--;
    if (act.counted_work && rt && rt->exec) {
        KeelExecState *exec = rt->exec;
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->q_pending_work > 0u) exec->q_pending_work--;
        exec->q_epoch++;
        keel_os_lock_release(exec->sched_lock);
        act.counted_work = 0u;
    }
    return act;
}

static void waiter_list_append(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    node->prev = *tail;
    node->next = NULL;
    if (*tail) (*tail)->next = node;
    else *head = node;
    *tail = node;
}

static void waiter_list_unlink(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    if (node->prev) node->prev->next = node->next;
    else *head = node->next;
    if (node->next) node->next->prev = node->prev;
    else *tail = node->prev;
    node->prev = NULL;
    node->next = NULL;
}

/* Under the owning shared object's lock: detach all waiters and clear tok->node
 * BEFORE unlocking so concurrent cancellation never sees or frees a detached node. */
KeelWaitNode *keel_waiter_list_detach_all_locked(KeelWaitNode **head, KeelWaitNode **tail) {
    KeelWaitNode *list = *head;
    *head = NULL;
    *tail = NULL;
    for (KeelWaitNode *n = list; n != NULL; n = n->next) {
        if (n->token) n->token->node = NULL;
    }
    return list;
}

static bool mpsc_push_counted(KeelExecState *exec, KeelMpscInbox *inbox, KeelMpscMsg *msg) {
    bool credited = false;
    if (exec) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->mt_active != 0u) {
            msg->counted_work = 1u;
            exec->q_pending_work++;
            exec->q_epoch++;
            exec->q_candidate_epoch = 0u;
            credited = true;
        }
        keel_os_lock_release(exec->sched_lock);
    }
    bool ok = keel_mpsc_push_msg(inbox, msg);
    if (!ok && credited) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->q_pending_work > 0u) exec->q_pending_work--;
        exec->q_epoch++;
        keel_os_lock_release(exec->sched_lock);
    }
    return ok;
}

/* ============================================================================
 * Gamma Phase 3: Global Quiescence, Shard Roster, Reactor & Worker Threads
 * ============================================================================ */

static void exec_all_shards_add_locked(KeelExecState *exec, KeelRt *rt) {
    for (size_t i = 0; i < exec->all_shards_len; i++) {
        if (exec->all_shards[i] == rt) return;
    }
    if (exec->all_shards_len == exec->all_shards_cap) {
        size_t nc = exec->all_shards_cap ? exec->all_shards_cap * 2u : 16u;
        KeelRt **na = (KeelRt **)realloc(exec->all_shards, nc * sizeof(KeelRt *));
        if (!na) abort();
        exec->all_shards = na;
        exec->all_shards_cap = nc;
    }
    exec->all_shards[exec->all_shards_len++] = rt;
}

static void exec_all_shards_remove_locked(KeelExecState *exec, KeelRt *rt) {
    for (size_t i = 0; i < exec->all_shards_len; i++) {
        if (exec->all_shards[i] == rt) {
            exec->all_shards[i] = exec->all_shards[--exec->all_shards_len];
            return;
        }
    }
}

static void sched_push_deadlock_to_root(KeelExecState *exec) {
    if (!exec || !exec->root_rt || !exec->root_rt->inbox) {
        if (exec) {
            keel_os_lock_acquire(exec->sched_lock);
            if (exec->q_pending_work > 0u) exec->q_pending_work--;
            exec->q_epoch++;
            keel_os_lock_release(exec->sched_lock);
        }
        return;
    }
    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = KEEL_MPSC_DEADLOCK;
    msg->counted_work = 1u; /* credit was already reserved by Phase 2 commit */
    if (!keel_mpsc_push_msg(exec->root_rt->inbox, msg)) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->q_pending_work > 0u) exec->q_pending_work--;
        exec->q_epoch++;
        keel_os_lock_release(exec->sched_lock);
    }
}

void keel_sched_q_external_inc(KeelExecState *exec) {
    if (!exec) return;
    keel_os_lock_acquire(exec->sched_lock);
    if (exec->mt_active != 0u) {
        exec->q_external++;
        exec->q_epoch++;
        exec->q_candidate_epoch = 0u;
    }
    keel_os_lock_release(exec->sched_lock);
}

void keel_sched_q_external_dec(KeelExecState *exec, uint64_t n) {
    if (!exec || n == 0u) return;
    keel_os_lock_acquire(exec->sched_lock);
    if (exec->mt_active != 0u) {
        if (exec->q_external >= n) exec->q_external -= n;
        else exec->q_external = 0u;
        exec->q_epoch++;
        exec->q_candidate_epoch = 0u;
    }
    keel_os_lock_release(exec->sched_lock);
}

void keel_sched_q_reactor_wake_token(KeelExecState *exec, KeelWaitToken *tok, bool had_external_credit) {
    if (!tok) return;
    if (!keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
        if (had_external_credit && exec) keel_sched_q_external_dec(exec, 1u);
        keel_token_release(tok);
        return;
    }
    bool mt = false;
    if (exec) {
        keel_os_lock_acquire(exec->sched_lock);
        mt = (exec->mt_active != 0u);
        if (mt) {
            if (had_external_credit && exec->q_external > 0u) exec->q_external--;
            exec->q_pending_work++;
            exec->q_epoch++;
            exec->q_candidate_epoch = 0u;
        }
        keel_os_lock_release(exec->sched_lock);
    }
    if (!mt && exec && tok->owner_rt == exec->root_rt) {
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.counted_work = 0u;
        act.task = tok->task;
        act.token = tok; /* transfers reactor's ref */
        act.resume_val = keel_val_unit();
        ready_push_internal(exec->root_rt, act, false);
        return;
    }
    if (!tok->inbox) {
        if (mt && exec) {
            keel_os_lock_acquire(exec->sched_lock);
            if (exec->q_pending_work > 0u) exec->q_pending_work--;
            exec->q_epoch++;
            keel_os_lock_release(exec->sched_lock);
        }
        keel_token_release(tok);
        return;
    }
    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = KEEL_MPSC_NET_WAKE;
    msg->counted_work = mt ? 1u : 0u;
    msg->expected_gen = tok->gen;
    msg->tok = tok; /* transfers reactor's ref */
    if (!keel_mpsc_push_msg(tok->inbox, msg) && mt && exec) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->q_pending_work > 0u) exec->q_pending_work--;
        exec->q_epoch++;
        keel_os_lock_release(exec->sched_lock);
    }
}

void keel_sched_q_reactor_idle_check(KeelExecState *exec) {
    if (!exec) return;
    bool commit_dl = false;
    keel_os_lock_acquire(exec->sched_lock);
    if (exec->mt_active != 0u && exec->q_root_done == 0u && exec->q_deadlock_committed == 0u &&
        exec->q_candidate_epoch != 0u && exec->q_candidate_epoch == exec->q_epoch &&
        exec->reactor_ack_epoch != exec->q_candidate_epoch &&
        exec->q_active == 0u && exec->q_pending_work == 0u && exec->q_external == 0u) {
        if (!keel_reactor_has_waiters_exec(exec)) {
            exec->reactor_ack_epoch = exec->q_candidate_epoch;
            exec->q_ack_count++;
            if (exec->q_ack_count >= exec->q_participant_count) {
                exec->q_deadlock_committed = 1u;
                exec->q_pending_work++;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
                commit_dl = true;
            }
        }
    }
    keel_os_lock_release(exec->sched_lock);
    if (commit_dl) {
        sched_push_deadlock_to_root(exec);
    }
}

static bool shard_idle_quiescence_step(KeelRt *rt, bool is_root) {
    KeelExecState *exec = rt->exec;
    KeelShardWake *wakes_stack[64];
    KeelShardWake **wakes = wakes_stack;
    size_t wake_count = 0u;
    bool ring_reactor = false;
    bool commit_dl = false;
    bool should_sleep = true;

    keel_os_lock_acquire(exec->sched_lock);
    if (rt->q_in_active) {
        if (exec->q_active > 0u) exec->q_active--;
        rt->q_in_active = 0u;
        exec->q_epoch++;
        exec->q_candidate_epoch = 0u;
    }

    /* Check exit condition before sleeping */
    if (is_root) {
        if (!rt->root_task || rt->root_task->done || rt->has_fatal) {
            keel_os_lock_release(exec->sched_lock);
            return false;
        }
    } else if (rt->owner_pool) {
        uint32_t pc = keel_atomic_load_u32(&rt->owner_pool->closed);
        if (pc >= 2u || (pc == 1u && rt->active_tasks_head == NULL &&
                         rt->ready_len == 0u && keel_atomic_load_u32(&rt->inbox->approx_len) == 0u)) {
            keel_os_lock_release(exec->sched_lock);
            return false;
        }
    } else if (exec->workers_stop != 0u) {
        keel_os_lock_release(exec->sched_lock);
        return false;
    }

    /* Re-check inbox under sched_lock before considering quiescence/sleep */
    if ((rt->inbox && keel_atomic_load_u32(&rt->inbox->approx_len) != 0u) || rt->ready_len > 0u) {
        exec->q_active++;
        rt->q_in_active = 1u;
        exec->q_epoch++;
        exec->q_candidate_epoch = 0u;
        keel_os_lock_release(exec->sched_lock);
        return true;
    }

    /* Two-phase global quiescence check */
    if (exec->q_root_done == 0u && exec->q_deadlock_committed == 0u &&
        exec->q_active == 0u && exec->q_pending_work == 0u && exec->q_external == 0u) {
        if (exec->q_candidate_epoch != exec->q_epoch) {
            /* Phase 1: open candidate epoch, self-ack, broadcast wake to all other participants */
            exec->q_candidate_epoch = exec->q_epoch;
            exec->q_ack_count = 1u;
            rt->q_ack_epoch = exec->q_candidate_epoch;
            if (exec->q_ack_count >= exec->q_participant_count) {
                exec->q_deadlock_committed = 1u;
                exec->q_pending_work++;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
                commit_dl = true;
                should_sleep = false;
            } else {
                if (exec->all_shards_len > 64u) {
                    wakes = (KeelShardWake **)malloc(exec->all_shards_len * sizeof(KeelShardWake *));
                    if (!wakes) abort();
                }
                for (size_t i = 0; i < exec->all_shards_len; i++) {
                    KeelRt *other = exec->all_shards[i];
                    if (other && other != rt && other->wake) {
                        wakes[wake_count++] = keel_shard_wake_retain(other->wake);
                    }
                }
                ring_reactor = (exec->reactor_running != 0u && exec->reactor != NULL);
            }
        } else if (rt->q_ack_epoch != exec->q_candidate_epoch) {
            /* Phase 2: ack candidate epoch; commit deadlock when all participants acked */
            rt->q_ack_epoch = exec->q_candidate_epoch;
            exec->q_ack_count++;
            if (exec->q_ack_count >= exec->q_participant_count) {
                exec->q_deadlock_committed = 1u;
                exec->q_pending_work++;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
                commit_dl = true;
                should_sleep = false;
            }
        }
    }
    keel_os_lock_release(exec->sched_lock);

    for (size_t i = 0; i < wake_count; i++) {
        keel_shard_wake_signal(wakes[i]);
        keel_shard_wake_release(wakes[i]);
    }
    if (wakes != wakes_stack) free(wakes);
    if (ring_reactor) keel_reactor_wake(exec->reactor);
    if (commit_dl) {
        sched_push_deadlock_to_root(exec);
        return true;
    }
    if (should_sleep) {
        keel_shard_wake_wait(rt->wake);
    }
    return true;
}

static void shard_run_ready_one(KeelRt *rt) {
    KeelReadyAction act = ready_pop(rt);
    if (act.kind == KEEL_ACT_LAUNCH || act.kind == KEEL_ACT_RESUME) {
        bool run = act.token && keel_atomic_load_u32(&act.token->runnable) != 0u && !act.task->done;
        if (run) {
            keel_atomic_store_u32(&act.token->runnable, 0u);
            if (act.task->active_wait == act.token) {
                act.task->active_wait = NULL;
                keel_token_release_on(rt, act.token);
            }
        }
        if (act.token) keel_token_release_on(rt, act.token);
        if (run) {
            bool resume = (act.kind == KEEL_ACT_RESUME);
            keel_sched_drive_task(rt, act.task, resume, act.resume_val, NULL);
        }
    } else if (act.kind == KEEL_ACT_INTERRUPT) {
        if (!act.task->done) {
            keel_sched_drive_task(rt, act.task, false, keel_val_unit(), act.cancel_err);
        }
    }
}

#if !defined(__wasi__)
#if defined(_WIN32)
static DWORD WINAPI shard_worker_thread_entry(LPVOID arg) {
#else
static void *shard_worker_thread_entry(void *arg) {
#endif
    KeelRt *rt = (KeelRt *)arg;
    KeelExecState *exec = rt->exec;
    for (;;) {
        if (rt->ready_len == 0u && (!rt->inbox || keel_atomic_load_u32(&rt->inbox->approx_len) == 0u)) {
            if (!shard_idle_quiescence_step(rt, false)) break;
            continue;
        }
        if (!rt->q_in_active) {
            keel_os_lock_acquire(exec->sched_lock);
            if (!rt->q_in_active) {
                exec->q_active++;
                rt->q_in_active = 1u;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
            }
            keel_os_lock_release(exec->sched_lock);
        }
        if (rt->inbox && keel_atomic_load_u32(&rt->inbox->approx_len) != 0u) {
            (void)keel_sched_drain_inbox(rt);
        }
        if (rt->ready_len > 0u) {
            shard_run_ready_one(rt);
        }
        if (rt->has_fatal) {
            /* Propagate fatal failure to root shard, stop workers, and wake all peers. */
            const char *fmsg = (rt->fatal_failure && rt->fatal_failure->primary)
                                   ? rt->fatal_failure->primary->data
                                   : "worker shard fatal error";
            KeelShardWake *wakes_stack[64];
            KeelShardWake **wakes = wakes_stack;
            size_t wake_count = 0u;
            keel_os_lock_acquire(exec->sched_lock);
            if (exec->fatal_seen == 0u) {
                exec->fatal_seen = 1u;
                size_t flen = strlen(fmsg);
                char *fcopy = (char *)malloc(flen + 1u);
                if (fcopy) {
                    memcpy(fcopy, fmsg, flen + 1u);
                    free(exec->fatal_msg);
                    exec->fatal_msg = fcopy;
                }
            }
            exec->workers_stop = 1u;
            exec->q_candidate_epoch = 0u;
            exec->q_epoch++;
            if (exec->all_shards_len > 64u) {
                wakes = (KeelShardWake **)malloc(exec->all_shards_len * sizeof(KeelShardWake *));
                if (!wakes) abort();
            }
            for (size_t i = 0; i < exec->all_shards_len; i++) {
                KeelRt *other = exec->all_shards[i];
                if (other && other != rt && other->wake) {
                    wakes[wake_count++] = keel_shard_wake_retain(other->wake);
                }
            }
            keel_os_lock_release(exec->sched_lock);
            for (size_t i = 0; i < wake_count; i++) {
                keel_shard_wake_signal(wakes[i]);
                keel_shard_wake_release(wakes[i]);
            }
            if (wakes != wakes_stack) free(wakes);
            break;
        }
    }
    /* Retire this worker shard's quiescence participation exactly once on exit (Astra #7). */
    KeelShardWake *rw_exit = NULL;
    keel_os_lock_acquire(exec->sched_lock);
    if (rt->q_in_active) {
        if (exec->q_active > 0u) exec->q_active--;
        rt->q_in_active = 0u;
    }
    if (rt->q_participating) {
        rt->q_participating = 0u;
        if (exec->q_participant_count > 0u) exec->q_participant_count--;
        exec_all_shards_remove_locked(exec, rt);
        exec->q_candidate_epoch = 0u;
        if (exec->root_rt && exec->root_rt->wake) {
            rw_exit = keel_shard_wake_retain(exec->root_rt->wake);
        }
    }
    exec->q_epoch++;
    keel_os_lock_release(exec->sched_lock);
    if (rw_exit) {
        keel_shard_wake_signal(rw_exit);
        keel_shard_wake_release(rw_exit);
    }
#if defined(_WIN32)
    return 0;
#else
    return NULL;
#endif
}

#if defined(_WIN32)
static DWORD WINAPI reactor_thread_entry(LPVOID arg) {
    keel_reactor_thread_main((KeelExecState *)arg);
    return 0;
}
#else
static void *reactor_thread_entry(void *arg) {
    keel_reactor_thread_main((KeelExecState *)arg);
    return NULL;
}
#endif
#endif /* !__wasi__ */

static bool exec_start_reactor_thread_locked(KeelExecState *exec) {
#if defined(__wasi__)
    (void)exec;
    return false;
#else
    if (!exec || !exec->reactor || exec->reactor_running != 0u) return exec && exec->reactor_running != 0u;
    exec->reactor_stop = 0u;
    exec->reactor_ack_epoch = 0u;
#if defined(_WIN32)
    HANDLE *hp = (HANDLE *)malloc(sizeof(HANDLE));
    if (!hp) abort();
    *hp = CreateThread(NULL, KEEL_ASYNC_WORKER_STACK_SIZE, reactor_thread_entry, exec, 0, NULL);
    if (*hp == NULL) {
        free(hp);
        return false;
    }
    exec->reactor_thread = hp;
#else
    pthread_t *tp = (pthread_t *)malloc(sizeof(pthread_t));
    if (!tp) abort();
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) {
        free(tp);
        return false;
    }
    if (pthread_attr_setstacksize(&attr, KEEL_ASYNC_WORKER_STACK_SIZE) != 0) {
        pthread_attr_destroy(&attr);
        free(tp);
        return false;
    }
    int rc = pthread_create(tp, &attr, reactor_thread_entry, exec);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        free(tp);
        return false;
    }
    exec->reactor_thread = tp;
#endif
    exec->reactor_running = 1u;
    exec->q_participant_count++;
    return true;
#endif
}

bool keel_exec_ensure_mt(KeelRt *rt, bool need_workers, bool need_reactor) {
#if defined(__wasi__)
    (void)rt; (void)need_workers; (void)need_reactor;
    return false;
#else
    if (!rt || !rt->exec) return false;
    KeelExecState *exec = rt->exec;
    KeelRt *root = exec->root_rt ? exec->root_rt : rt;

    keel_os_lock_acquire(exec->sched_lock);
    if (exec->mt_active == 0u) {
        /* Atomically snapshot existing root ready_buf, inbox, and reactor waiters. */
        uint64_t pending = 0u;
        for (size_t i = 0; i < root->ready_len; i++) {
            size_t idx = (root->ready_head + i) % root->ready_cap;
            if (!root->ready_buf[idx].counted_work) {
                root->ready_buf[idx].counted_work = 1u;
                pending++;
            }
        }
        if (root->inbox) {
            keel_os_lock_acquire(root->inbox->os_lock);
            for (KeelMpscMsg *m = root->inbox->head; m != NULL; m = m->next) {
                if (!m->counted_work) {
                    m->counted_work = 1u;
                    pending++;
                }
            }
            keel_os_lock_release(root->inbox->os_lock);
        }
        uint64_t ext = (uint64_t)keel_reactor_active_waiters_exec(exec);
        exec->q_active = (rt->current_task != NULL) ? 1u : 0u;
        rt->q_in_active = (rt->current_task != NULL) ? 1u : 0u;
        exec->q_pending_work = pending;
        exec->q_external = ext;
        exec->q_epoch = (exec->q_epoch == 0u) ? 1u : (exec->q_epoch + 1u);
        root->q_ack_epoch = 0u;
        root->q_participating = 1u;
        exec->q_candidate_epoch = 0u;
        exec->q_ack_count = 0u;
        exec->q_root_done = 0u;
        exec->q_deadlock_committed = 0u;
        exec->workers_stop = 0u;
        exec->fatal_seen = 0u;
        exec->q_participant_count = 1u;
        exec_all_shards_add_locked(exec, root);
        if (!exec->shards) {
            exec->shards = (KeelRt **)calloc(1, sizeof(KeelRt *));
            if (!exec->shards) abort();
            exec->shards[0] = root;
            exec->shard_count = 1u;
        }
        exec->mt_active = 1u;
    }

    bool spawn_reactor = (need_reactor || exec->reactor != NULL) && (exec->reactor_running == 0u);
    if (spawn_reactor && !exec->reactor) {
        exec->reactor = keel_reactor_create(exec);
    }
    bool reactor_ok = true;
    if (spawn_reactor) {
        reactor_ok = (exec->reactor != NULL) && exec_start_reactor_thread_locked(exec);
        if (need_reactor && !reactor_ok) {
            /* If we cannot run the dedicated reactor thread, fail closed so root can fall back. */
            if (exec->started_workers == 0u && exec->total_live_shards == 1u) {
                exec->mt_active = 0u;
                exec->q_participant_count = 0u;
                root->q_participating = 0u;
                root->q_in_active = 0u;
                exec->all_shards_len = 0u;
            }
            keel_os_lock_release(exec->sched_lock);
            return false;
        }
    }

    uint32_t want_workers = 0u;
    if (need_workers && exec->configured_threads > 1u && exec->shard_count == 1u && exec->workers_stop == 0u) {
        uint32_t target = exec->configured_threads;
        if (target > KEEL_ASYNC_MAX_THREADS) target = KEEL_ASYNC_MAX_THREADS;
        if (exec->total_live_shards < KEEL_ASYNC_POOL_MAX_TOTAL_SHARDS) {
            uint32_t avail = KEEL_ASYNC_POOL_MAX_TOTAL_SHARDS - exec->total_live_shards;
            want_workers = target - 1u;
            if (want_workers > avail) want_workers = avail;
        }
        if (want_workers > 0u) {
            exec->total_live_shards += want_workers;
            /* Reserve shard_count temporarily so concurrent callers don't double-boot */
            exec->shard_count = 1u + want_workers;
        }
    }
    keel_os_lock_release(exec->sched_lock);

    if (want_workers == 0u) return true;

    KeelRt **new_shards = (KeelRt **)calloc(1u + want_workers, sizeof(KeelRt *));
    if (!new_shards) abort();
    new_shards[0] = root;
#if defined(_WIN32)
    HANDLE *ths = (HANDLE *)calloc(want_workers, sizeof(HANDLE));
#else
    pthread_t *ths = (pthread_t *)calloc(want_workers, sizeof(pthread_t));
#endif
    if (!ths) abort();

    uint32_t created = 0u;
    char ebuf[128];
    for (uint32_t i = 0; i < want_workers; i++) {
        ebuf[0] = '\0';
        KeelRt *s = keel_shard_rt_create(exec, root, ebuf, sizeof(ebuf));
        if (!s) break;
        s->is_worker_shard = 1u;
        new_shards[1u + created] = s;
        created++;
    }

    uint32_t started = 0u;
    keel_os_lock_acquire(exec->sched_lock);
    for (uint32_t i = 0; i < created; i++) {
        new_shards[1u + i]->q_participating = 1u;
        exec_all_shards_add_locked(exec, new_shards[1u + i]);
    }
    exec->q_participant_count += created;
    keel_os_lock_release(exec->sched_lock);

    for (uint32_t i = 0; i < created; i++) {
#if defined(_WIN32)
        HANDLE h = CreateThread(NULL, KEEL_ASYNC_WORKER_STACK_SIZE,
                                shard_worker_thread_entry, new_shards[1u + i], 0, NULL);
        if (h == NULL) break;
        ths[started++] = h;
#else
        pthread_attr_t attr;
        if (pthread_attr_init(&attr) != 0) break;
        if (pthread_attr_setstacksize(&attr, KEEL_ASYNC_WORKER_STACK_SIZE) != 0) {
            pthread_attr_destroy(&attr);
            break;
        }
        int rc = pthread_create(&ths[started], &attr, shard_worker_thread_entry, new_shards[1u + i]);
        pthread_attr_destroy(&attr);
        if (rc != 0) break;
        started++;
#endif
    }

    /* Clean up any created-but-unstarted shards */
    if (started < created) {
        keel_os_lock_acquire(exec->sched_lock);
        for (uint32_t i = started; i < created; i++) {
            new_shards[1u + i]->q_participating = 0u;
            exec_all_shards_remove_locked(exec, new_shards[1u + i]);
        }
        exec->q_participant_count -= (created - started);
        keel_os_lock_release(exec->sched_lock);
        for (uint32_t i = started; i < created; i++) {
            keel_rt_destroy(new_shards[1u + i]);
            new_shards[1u + i] = NULL;
        }
    }

    keel_os_lock_acquire(exec->sched_lock);
    free(exec->shards);
    exec->shards = new_shards;
    exec->shard_count = 1u + started;
    exec->started_workers = started;
    exec->worker_threads = (started > 0u) ? (void *)ths : NULL;
    exec->total_live_shards -= (want_workers - started);
    exec->q_candidate_epoch = 0u;
    keel_os_lock_release(exec->sched_lock);

    if (started == 0u) free(ths);
    return true;
#endif
}

void keel_exec_shutdown_workers(KeelExecState *exec) {
#if defined(__wasi__)
    (void)exec;
#else
    if (!exec || !exec->sched_lock) return;
    KeelShardWake *wakes_stack[64];
    KeelShardWake **wakes = wakes_stack;
    size_t wake_count = 0u;
    uint32_t n_workers = 0u;
    void *wthreads = NULL;
    KeelRt **old_shards = NULL;
    uint32_t old_scount = 0u;
    bool join_reactor = false;
    void *rthread = NULL;
    KeelReactor *reactor = NULL;

    keel_os_lock_acquire(exec->sched_lock);
    exec->q_root_done = 1u;
    exec->workers_stop = 1u;
    exec->q_candidate_epoch = 0u;
    n_workers = exec->started_workers;
    wthreads = exec->worker_threads;
    exec->started_workers = 0u;
    exec->worker_threads = NULL;
    old_shards = exec->shards;
    old_scount = exec->shard_count;
    exec->shards = NULL;
    exec->shard_count = 1u;

    if (old_shards && old_scount > 1u) {
        if (old_scount > 64u) {
            wakes = (KeelShardWake **)malloc(old_scount * sizeof(KeelShardWake *));
            if (!wakes) abort();
        }
        for (uint32_t i = 1u; i < old_scount; i++) {
            if (old_shards[i]) {
                exec_all_shards_remove_locked(exec, old_shards[i]);
                if (old_shards[i]->wake) {
                    wakes[wake_count++] = keel_shard_wake_retain(old_shards[i]->wake);
                }
            }
        }
    }
    keel_os_lock_release(exec->sched_lock);

    for (size_t i = 0; i < wake_count; i++) {
        keel_shard_wake_stop(wakes[i]);
        keel_shard_wake_release(wakes[i]);
    }
    if (wakes != wakes_stack) free(wakes);

    if (wthreads && n_workers > 0u) {
#if defined(_WIN32)
        HANDLE *ths = (HANDLE *)wthreads;
        for (uint32_t i = 0; i < n_workers; i++) {
            if (ths[i]) {
                DWORD wrc = WaitForSingleObject(ths[i], INFINITE);
                if (wrc != WAIT_OBJECT_0) abort();
                CloseHandle(ths[i]);
            }
        }
#else
        pthread_t *ths = (pthread_t *)wthreads;
        for (uint32_t i = 0; i < n_workers; i++) {
            if (pthread_join(ths[i], NULL) != 0) abort();
        }
#endif
        free(wthreads);
    }

    /* Now stop and join the dedicated reactor thread */
    keel_os_lock_acquire(exec->sched_lock);
    exec->reactor_stop = 1u;
    join_reactor = (exec->reactor_running != 0u);
    rthread = exec->reactor_thread;
    reactor = exec->reactor;
    exec->reactor_running = 0u;
    exec->reactor_thread = NULL;
    keel_os_lock_release(exec->sched_lock);

    if (reactor) keel_reactor_wake(reactor);
    if (join_reactor && rthread) {
#if defined(_WIN32)
        HANDLE *hp = (HANDLE *)rthread;
        if (*hp) {
            DWORD wrc = WaitForSingleObject(*hp, INFINITE);
            if (wrc != WAIT_OBJECT_0) abort();
            CloseHandle(*hp);
        }
#else
        pthread_t *tp = (pthread_t *)rthread;
        if (pthread_join(*tp, NULL) != 0) abort();
#endif
        free(rthread);
    }

    /* Destroy root worker shard runtimes now that all threads have joined */
    if (old_shards) {
        for (uint32_t i = 1u; i < old_scount; i++) {
            if (old_shards[i]) {
                keel_rt_destroy(old_shards[i]);
            }
        }
        free(old_shards);
    }

    keel_os_lock_acquire(exec->sched_lock);
    exec->mt_active = 0u;
    exec->q_active = 0u;
    exec->q_pending_work = 0u;
    exec->q_external = 0u;
    exec->q_candidate_epoch = 0u;
    exec->q_ack_count = 0u;
    exec->q_participant_count = 0u;
    exec->q_root_done = 0u;
    exec->q_deadlock_committed = 0u;
    exec->workers_stop = 0u;
    exec->reactor_stop = 0u;
    exec->all_shards_len = 0u;
    exec->total_live_shards = 1u;
    if (exec->root_rt) {
        exec->root_rt->q_in_active = 0u;
        exec->root_rt->q_participating = 0u;
    }
    keel_os_lock_release(exec->sched_lock);
#endif
}

/* ============================================================================
 * Gamma Phase 3: Local Pool Group (async.pool Option B: Shared Executor)
 * ============================================================================ */

KeelPoolGroup *keel_pool_retain(KeelPoolGroup *pool) {
    if (pool) (void)keel_atomic_fetch_add_u32(&pool->refs, 1u);
    return pool;
}

void keel_pool_shutdown(KeelPoolGroup *pool) {
#if defined(__wasi__)
    if (pool) keel_atomic_store_u32(&pool->closed, 2u);
#else
    if (!pool || !pool->exec) return;
    KeelExecState *exec = pool->exec;
    uint32_t prev_closed = keel_atomic_load_u32(&pool->closed);
    if (prev_closed == 2u && pool->started_workers == 0u) return;
    keel_atomic_store_u32(&pool->closed, (exec->workers_stop || (exec->root_rt && exec->root_rt->has_fatal)) ? 2u : 1u);

    uint32_t started = 0u;
    void *wthreads = NULL;
    KeelRt **workers = NULL;
    uint32_t wcount = 0u;
    KeelShardWake *wakes_stack[64];
    KeelShardWake **wakes = wakes_stack;
    size_t wake_count = 0u;

    keel_os_lock_acquire(exec->sched_lock);
    started = pool->started_workers;
    wthreads = pool->worker_threads;
    workers = pool->workers;
    wcount = pool->worker_count;
    pool->started_workers = 0u;
    pool->worker_threads = NULL;
    pool->workers = NULL;
    pool->worker_count = 0u;
    pool->shard_count = 1u;
    exec->q_candidate_epoch = 0u;
    if (workers && started > 0u) {
        if (started > 64u) {
            wakes = (KeelShardWake **)malloc(started * sizeof(KeelShardWake *));
            if (!wakes) abort();
        }
        for (uint32_t i = 0; i < started; i++) {
            if (workers[i] && workers[i]->wake) {
                wakes[wake_count++] = keel_shard_wake_retain(workers[i]->wake);
            }
        }
    }
    keel_os_lock_release(exec->sched_lock);

    for (size_t i = 0; i < wake_count; i++) {
        keel_shard_wake_signal(wakes[i]);
        keel_shard_wake_release(wakes[i]);
    }
    if (wakes != wakes_stack) free(wakes);

    if (wthreads && started > 0u) {
#if defined(_WIN32)
        HANDLE *ths = (HANDLE *)wthreads;
        for (uint32_t i = 0; i < started; i++) {
            if (ths[i]) {
                DWORD wrc = WaitForSingleObject(ths[i], INFINITE);
                if (wrc != WAIT_OBJECT_0) abort();
                CloseHandle(ths[i]);
            }
        }
#else
        pthread_t *ths = (pthread_t *)wthreads;
        for (uint32_t i = 0; i < started; i++) {
            if (pthread_join(ths[i], NULL) != 0) abort();
        }
#endif
        free(wthreads);
    }

    if (started > 0u) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->total_live_shards >= started) exec->total_live_shards -= started;
        else exec->total_live_shards = 1u;
        exec->q_candidate_epoch = 0u;
        keel_os_lock_release(exec->sched_lock);
    }

    if (workers) {
        for (uint32_t i = 0; i < wcount; i++) {
            if (workers[i]) {
                workers[i]->owner_pool = NULL;
                keel_rt_destroy(workers[i]);
            }
        }
        free(workers);
    }
    keel_atomic_store_u32(&pool->closed, 2u);
#endif
}

void keel_pool_release(KeelPoolGroup *pool) {
    if (!pool) return;
    if (keel_atomic_fetch_sub_u32(&pool->refs, 1u) != 1u) return;
    keel_pool_shutdown(pool);
    free(pool);
}

static KeelPoolGroup *pool_group_create(KeelRt *caller_rt, uint32_t requested_threads) {
    KeelPoolGroup *pool = (KeelPoolGroup *)calloc(1, sizeof(KeelPoolGroup));
    if (!pool) abort();
    keel_atomic_store_u32(&pool->refs, 1u);
    keel_atomic_store_u32(&pool->closed, 0u);
    pool->exec = caller_rt->exec;
    pool->owner_rt = caller_rt;
    pool->shard_count = 1u;
#if defined(__wasi__)
    (void)requested_threads;
    return pool;
#else
    if (requested_threads <= 1u || !caller_rt->exec) return pool;
    if (requested_threads > KEEL_ASYNC_MAX_THREADS) requested_threads = KEEL_ASYNC_MAX_THREADS;
    KeelExecState *exec = caller_rt->exec;
    KeelRt *root = exec->root_rt ? exec->root_rt : caller_rt;

    /* Ensure global quiescence is active (without forcing root worker pool if KEEL_ASYNC_THREADS=1) */
    (void)keel_exec_ensure_mt(caller_rt, false, false);

    uint32_t want = requested_threads - 1u;
    keel_os_lock_acquire(exec->sched_lock);
    if (exec->total_live_shards < KEEL_ASYNC_POOL_MAX_TOTAL_SHARDS) {
        uint32_t avail = KEEL_ASYNC_POOL_MAX_TOTAL_SHARDS - exec->total_live_shards;
        if (want > avail) want = avail;
    } else {
        want = 0u;
    }
    if (want > 0u) exec->total_live_shards += want;
    keel_os_lock_release(exec->sched_lock);

    if (want == 0u) return pool;

    KeelRt **workers = (KeelRt **)calloc(want, sizeof(KeelRt *));
#if defined(_WIN32)
    HANDLE *ths = (HANDLE *)calloc(want, sizeof(HANDLE));
#else
    pthread_t *ths = (pthread_t *)calloc(want, sizeof(pthread_t));
#endif
    if (!workers || !ths) abort();

    uint32_t created = 0u;
    char ebuf[128];
    for (uint32_t i = 0; i < want; i++) {
        ebuf[0] = '\0';
        KeelRt *s = keel_shard_rt_create(exec, root, ebuf, sizeof(ebuf));
        if (!s) break;
        s->is_worker_shard = 1u;
        s->owner_pool = pool;
        workers[created++] = s;
    }

    keel_os_lock_acquire(exec->sched_lock);
    for (uint32_t i = 0; i < created; i++) {
        workers[i]->q_participating = 1u;
        exec_all_shards_add_locked(exec, workers[i]);
    }
    exec->q_participant_count += created;
    keel_os_lock_release(exec->sched_lock);

    uint32_t started = 0u;
    for (uint32_t i = 0; i < created; i++) {
#if defined(_WIN32)
        HANDLE h = CreateThread(NULL, KEEL_ASYNC_WORKER_STACK_SIZE,
                                shard_worker_thread_entry, workers[i], 0, NULL);
        if (h == NULL) break;
        ths[started++] = h;
#else
        pthread_attr_t attr;
        if (pthread_attr_init(&attr) != 0) break;
        if (pthread_attr_setstacksize(&attr, KEEL_ASYNC_WORKER_STACK_SIZE) != 0) {
            pthread_attr_destroy(&attr);
            break;
        }
        int rc = pthread_create(&ths[started], &attr, shard_worker_thread_entry, workers[i]);
        pthread_attr_destroy(&attr);
        if (rc != 0) break;
        started++;
#endif
    }

    if (started < created) {
        keel_os_lock_acquire(exec->sched_lock);
        for (uint32_t i = started; i < created; i++) {
            workers[i]->q_participating = 0u;
            exec_all_shards_remove_locked(exec, workers[i]);
        }
        exec->q_participant_count -= (created - started);
        keel_os_lock_release(exec->sched_lock);
        for (uint32_t i = started; i < created; i++) {
            workers[i]->owner_pool = NULL;
            keel_rt_destroy(workers[i]);
            workers[i] = NULL;
        }
    }

    if (started < want) {
        keel_os_lock_acquire(exec->sched_lock);
        exec->total_live_shards -= (want - started);
        keel_os_lock_release(exec->sched_lock);
    }

    if (started == 0u) {
        free(workers);
        free(ths);
        return pool;
    }
    pool->workers = workers;
    pool->worker_count = started;
    pool->started_workers = started;
    pool->worker_threads = (void *)ths;
    pool->shard_count = 1u + started;
    return pool;
#endif
}

/* ============================================================================
 * Token Unlink, Wake, and Waiter Helpers (Atomic CAS + MPSC Inbox)
 * ============================================================================ */

void keel_token_unlink_waiter(KeelWaitToken *tok) {
    if (!tok) return;
    if (tok->kind == KEEL_WAIT_NET_READ || tok->kind == KEEL_WAIT_NET_WRITE ||
        tok->kind == KEEL_WAIT_TIMER) {
        keel_reactor_unlink_waiter(tok);
        return;
    }
    if (tok->kind == KEEL_WAIT_CHANNEL && tok->shared_channel) {
        KeelSharedChannel *sc = tok->shared_channel;
        KeelWaitNode *n = NULL;
        keel_os_lock_acquire(sc->os_lock);
        if (tok->node) {
            n = tok->node;
            waiter_list_unlink(&sc->readers_head, &sc->readers_tail, n);
            tok->node = NULL;
        }
        keel_os_lock_release(sc->os_lock);
        if (n) {
            keel_wait_node_free(n);
            keel_token_release(tok); /* drop channel waiter-list ref */
        }
        return;
    }
    if (tok->kind == KEEL_WAIT_TASK && tok->shared_target_task) {
        KeelSharedTask *st = tok->shared_target_task;
        KeelWaitNode *n = NULL;
        keel_os_lock_acquire(st->os_lock);
        if (tok->node) {
            n = tok->node;
            waiter_list_unlink(&st->waiters_head, &st->waiters_tail, n);
            tok->node = NULL;
        }
        keel_os_lock_release(st->os_lock);
        if (n) {
            keel_wait_node_free(n);
            keel_token_release(tok); /* drop target-task waiter-list ref */
        }
        return;
    }
}

static bool token_wake_local(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val) {
    if (!tok || !keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) return false;
    keel_atomic_store_u32(&tok->runnable, 1u);
    keel_token_unlink_waiter(tok);
    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_RESUME;
    act.task = tok->task;
    act.token = tok;
    act.resume_val = resume_val;
    keel_token_retain(tok);
    ready_push(rt, act);
    return true;
}

bool keel_sched_token_wake(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val) {
    return token_wake_local(rt, tok, resume_val);
}

static void task_finish(KeelRt *rt, KeelObjTask *task, bool is_failure, KeelVal val, KeelObjFailure *fail);
static void task_interrupt(KeelRt *rt, KeelObjTask *task, KeelObjFailure *reason);

size_t keel_sched_drain_inbox(KeelRt *rt) {
    if (!rt || !rt->inbox) return 0u;
    KeelMpscMsg *head = keel_mpsc_take_all(rt->inbox);
    size_t processed = 0u;
    uint64_t retired_work = 0u;
    while (head) {
        KeelMpscMsg *msg = head;
        head = msg->next;
        msg->next = NULL;
        processed++;

        if (msg->kind == KEEL_MPSC_DEADLOCK) {
            if (msg->counted_work) retired_work++;
            if (rt->root_task && !rt->root_task->done && !rt->has_fatal) {
                size_t dmark = rt->temp_root_count;
                KeelObjFailure *reason = keel_alloc_failure(
                    rt, "async deadlock: no runnable tasks", 33, keel_no_span());
                size_t r_reason = keel_gc_root_push(rt, keel_val_obj(&reason->hdr));
                keel_capture_backtrace_from(rt, r_reason, rt->root_task->top_frame, keel_no_span());
                reason = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_reason]);
                keel_gc_root_pop(rt, dmark);
                if (rt->root_task->active_wait != NULL) {
                    task_interrupt(rt, rt->root_task, reason);
                } else {
                    task_finish(rt, rt->root_task, true, keel_val_unit(), reason);
                }
            }
            free(msg);
            continue;
        }

        if (msg->kind == KEEL_MPSC_TASK_SPAWN) {
            KeelSharedTask *st = msg->shared_task;
            KeelSharedScope *ss = msg->shared_scope;
            KeelPoolGroup *pg = msg->pool_group;
            KeelSendBlob *cl_blob = msg->payload_blob;
            KeelSpan sp = msg->cancel_span;
            uint8_t cw = msg->counted_work;
            msg->shared_task = NULL;
            msg->shared_scope = NULL;
            msg->pool_group = NULL;
            msg->payload_blob = NULL;
            free(msg);

            if (!st || !cl_blob) {
                if (cw) retired_work++;
                if (cl_blob) keel_send_blob_free(cl_blob);
                if (st) keel_shared_release(&st->hdr);
                if (ss) keel_shared_scope_release(ss);
                if (pg) keel_pool_release(pg);
                continue;
            }

            size_t smark = rt->temp_root_count;
            KeelVal cl_val = keel_send_decode_val(rt, cl_blob);
            keel_send_blob_free(cl_blob);
            size_t r_cl = keel_gc_root_push(rt, cl_val);

            KeelObjScope *local_sc = NULL;
            size_t r_sc = keel_gc_root_push(rt, keel_val_unit());
            if (ss) {
                local_sc = (KeelObjScope *)keel_gc_alloc_old(rt, KEEL_OBJ_SCOPE, sizeof(KeelObjScope));
                local_sc->len = 0u;
                local_sc->tasks = NULL;
                local_sc->shared = ss; /* transfers msg's ref */
                local_sc->is_imported = 1u;
                ss = NULL;
                rt->temp_roots[r_sc] = keel_val_obj(&local_sc->hdr);
            }

            KeelObjTask *child = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
            local_sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[r_sc]);
            child->task_id = st->task_id;
            child->shared = st; /* transfers msg's ref */
            child->scope = local_sc;
            child->active_pool = pg; /* transfers msg's ref */
            if (local_sc) keel_gc_write_barrier_obj(rt, &child->hdr, &local_sc->hdr);
            keel_sched_task_active_add(rt, child);

            bool pre_cancelled = false;
            KeelSpan cspan = sp;
            keel_os_lock_acquire(st->os_lock);
            if (st->cancel_pending != 0u) {
                pre_cancelled = true;
                cspan = st->cancel_pending_span;
            } else {
                st->owner_local_task = child;
            }
            keel_os_lock_release(st->os_lock);

            if (pre_cancelled) {
                KeelObjFailure *reason = keel_alloc_failure(rt, "cancelled", 9, cspan);
                keel_gc_root_pop(rt, smark);
                task_finish(rt, child, true, keel_val_unit(), reason);
                if (cw) retired_work++;
                continue;
            }

            KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(rt->temp_roots[r_cl]);
            if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE ||
                cl->fn_id < 0 || cl->fn_id >= rt->mod->fn_count) {
                KeelObjFailure *ef = keel_alloc_failure(rt, "invalid spawned closure", 23, sp);
                keel_gc_root_pop(rt, smark);
                task_finish(rt, child, true, keel_val_unit(), ef);
                if (cw) retired_work++;
                continue;
            }
            const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
            if ((int32_t)cl->len != desc->param_count) {
                KeelObjFailure *ef = keel_alloc_failure(rt, "wrong number of arguments for spawned task", 42, sp);
                keel_gc_root_pop(rt, smark);
                task_finish(rt, child, true, keel_val_unit(), ef);
                if (cw) retired_work++;
                continue;
            }

            int32_t sp_id = -1;
            KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, sp_id);
            entry_f->fn_id = cl->fn_id;
            entry_f->step_fn = desc->step;
            entry_f->hdr.pc = desc->entry_pc;
            entry_f->prof_stack_depth = 1;
            for (size_t i = 0; i < cl->len; i++) {
                entry_f->hdr.slots[desc->param_slots[i]] = cl->captures[i];
            }
            keel_task_push_frame(child, entry_f);
            keel_gc_root_pop(rt, smark);

            KeelWaitToken *ltok = keel_token_alloc(rt);
            if (!ltok) abort();
            ltok->kind = KEEL_WAIT_LAUNCH;
            keel_atomic_store_u32(&ltok->refs, 2u); /* active_wait + ready_buf */
            keel_atomic_store_u32(&ltok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
            keel_atomic_store_u32(&ltok->runnable, 1u);
            ltok->task = child;
            child->active_wait = ltok;

            KeelReadyAction act;
            memset(&act, 0, sizeof(act));
            act.kind = KEEL_ACT_LAUNCH;
            act.counted_work = cw; /* transfer MPSC credit directly to ready_buf */
            act.task = child;
            act.token = ltok;
            ready_push_internal(rt, act, false);
            continue;
        }

        if (msg->kind == KEEL_MPSC_TASK_CANCEL) {
            if (msg->counted_work) retired_work++;
            KeelSharedTask *st = msg->shared_task;
            msg->shared_task = NULL;
            if (st && st->owner_rt == rt && st->cancel_gen == msg->expected_gen) {
                KeelObjTask *target = NULL;
                keel_os_lock_acquire(st->os_lock);
                target = st->owner_local_task;
                if (!target && keel_atomic_load_u32(&st->done) == 0u) {
                    st->cancel_pending = 1u;
                    st->cancel_pending_span = msg->cancel_span;
                }
                keel_os_lock_release(st->os_lock);
                if (target && !target->done) {
                    task_cancel_with_span(rt, target, msg->cancel_span);
                }
            } else {
                rt->inbox->stale_dropped++;
            }
            if (st) keel_shared_release(&st->hdr);
            free(msg);
            continue;
        }

        KeelWaitToken *tok = msg->tok;
        msg->tok = NULL;
        bool valid = tok != NULL &&
                     tok->owner_rt == rt &&
                     tok->gen == msg->expected_gen &&
                     keel_atomic_load_u32(&tok->state) == (uint32_t)KEEL_WAIT_STATE_WOKEN &&
                     tok->task != NULL &&
                     !tok->task->done &&
                     tok->task->active_wait == tok;
        if (!valid) {
            rt->inbox->stale_dropped++;
            if (msg->counted_work) retired_work++;
            if (msg->is_blob && msg->payload_blob) {
                keel_send_blob_free(msg->payload_blob);
                msg->payload_blob = NULL;
            }
            if (tok) keel_token_release_on(rt, tok);
            free(msg);
            continue;
        }

        KeelVal resume_val = keel_val_unit();
        if (msg->kind == KEEL_MPSC_CHAN_CLOSE || msg->is_none) {
            resume_val = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        } else if (msg->kind == KEEL_MPSC_CHAN_MSG) {
            KeelVal payload = msg->scalar_val;
            if (msg->is_blob && msg->payload_blob) {
                payload = keel_send_decode_val(rt, msg->payload_blob);
                keel_send_blob_free(msg->payload_blob);
                msg->payload_blob = NULL;
            }
            size_t mark = rt->temp_root_count;
            size_t r_p = keel_gc_root_push(rt, payload);
            resume_val = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_p)->hdr);
            keel_gc_root_pop(rt, mark);
        }

        /* Transfer msg's ref & counted_work credit to ready_buf action. */
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.counted_work = msg->counted_work;
        act.task = tok->task;
        act.token = tok;
        act.resume_val = resume_val;
        ready_push_internal(rt, act, false);
        free(msg);
    }

    if (retired_work > 0u && rt->exec) {
        KeelExecState *exec = rt->exec;
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->q_pending_work >= retired_work) exec->q_pending_work -= retired_work;
        else exec->q_pending_work = 0u;
        exec->q_epoch++;
        keel_os_lock_release(exec->sched_lock);
    }
    return processed;
}

static void wake_single_thread_reactor_if_needed(KeelExecState *exec) {
    if (!exec) return;
    KeelReactor *r = NULL;
    keel_os_lock_acquire(exec->sched_lock);
    if (exec->mt_active == 0u && exec->reactor != NULL) r = exec->reactor;
    keel_os_lock_release(exec->sched_lock);
    if (r) keel_reactor_wake(r);
}

static void wake_channel_waiter_cross(KeelRt *sender_rt, KeelWaitToken *tok, bool is_none,
                                      KeelVal scalar_msg, KeelSendBlob *blob_for_single_use) {
    if (tok->owner_rt == sender_rt) {
        KeelVal wrapped;
        if (is_none) {
            wrapped = keel_val_obj(&keel_alloc_variant0(sender_rt, "Option", "None")->hdr);
        } else if (blob_for_single_use) {
            KeelVal dec = keel_send_decode_val(sender_rt, blob_for_single_use);
            keel_send_blob_free(blob_for_single_use);
            blob_for_single_use = NULL;
            size_t mark = sender_rt->temp_root_count;
            size_t r_v = keel_gc_root_push(sender_rt, dec);
            wrapped = keel_val_obj(&keel_alloc_variant1(sender_rt, "Option", "Some", r_v)->hdr);
            keel_gc_root_pop(sender_rt, mark);
        } else {
            size_t mark = sender_rt->temp_root_count;
            size_t r_v = keel_gc_root_push(sender_rt, scalar_msg);
            wrapped = keel_val_obj(&keel_alloc_variant1(sender_rt, "Option", "Some", r_v)->hdr);
            keel_gc_root_pop(sender_rt, mark);
        }
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.task = tok->task;
        act.token = tok; /* transfers caller's ref */
        act.resume_val = wrapped;
        ready_push(sender_rt, act);
        return;
    }

    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = is_none ? KEEL_MPSC_CHAN_CLOSE : KEEL_MPSC_CHAN_MSG;
    msg->is_none = is_none ? 1u : 0u;
    msg->expected_gen = tok->gen;
    msg->tok = tok; /* transfers caller's ref */
    if (!is_none) {
        if (blob_for_single_use) {
            msg->is_blob = 1u;
            msg->payload_blob = blob_for_single_use;
        } else {
            msg->is_blob = 0u;
            msg->scalar_val = scalar_msg;
        }
    }
    KeelExecState *exec = sender_rt ? sender_rt->exec : NULL;
    (void)mpsc_push_counted(exec, tok->inbox, msg);
    wake_single_thread_reactor_if_needed(exec);
}

static void wake_task_waiter_cross(KeelRt *finisher_rt, KeelWaitToken *tok) {
    if (finisher_rt != NULL && tok->owner_rt == finisher_rt) {
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.task = tok->task;
        act.token = tok; /* transfers caller's ref */
        act.resume_val = keel_val_unit();
        ready_push(finisher_rt, act);
        return;
    }
    if (!tok->inbox) {
        keel_token_release(tok);
        return;
    }
    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = KEEL_MPSC_TASK_DONE;
    msg->expected_gen = tok->gen;
    msg->tok = tok; /* transfers caller's ref */
    KeelExecState *exec = finisher_rt ? finisher_rt->exec : NULL;
    (void)mpsc_push_counted(exec, tok->inbox, msg);
    wake_single_thread_reactor_if_needed(exec);
}

void keel_sched_task_active_add(KeelRt *rt, KeelObjTask *t) {
    if (t->in_active_list) return;
    t->active_prev = rt->active_tasks_tail;
    t->active_next = NULL;
    if (rt->active_tasks_tail) rt->active_tasks_tail->active_next = t;
    else rt->active_tasks_head = t;
    rt->active_tasks_tail = t;
    t->in_active_list = 1;
}

void keel_sched_task_active_remove(KeelRt *rt, KeelObjTask *t) {
    if (!t->in_active_list) return;
    if (t->active_prev) t->active_prev->active_next = t->active_next;
    else rt->active_tasks_head = t->active_next;
    if (t->active_next) t->active_next->active_prev = t->active_prev;
    else rt->active_tasks_tail = t->active_prev;
    t->active_prev = NULL;
    t->active_next = NULL;
    t->in_active_list = 0;
}

KeelObjScope *keel_sched_alloc_scope(KeelRt *rt) {
    KeelObjScope *sc = (KeelObjScope *)keel_gc_alloc_old(rt, KEEL_OBJ_SCOPE, sizeof(KeelObjScope));
    sc->len = 0;
    sc->tasks = NULL;
    sc->shared = keel_shared_scope_new();
    sc->is_imported = 0u;
    return sc;
}

static void scope_add_task_rooted(KeelRt *rt, size_t scope_root, KeelObjTask *child) {
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
    size_t cap = sc->tasks ? sc->tasks->cap : 0;
    if (sc->len == cap) {
        size_t new_cap = cap ? cap * 2 : 8;
        KeelObjValArray *na = keel_alloc_val_array(rt, new_cap);
        sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
        if (sc->tasks && sc->len > 0) {
            for (size_t i = 0; i < sc->len; i++) {
                na->items[i] = sc->tasks->items[i];
                keel_gc_write_barrier(rt, &na->hdr, na->items[i]);
            }
        }
        sc->tasks = na;
        keel_gc_write_barrier_obj(rt, &sc->hdr, &na->hdr);
    }
    KeelVal cv = keel_val_obj(&child->hdr);
    sc->tasks->items[sc->len++] = cv;
    keel_gc_write_barrier(rt, &sc->tasks->hdr, cv);
}

KeelObjTask *keel_sched_task_create_rooted(KeelRt *rt, size_t scope_root) {
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
    t->task_id = rt->exec ? keel_atomic_fetch_add_u32(&rt->exec->next_task_id, 1u) : (rt->next_task_id++);
    t->shared = keel_shared_task_new(rt->exec, rt, t->task_id, t);
    t->scope = sc;
    if (sc) keel_gc_write_barrier_obj(rt, &t->hdr, &sc->hdr);
    keel_sched_task_active_add(rt, t);
    return t;
}

static void task_finish(KeelRt *rt, KeelObjTask *task, bool is_failure, KeelVal val, KeelObjFailure *fail) {
    if (task->done) return;
    task->done = 1;
    task->has_failure = is_failure ? 1 : 0;
    if (is_failure) {
        task->outcome_failure = fail;
        task->outcome_val = keel_val_unit();
        if (fail) keel_gc_write_barrier_obj(rt, &task->hdr, &fail->hdr);
    } else {
        task->outcome_val = val;
        task->outcome_failure = NULL;
        keel_gc_write_barrier(rt, &task->hdr, val);
    }
    if (task->active_wait) {
        KeelWaitToken *tok = task->active_wait;
        task->active_wait = NULL;
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_unlink_waiter(tok);
        keel_token_release_on(rt, tok);
    }
    while (task->top_frame) {
        KeelFrame *f = task->top_frame;
        if (rt->prof && f->kind == KEEL_FRAME_LLVM) {
            keel_prof_frame_exit(rt, task, f);
        }
        keel_prof_detach_frame(rt, f);
        task->top_frame = f->parent;
        keel_frame_free_rt(rt, f);
    }
    if (task->prof_depths) {
        keel_prof_free_task_depths(task->prof_depths);
        task->prof_depths = NULL;
    }
    if (task->active_pool) {
        keel_pool_release(task->active_pool);
        task->active_pool = NULL;
    }
    keel_sched_task_active_remove(rt, task);

    /* Publish outcome outside task lock, then mark done and detach all waiters under lock. */
    KeelSharedTask *st = task->shared;
    if (!st) return;
    keel_os_lock_acquire(st->os_lock);
    st->owner_local_task = NULL;
    uint32_t is_exp = keel_atomic_load_u32(&st->exported);
    if (st->outcome_encoded == 0u) {
        keel_atomic_store_u32(&st->has_failure, is_failure ? 1u : 0u);
        if (is_exp == 0u && !is_failure && val.tag != KEEL_VAL_OBJ) {
            st->outcome_is_blob = 0u;
            st->outcome_scalar = val;
        }
    }
    keel_os_lock_release(st->os_lock);

    if (is_exp != 0u) {
        keel_send_export_task_outcome(rt, task, st);
    }

    KeelWaitNode *waiters = NULL;
    keel_os_lock_acquire(st->os_lock);
    keel_atomic_store_u32(&st->done, 1u);
    waiters = keel_waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
    keel_os_lock_release(st->os_lock);

    while (waiters) {
        KeelWaitNode *n = waiters;
        waiters = n->next;
        KeelWaitToken *tok = n->token;
        keel_wait_node_free(n);
        if (!tok) continue;
        if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
            wake_task_waiter_cross(rt, tok);
        } else {
            keel_token_release(tok);
        }
    }
}

void keel_shared_task_abandon(KeelSharedTask *st) {
    if (!st) return;
    KeelWaitNode *waiters = NULL;
    keel_os_lock_acquire(st->os_lock);
    st->owner_local_task = NULL;
    if (keel_atomic_load_u32(&st->done) == 0u) {
        keel_atomic_store_u32(&st->has_failure, 1u);
        keel_atomic_store_u32(&st->done, 1u);
        waiters = keel_waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
    }
    keel_os_lock_release(st->os_lock);

    while (waiters) {
        KeelWaitNode *n = waiters;
        waiters = n->next;
        KeelWaitToken *tok = n->token;
        keel_wait_node_free(n);
        if (!tok) continue;
        if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
            wake_task_waiter_cross(NULL, tok);
        } else {
            keel_token_release(tok);
        }
    }
}

static void task_interrupt(KeelRt *rt, KeelObjTask *task, KeelObjFailure *reason) {
    if (!task || task->done) return;
    KeelWaitToken *tok = task->active_wait;
    if (!tok) return;
    if (task == rt->current_task) rt->step_yielded = true;

    if (tok->kind == KEEL_WAIT_LAUNCH) {
        task->active_wait = NULL;
        bool was_runnable = (keel_atomic_load_u32(&tok->runnable) != 0u);
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_release_on(rt, tok);
        if (was_runnable) {
            task_finish(rt, task, true, keel_val_unit(), reason);
        }
        return;
    }

    if (tok->kind == KEEL_WAIT_YIELD) {
        task->active_wait = NULL;
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_release_on(rt, tok);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_INTERRUPT;
        act.task = task;
        act.cancel_err = reason;
        ready_push(rt, act);
        return;
    }

    /* Atomic WAITING -> CANCELLED race against cross-shard sender / closer / task_finish. */
    if (!keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED)) {
        /* A waker already won WOKEN and enqueued (or is enqueueing) a resume message.
         * Retain active_wait until resume drains; record pending_cancel for next check. */
        task->pending_cancel = reason;
        keel_gc_write_barrier_obj(rt, &task->hdr, &reason->hdr);
        return;
    }

    task->active_wait = NULL;
    keel_atomic_store_u32(&tok->runnable, 0u);
    keel_token_unlink_waiter(tok);
    keel_token_release_on(rt, tok);

    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_INTERRUPT;
    act.task = task;
    act.cancel_err = reason;
    ready_push(rt, act);
}

static void task_cancel_with_span(KeelRt *rt, KeelObjTask *task, KeelSpan at) {
    if (!task || task->done) return;
    if (task->is_remote_proxy) {
        KeelSharedTask *st = task->shared;
        if (!st || keel_atomic_load_u32(&st->done) != 0u) return;
        if (st->owner_rt == rt) {
            KeelObjTask *target = NULL;
            keel_os_lock_acquire(st->os_lock);
            if (keel_atomic_load_u32(&st->done) == 0u) {
                target = st->owner_local_task;
                if (!target) {
                    st->cancel_pending = 1u;
                    st->cancel_pending_span = at;
                }
            }
            keel_os_lock_release(st->os_lock);
            if (target) task_cancel_with_span(rt, target, at);
            return;
        }
        /* Record cancel_pending immediately if target shard hasn't materialized spawn yet. */
        bool need_mpsc = false;
        keel_os_lock_acquire(st->os_lock);
        if (keel_atomic_load_u32(&st->done) == 0u) {
            if (st->owner_local_task == NULL) {
                st->cancel_pending = 1u;
                st->cancel_pending_span = at;
            } else {
                need_mpsc = true;
            }
        }
        keel_os_lock_release(st->os_lock);
        if (!need_mpsc || !st->owner_inbox) return;
        KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
        if (!msg) abort();
        msg->kind = KEEL_MPSC_TASK_CANCEL;
        msg->expected_gen = st->cancel_gen;
        msg->shared_task = (KeelSharedTask *)keel_shared_retain(&st->hdr);
        msg->cancel_span = at;
        (void)mpsc_push_counted(rt->exec, st->owner_inbox, msg);
        wake_single_thread_reactor_if_needed(rt->exec);
        return;
    }
    KeelObjFailure *reason = keel_alloc_failure(rt, "cancelled", 9, at);
    if (task->active_wait) {
        task_interrupt(rt, task, reason);
    } else {
        task->pending_cancel = reason;
        keel_gc_write_barrier_obj(rt, &task->hdr, &reason->hdr);
    }
}

static void task_cancel(KeelRt *rt, KeelObjTask *task, int32_t span_id) {
    task_cancel_with_span(rt, task, keel_get_span(rt, span_id));
}

void keel_sched_task_schedule_launch(KeelRt *rt, KeelObjTask *task) {
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) abort();
    tok->kind = KEEL_WAIT_LAUNCH;
    keel_atomic_store_u32(&tok->refs, 1u);
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->task = task;
    task->active_wait = tok;

    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_LAUNCH;
    act.task = task;
    act.token = tok;
    keel_token_retain(tok);
    ready_push(rt, act);
}

static void task_park_yield(KeelRt *rt, KeelObjTask *task, KeelVal resume_val) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) abort();
    tok->kind = KEEL_WAIT_YIELD;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + queued resume */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WOKEN);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->task = task;
    task->active_wait = tok;

    KeelReadyAction act = {
        .kind = KEEL_ACT_RESUME, .task = task, .token = tok, .resume_val = resume_val
    };
    ready_push(rt, act);

    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

void keel_sched_park_yield(KeelRt *rt, KeelObjTask *task, KeelVal resume_val) {
    task_park_yield(rt, task, resume_val);
}

void keel_sched_park_token(KeelRt *rt, KeelObjTask *task, KeelWaitToken *tok) {
    if (task == rt->current_task) rt->step_yielded = true;
    task->active_wait = tok;
    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

static void task_park_channel(KeelRt *rt, KeelObjTask *task, KeelSharedChannel *sc) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_CHANNEL;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + channel waiter list */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->task = task;
    tok->shared_channel = (KeelSharedChannel *)keel_shared_retain(&sc->hdr);
    tok->node = node;
    node->token = tok;
    waiter_list_append(&sc->readers_head, &sc->readers_tail, node);
    task->active_wait = tok;
}

static void task_park_task(KeelRt *rt, KeelObjTask *task, KeelSharedTask *st) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_TASK;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + task waiter list */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->task = task;
    tok->shared_target_task = (KeelSharedTask *)keel_shared_retain(&st->hdr);
    tok->node = node;
    node->token = tok;
    waiter_list_append(&st->waiters_head, &st->waiters_tail, node);
    task->active_wait = tok;
}

/* ============================================================================
 * Cross-Thread Shared Mutex Helpers (No m->has_cached_guard!)
 * ============================================================================ */

void keel_gc_free_mutex_aux(KeelObjMutex *m) {
    if (!m) return;
    if (m->shared) {
        KeelSharedMutex *sm = m->shared;
        m->shared = NULL;
        keel_shared_release(&sm->hdr);
    }
}

static void mutex_unlock_rt(KeelRt *rt, KeelObjMutex *m, KeelObjGuard *g, bool poison) {
    if (!m || !m->shared) return;
    KeelSharedMutex *sm = m->shared;
    KeelSendBlob *old_blob = NULL;
    KeelSendBlob *new_blob = NULL;
    uint64_t new_bytes = 0u;
    if (!poison && g && g->local_dirty) {
        if (g->val.tag != KEEL_VAL_OBJ || g->val.payload == 0) {
            old_blob = sm->blob;
            sm->blob = NULL;
            sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
            sm->scalar_val = g->val;
        } else {
            char ebuf[128];
            new_blob = keel_send_encode_val(rt, g->val, true, ebuf, sizeof(ebuf));
            if (new_blob) {
                new_bytes = (uint64_t)keel_send_blob_est_bytes(new_blob);
                uint64_t old_bytes = sm->blob ? (uint64_t)keel_send_blob_est_bytes(sm->blob) : 0u;
                uint64_t delta = (new_bytes > old_bytes) ? (new_bytes - old_bytes) : 0u;
                if (delta > 0u && !keel_exec_shared_budget_reserve(sm->hdr.exec, delta)) {
                    keel_send_blob_free(new_blob);
                    new_blob = NULL;
                    poison = true;
                } else {
                    if (new_bytes < old_bytes) {
                        keel_exec_shared_account_sub(sm->hdr.exec, old_bytes - new_bytes);
                    }
                    old_blob = sm->blob;
                    sm->blob = new_blob;
                    sm->mode = (uint8_t)KEEL_MTX_VAL_BLOB;
                }
            } else {
                poison = true;
            }
        }
    }
    if (g) {
        g->val = keel_val_unit();
        g->local_dirty = 0u;
    }
    sm->locked = 0u;
    if (poison) sm->poisoned = 1u;
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    keel_os_lock_release(sm->os_lock);
    if (old_blob) {
        if (!new_blob) {
            keel_exec_shared_account_sub(sm->hdr.exec, (uint64_t)keel_send_blob_est_bytes(old_blob));
        }
        keel_send_blob_free(old_blob);
    }
    if (rt && rt->held_mutex_count > 0) {
        rt->held_mutex_count--;
    }
}

void keel_mutex_unlock_abandoned(KeelObjMutex *m) {
    if (!m || !m->shared) return;
    KeelSharedMutex *sm = m->shared;
    if (keel_atomic_load_ptr(&sm->owner_rt) == 0u) return;
    sm->locked = 0u;
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    keel_os_lock_release(sm->os_lock);
}

static int32_t step_cont_mutex_lock(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=mutex, [1]=cb_result, [2]=guard */
    KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]);
    KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(f->hdr.slots[2]);
    if (m) mutex_unlock_rt(rt, m, g, false);
    f->hdr.result = f->hdr.slots[1];
    return KEEL_STEP_DONE;
}

static int32_t step_cont_const_init(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=val */
    int32_t idx = f->cont_aux0;
    rt->consts[idx] = f->hdr.slots[0];
    rt->const_states[idx] = KEEL_CONST_DONE;
    f->hdr.result = f->hdr.slots[0];
    return KEEL_STEP_DONE;
}

static KeelVal materialize_task_join_result(KeelRt *rt, KeelObjTask *target) {
    KeelSharedTask *st = target->shared;
    keel_atomic_store_u32(&st->joined, 1u);
    size_t mark = rt->temp_root_count;
    KeelVal out;
    if (!target->is_remote_proxy) {
        if (target->has_failure) {
            size_t rf = keel_gc_root_push(rt, target->outcome_failure
                ? keel_val_obj(&target->outcome_failure->hdr) : keel_val_unit());
            out = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Err", rf)->hdr);
        } else {
            size_t rv = keel_gc_root_push(rt, target->outcome_val);
            out = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", rv)->hdr);
        }
        keel_gc_root_pop(rt, mark);
        return out;
    }

    keel_os_lock_acquire(st->os_lock);
    bool has_fail = (keel_atomic_load_u32(&st->has_failure) != 0u);
    KeelSendBlob *fb = st->failure_blob;
    KeelSendBlob *ob = st->outcome_blob;
    bool is_blob = (st->outcome_is_blob != 0u);
    KeelVal scalar = st->outcome_scalar;
    keel_os_lock_release(st->os_lock);

    KeelVal dec = keel_val_unit();
    if (has_fail) {
        dec = fb ? keel_send_decode_val(rt, fb) : keel_val_obj(&keel_alloc_failure(rt, "panic", 5, keel_no_span())->hdr);
    } else if (is_blob && ob) {
        dec = keel_send_decode_val(rt, ob);
    } else {
        dec = scalar;
    }

    size_t r_dec = keel_gc_root_push(rt, dec);
    out = keel_val_obj(&keel_alloc_variant1(rt, "Result", has_fail ? "Err" : "Ok", r_dec)->hdr);
    keel_gc_root_pop(rt, mark);
    return out;
}

static int32_t step_cont_task_join(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=target_task */
    KeelObjTask *target = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[0]);
    KeelSharedTask *st = target->shared;
    if (keel_atomic_load_u32(&st->done) == 0u) {
        keel_os_lock_acquire(st->os_lock);
        if (keel_atomic_load_u32(&st->done) == 0u) {
            task_park_task(rt, rt->current_task, st);
            keel_os_lock_release(st->os_lock);
            if (rt->current_task->pending_cancel) {
                KeelObjFailure *reason = rt->current_task->pending_cancel;
                rt->current_task->pending_cancel = NULL;
                task_interrupt(rt, rt->current_task, reason);
            }
            return KEEL_STEP_SUSPENDED;
        }
        keel_os_lock_release(st->os_lock);
    }
    f->hdr.result = materialize_task_join_result(rt, target);
    return KEEL_STEP_DONE;
}

/* Extract unjoined failure from a finished child task (local or remote proxy). */
static KeelVal scope_child_unjoined_failure(KeelRt *rt, KeelObjTask *child) {
    if (!child || !child->shared) return keel_val_unit();
    KeelSharedTask *st = child->shared;
    if (keel_atomic_load_u32(&st->joined) != 0u) return keel_val_unit();
    if (!child->is_remote_proxy) {
        if (child->has_failure && child->outcome_failure) {
            return keel_val_obj(&child->outcome_failure->hdr);
        }
        return keel_val_unit();
    }
    if (keel_atomic_load_u32(&st->has_failure) == 0u) return keel_val_unit();
    KeelSendBlob *fb = NULL;
    keel_os_lock_acquire(st->os_lock);
    fb = st->failure_blob;
    keel_os_lock_release(st->os_lock);
    if (fb) return keel_send_decode_val(rt, fb);
    return keel_val_obj(&keel_alloc_failure(rt, "panic", 5, keel_no_span())->hdr);
}

static void scope_frame_cleanup_pools(KeelObjTask *owner, KeelFrame *f) {
    /* Only restore active_pool when this frame actually installed an async.pool (Astra #4). */
    if (f->cont_pool_owned) {
        if (owner) {
            if (owner->active_pool) keel_pool_release(owner->active_pool);
            owner->active_pool = f->cont_pool_prev;
            f->cont_pool_prev = NULL;
        } else if (f->cont_pool_prev) {
            keel_pool_release(f->cont_pool_prev);
            f->cont_pool_prev = NULL;
        }
        keel_pool_shutdown(f->cont_pool_owned);
        keel_pool_release(f->cont_pool_owned);
        f->cont_pool_owned = NULL;
    } else if (f->cont_pool_prev) {
        keel_pool_release(f->cont_pool_prev);
        f->cont_pool_prev = NULL;
    }
}

/* Async_scope slots:
 *   [0] = prev_scope
 *   [1] = cur_scope
 *   [2] = outcome_val
 *   [3] = outcome_fail (VObj(Failure) or VUnit)
 *   [4] = batch_list (VObj(ValArray) reversed LIFO snapshot, or VUnit)
 */
static int32_t step_cont_async_scope(KeelRt *rt, KeelFrame *f) {
    KeelObjTask *owner = rt->current_task;
    for (;;) {
        if (f->cont_state == 0) {
            /* Body finished normally; outcome_val already in slot[2] */
            f->cont_state = 1;
            continue;
        }
        if (f->cont_state == 1) {
            /* Pull any cross-shard child tasks registered in sc->shared into sc->tasks */
            KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
            if (sc && sc->shared) {
                size_t remote_n = 0u;
                KeelSharedTask **remote_ts = keel_shared_scope_take_all(sc->shared, &remote_n);
                if (remote_ts && remote_n > 0u) {
                    size_t smark = rt->temp_root_count;
                    size_t r_sc = keel_gc_root_push(rt, f->hdr.slots[1]);
                    for (size_t i = 0; i < remote_n; i++) {
                        if (remote_ts[i]) {
                            KeelObjTask *proxy = keel_wrap_shared_task(rt, remote_ts[i]);
                            size_t r_px = keel_gc_root_push(rt, keel_val_obj(&proxy->hdr));
                            keel_shared_release(&remote_ts[i]->hdr);
                            scope_add_task_rooted(rt, r_sc, (KeelObjTask *)keel_val_as_obj(rt->temp_roots[r_px]));
                            keel_gc_root_pop(rt, r_px);
                        }
                    }
                    keel_gc_root_pop(rt, smark);
                }
                free(remote_ts);
            }
            sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
            /* Drain batch from cur_scope in strict global LIFO order (descending scope_reg_seq). */
            if (sc && sc->len > 0) {
                size_t n = sc->len;
                KeelObjValArray *batch = keel_alloc_val_array(rt, n);
                sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
                for (size_t i = 0; i < n; i++) {
                    KeelVal child = sc->tasks->items[n - 1 - i];
                    batch->items[i] = child;
                    keel_gc_write_barrier(rt, &batch->hdr, child);
                    sc->tasks->items[n - 1 - i] = keel_val_unit();
                }
                sc->len = 0;
                /* Stable insertion sort descending by scope_reg_seq (Astra #3: strict global LIFO). */
                for (size_t i = 1; i < n; i++) {
                    KeelVal key = batch->items[i];
                    KeelObjTask *kt = (KeelObjTask *)keel_val_as_obj(key);
                    uint64_t kseq = (kt && kt->shared) ? kt->shared->scope_reg_seq : 0u;
                    size_t j = i;
                    while (j > 0) {
                        KeelObjTask *pt = (KeelObjTask *)keel_val_as_obj(batch->items[j - 1]);
                        uint64_t pseq = (pt && pt->shared) ? pt->shared->scope_reg_seq : 0u;
                        if (pseq >= kseq) break;
                        batch->items[j] = batch->items[j - 1];
                        j--;
                    }
                    batch->items[j] = key;
                }
                f->hdr.slots[4] = keel_val_obj(&batch->hdr);
                f->cont_aux0 = 0;         /* batch_idx */
                f->cont_aux1 = (int32_t)n; /* batch_len */
                f->cont_state = 2;
                continue;
            }
            /* Scope completely drained: restore previous scope & tear down owned pool */
            KeelObjScope *prev = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[0]);
            owner->scope = prev;
            if (prev) keel_gc_write_barrier_obj(rt, &owner->hdr, &prev->hdr);
            scope_frame_cleanup_pools(owner, f);
            if (!rt->is_worker_shard && rt->exec && rt->exec->root_rt == rt) {
                keel_exec_flush_logs_to_root(rt);
            }

            KeelObjFailure *fail = (KeelObjFailure *)keel_val_as_obj(f->hdr.slots[3]);
            if (fail) {
                owner->pending_panic = fail;
                keel_gc_write_barrier_obj(rt, &owner->hdr, &fail->hdr);
                return KEEL_STEP_PANICKED;
            }
            f->hdr.result = f->hdr.slots[2];
            return KEEL_STEP_DONE;
        }
        if (f->cont_state == 2) {
            if (f->cont_aux0 >= f->cont_aux1) {
                f->hdr.slots[4] = keel_val_unit();
                f->cont_state = 1;
                continue;
            }
            KeelObjValArray *batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
            KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[(size_t)f->cont_aux0]);
            /* Strict LIFO cancel-then-join per child guarantees deterministic LIFO cleanup
             * across multi-threaded shards (matches FV-2 csl_cancel LIFO order). */
            if (keel_atomic_load_u32(&child->shared->done) == 0u) {
                task_cancel(rt, child, f->last_span);
                batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
                child = (KeelObjTask *)keel_val_as_obj(batch->items[(size_t)f->cont_aux0]);
            }
            if (keel_atomic_load_u32(&child->shared->done) == 0u) {
                keel_os_lock_acquire(child->shared->os_lock);
                if (keel_atomic_load_u32(&child->shared->done) == 0u) {
                    task_park_task(rt, owner, child->shared);
                    keel_os_lock_release(child->shared->os_lock);
                    if (owner->pending_cancel) {
                        KeelObjFailure *reason = owner->pending_cancel;
                        owner->pending_cancel = NULL;
                        task_interrupt(rt, owner, reason);
                    }
                    return KEEL_STEP_SUSPENDED;
                }
                keel_os_lock_release(child->shared->os_lock);
            }
            KeelVal cf_val = scope_child_unjoined_failure(rt, child);
            if (keel_val_as_obj(cf_val) != NULL) {
                size_t mark = rt->temp_root_count;
                bool has_base = (keel_val_as_obj(f->hdr.slots[3]) != NULL);
                size_t r_base = keel_gc_root_push(rt, f->hdr.slots[3]);
                size_t r_cf = keel_gc_root_push(rt, cf_val);
                KeelObjFailure *merged = keel_failure_from_messages(rt, r_base, has_base, r_cf);
                f->hdr.slots[3] = merged ? keel_val_obj(&merged->hdr) : keel_val_unit();
                keel_gc_root_pop(rt, mark);
            }
            f->cont_aux0++;
            continue;
        }
        break;
    }
    return KEEL_STEP_DONE;
}

int32_t keel_sched_cont_step(KeelRt *rt, KeelFrame *f) {
    switch (f->kind) {
    case KEEL_FRAME_CONT_HASH:       return keel_cont_step_hash(rt, f);
    case KEEL_FRAME_CONT_EQUAL:      return keel_cont_step_equal(rt, f);
    case KEEL_FRAME_CONT_TABLE_OP:   return keel_cont_step_table_op(rt, f);
    case KEEL_FRAME_CONT_LIST_ITER:  return keel_cont_step_list_iter(rt, f);
    case KEEL_FRAME_CONT_PAR_REDUCE: return keel_cont_step_par_reduce(rt, f);
    case KEEL_FRAME_CONT_MUTEX_LOCK: return step_cont_mutex_lock(rt, f);
    case KEEL_FRAME_CONT_CONST_INIT: return step_cont_const_init(rt, f);
    case KEEL_FRAME_CONT_ASYNC_SCOPE: return step_cont_async_scope(rt, f);
    case KEEL_FRAME_CONT_TASK_JOIN:  return step_cont_task_join(rt, f);
    case KEEL_FRAME_CONT_NET_IO:     return keel_reactor_step_cont(rt, f);
    case KEEL_FRAME_LLVM:
        return f->step_fn(rt, f);
    }
    return KEEL_STEP_DONE;
}

/* Returns true if panic was absorbed by the continuation (keep running f),
 * or false if f was popped and panic continues propagating in r_cur_fail. */
bool keel_sched_cont_on_panic(KeelRt *rt, KeelObjTask *task, KeelFrame *f, size_t r_cur_fail) {
    if (f->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]);
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(f->hdr.slots[2]);
        if (m) mutex_unlock_rt(rt, m, g, true);
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_CONST_INIT) {
        rt->const_states[f->cont_aux0] = KEEL_CONST_UNINIT;
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_ASYNC_SCOPE) {
        if (f->cont_state == 0) {
            f->hdr.slots[3] = rt->temp_roots[r_cur_fail];
            f->cont_state = 1;
            rt->temp_roots[r_cur_fail] = keel_val_unit();
            return true;
        }
        if (f->cont_state == 2) {
            /* Scope owner got cancelled while draining children: record failure,
             * re-cancel current child, and keep awaiting until child terminates! */
            size_t mark = rt->temp_root_count;
            bool has_base = (keel_val_as_obj(f->hdr.slots[3]) != NULL);
            size_t r_base = keel_gc_root_push(rt, f->hdr.slots[3]);
            KeelObjFailure *merged = keel_failure_from_messages(rt, r_base, has_base, r_cur_fail);
            f->hdr.slots[3] = merged ? keel_val_obj(&merged->hdr) : keel_val_unit();
            keel_gc_root_pop(rt, mark);

            KeelObjValArray *batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
            if (batch && f->cont_aux0 < f->cont_aux1) {
                KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[(size_t)f->cont_aux0]);
                task_cancel(rt, child, f->last_span);
            }
            rt->temp_roots[r_cur_fail] = keel_val_unit();
            return true;
        }
        KeelObjScope *prev = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[0]);
        task->scope = prev;
        if (prev) keel_gc_write_barrier_obj(rt, &task->hdr, &prev->hdr);
        scope_frame_cleanup_pools(task, f);
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_NET_IO) {
        keel_reactor_cont_on_panic(rt, f);
    }
    task->top_frame = f->parent;
    keel_prof_detach_frame(rt, f);
    keel_frame_free_rt(rt, f);
    return false;
}

/* ============================================================================
 * Task Driver & Cooperative Scheduler Loop
 * ============================================================================ */

static void task_unlock_fatal_mutexes(KeelRt *rt, KeelObjTask *task) {
    if (!rt || !task) return;
    for (KeelFrame *uf = task->top_frame; uf != NULL; uf = uf->parent) {
        if (uf->kind != KEEL_FRAME_CONT_MUTEX_LOCK || uf->hdr.slot_count < 3) continue;
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(uf->hdr.slots[0]);
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(uf->hdr.slots[2]);
        if (m && m->hdr.kind == KEEL_OBJ_MUTEX && m->shared &&
            keel_atomic_load_ptr(&m->shared->owner_rt) == (uintptr_t)rt) {
            mutex_unlock_rt(rt, m, g, true);
        }
    }
}

void keel_sched_drive_task(KeelRt *rt, KeelObjTask *task, bool has_resume,
                           KeelVal resume_val, KeelObjFailure *interrupt_err) {
    volatile uint8_t stack_anchor = 0;
    uintptr_t prev_stack_base = rt->sync_stack_base;
    rt->sync_stack_base = (uintptr_t)&stack_anchor;
    /* INV-062: by scoped Law 3 no handle survives this task's next suspension,
     * so every exit below releases what this run allocated. A fresh epoch keeps
     * marks taken by other runs (or this task before it parked) inert. */
    size_t arena_entry = rt->stack_arena_used;
    rt->stack_arena_epoch++;
    if (task->top_frame != NULL) {
        keel_stack_arena_mark_frame(rt, task->top_frame, arena_entry);
    }
    size_t mark = rt->temp_root_count;
    size_t r_cur_fail = keel_gc_root_push(
        rt, interrupt_err ? keel_val_obj(&interrupt_err->hdr) : keel_val_unit());
    rt->current_task = task;
    /* Deliver directly into the traced frame before any safepoint. A parked
     * continuation owns its result and ignores the resume payload. */
    if (has_resume && task->top_frame != NULL) {
        KeelFrame *tf = task->top_frame;
        if (tf->kind == KEEL_FRAME_LLVM && tf->resume_dst >= 0) {
            tf->hdr.slots[tf->resume_dst] = resume_val;
            tf->resume_dst = -1;
        }
    }
    if (rt->prof) keel_prof_task_resume(rt, task);

    while (task->top_frame != NULL && !rt->has_fatal) {
        KeelFrame *f = task->top_frame;
        KeelObjFailure *cur_fail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cur_fail]);

        /* 1. Active panic delivery */
        if (cur_fail != NULL) {
            if (f->kind == KEEL_FRAME_LLVM) {
                if (f->unwinding_failure != NULL) {
                    size_t umark = rt->temp_root_count;
                    size_t r_base = keel_gc_root_push(rt, keel_val_obj(&f->unwinding_failure->hdr));
                    KeelObjFailure *merged = keel_failure_append(rt, r_base, r_cur_fail);
                    f->unwinding_failure = merged;
                    keel_gc_root_pop(rt, umark);
                } else {
                    f->unwinding_failure = cur_fail;
                }
                rt->temp_roots[r_cur_fail] = keel_val_unit();
            } else {
                keel_sched_cont_on_panic(rt, task, f, r_cur_fail);
                continue;
            }
        }

        /* 2. Lexical guard unwinding on LLVM frames */
        if (f->kind == KEEL_FRAME_LLVM && f->unwinding_failure != NULL) {
            if (f->guard_count == 0) {
                rt->temp_roots[r_cur_fail] = keel_val_obj(&f->unwinding_failure->hdr);
                if (rt->prof) {
                    keel_prof_frame_exit(rt, task, f);
                }
                keel_prof_detach_frame(rt, f);
                task->top_frame = f->parent;
                keel_frame_free_rt(rt, f);
                continue;
            }
            KeelGuard g = f->guards[--f->guard_count];
            if (g.kind == KEEL_GUARD_HANDLER) {
                /* Scoped objects created inside the recover body are dead here;
                 * handles created before `recover` sit below the mark. */
                keel_stack_arena_rewind(rt, g.arena_mark, g.arena_epoch);
                f->hdr.pc = g.handler_pc;
                f->hdr.slots[g.handler_slot] = keel_val_obj(&f->unwinding_failure->hdr);
                f->unwinding_failure = NULL;
                continue;
            }
            /* KEEL_GUARD_CLEANUP: run at SAME depth */
            int32_t st = keel_run_cleanup_guard(rt, f, g, f->last_span, -1);
            if (st == KEEL_STEP_PANICKED) {
                if (rt->has_fatal) break;
                rt->temp_roots[r_cur_fail] = task->pending_panic
                    ? keel_val_obj(&task->pending_panic->hdr) : keel_val_unit();
                task->pending_panic = NULL;
            }
            continue;
        }

        /* 3. Step top frame */
        rt->step_yielded = false;
        int32_t st = (f->kind == KEEL_FRAME_LLVM) ? f->step_fn(rt, f) : keel_sched_cont_step(rt, f);
        if (rt->has_fatal) break;

        if (st == KEEL_STEP_DONE) {
            KeelVal res = f->hdr.result;
            if (rt->prof && f->kind == KEEL_FRAME_LLVM) {
                keel_prof_frame_exit(rt, task, f);
            }
            keel_prof_detach_frame(rt, f);
            task->top_frame = f->parent;
            keel_frame_free_rt(rt, f);
            if (task->top_frame != NULL) {
                if (task->top_frame->unwinding_failure == NULL && task->top_frame->resume_dst >= 0) {
                    task->top_frame->hdr.slots[task->top_frame->resume_dst] = res;
                    task->top_frame->resume_dst = -1;
                }
            } else {
                if (rt->prof) keel_prof_task_pause(rt);
                task_finish(rt, task, false, res, NULL);
                rt->current_task = NULL;
                rt->sync_stack_base = prev_stack_base;
                keel_gc_root_pop(rt, mark);
                keel_stack_arena_release(rt, arena_entry);
                rt->stack_arena_epoch++;
                return;
            }
        } else if (st == KEEL_STEP_SUSPENDED) {
            if (task->pending_panic != NULL) {
                /* Synchronous callee raised a recoverable panic and returned
                 * KEEL_STEP_SUSPENDED so unboxed callers spill before unwinding. */
                KeelObjFailure *pf = task->pending_panic;
                task->pending_panic = NULL;
                rt->temp_roots[r_cur_fail] = keel_val_obj(&pf->hdr);
                continue;
            }
            if (task->top_frame == f || task->active_wait != NULL || rt->step_yielded) {
                /* Task parked, self-cancelled, or yielded; return to scheduler loop */
                if (rt->prof) keel_prof_task_pause(rt);
                rt->current_task = NULL;
                rt->sync_stack_base = prev_stack_base;
                keel_gc_root_pop(rt, mark);
                keel_stack_arena_release(rt, arena_entry);
                rt->stack_arena_epoch++;
                return;
            }
            /* Child frame pushed; continue loop immediately */
        } else {
            /* KEEL_STEP_PANICKED */
            KeelObjFailure *pf = task->pending_panic;
            task->pending_panic = NULL;
            if (!pf) pf = keel_alloc_failure(rt, "panic", 5, keel_no_span());
            rt->temp_roots[r_cur_fail] = keel_val_obj(&pf->hdr);
        }
    }

    if (rt->prof) keel_prof_task_pause(rt);

    if (!rt->has_fatal) {
        KeelObjFailure *esc = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cur_fail]);
        if (esc) {
            task_finish(rt, task, true, keel_val_unit(), esc);
        }
    } else {
        task_unlock_fatal_mutexes(rt, task);
    }

    rt->current_task = NULL;
    rt->sync_stack_base = prev_stack_base;
    keel_gc_root_pop(rt, mark);
    keel_stack_arena_release(rt, arena_entry);
    rt->stack_arena_epoch++;
}

void keel_sched_run_until_done(KeelRt *rt) {
    KeelExecState *exec = rt ? rt->exec : NULL;
    if (exec) {
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->mt_active != 0u) {
            exec->q_root_done = 0u;
            exec->q_deadlock_committed = 0u;
            if (!rt->q_in_active) {
                exec->q_active++;
                rt->q_in_active = 1u;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
            }
        }
        keel_os_lock_release(exec->sched_lock);
    }

    uint32_t sched_ticks = 0;
    while (rt->root_task && !rt->root_task->done && !rt->has_fatal) {
        bool mt = false;
        if (exec) {
            keel_os_lock_acquire(exec->sched_lock);
            mt = (exec->mt_active != 0u);
            if (mt && !rt->q_in_active &&
                (rt->ready_len > 0u || (rt->inbox && keel_atomic_load_u32(&rt->inbox->approx_len) != 0u))) {
                exec->q_active++;
                rt->q_in_active = 1u;
                exec->q_epoch++;
                exec->q_candidate_epoch = 0u;
            }
            keel_os_lock_release(exec->sched_lock);
        }

        if (rt->inbox && keel_atomic_load_u32(&rt->inbox->approx_len) != 0u) {
            (void)keel_sched_drain_inbox(rt);
        }
        if (exec && exec->mt_active != 0u) {
            bool worker_fatal = false;
            char *fmsg_copy = NULL;
            keel_os_lock_acquire(exec->sched_lock);
            if (exec->fatal_seen != 0u) {
                worker_fatal = true;
                if (exec->fatal_msg) {
                    size_t fl = strlen(exec->fatal_msg);
                    fmsg_copy = (char *)malloc(fl + 1u);
                    if (fmsg_copy) memcpy(fmsg_copy, exec->fatal_msg, fl + 1u);
                }
            }
            keel_os_lock_release(exec->sched_lock);
            if (worker_fatal) {
                (void)keel_raise_fatal(rt, fmsg_copy ? fmsg_copy : "worker shard fatal error", keel_no_span());
                free(fmsg_copy);
                break;
            }
        }
        if (rt->ready_len == 0) {
            if (mt) {
                if (!shard_idle_quiescence_step(rt, true)) break;
                continue;
            }
            if (keel_reactor_has_waiters(rt)) {
                keel_reactor_poll(rt, -1);
                continue;
            }
            if (rt->inbox && keel_sched_drain_inbox(rt) > 0u) {
                continue;
            }
            /* Astra #6: when an unmanaged external producer shard shares this exec
             * (single-thread mode with rt_refs > 1), sleep on wake bell instead of
             * falsely declaring deadlock. */
            if (exec && keel_atomic_load_u32(&exec->rt_refs) > 1u && rt->wake) {
                keel_shard_wake_wait(rt->wake);
                continue;
            }
            size_t dmark = rt->temp_root_count;
            KeelObjFailure *reason = keel_alloc_failure(
                rt, "async deadlock: no runnable tasks", 33, keel_no_span());
            size_t r_reason = keel_gc_root_push(rt, keel_val_obj(&reason->hdr));
            keel_capture_backtrace_from(rt, r_reason, rt->root_task->top_frame, keel_no_span());
            reason = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_reason]);
            keel_gc_root_pop(rt, dmark);
            if (rt->root_task->active_wait != NULL) {
                task_interrupt(rt, rt->root_task, reason);
                if (rt->ready_len == 0u) continue;
            } else {
                task_finish(rt, rt->root_task, true, keel_val_unit(), reason);
                break;
            }
        } else if (!mt && (++sched_ticks & 63u) == 0u && keel_reactor_has_waiters(rt)) {
            keel_reactor_poll(rt, 0);
        }
        shard_run_ready_one(rt);
    }

    if (exec) {
        keel_os_lock_acquire(exec->sched_lock);
        bool mt = (exec->mt_active != 0u);
        if (mt) {
            if (rt->q_in_active) {
                if (exec->q_active > 0u) exec->q_active--;
                rt->q_in_active = 0u;
            }
            exec->q_root_done = 1u;
            exec->q_epoch++;
            exec->q_candidate_epoch = 0u;
        }
        keel_os_lock_release(exec->sched_lock);
        if (mt && rt->has_fatal) {
            keel_exec_shutdown_workers(exec);
        }
    }
}

/* ============================================================================
 * Runtime ABI Functions Owned by keel_sched.c
 * ============================================================================ */

int32_t keel_rt_tick(KeelRt *rt, KeelFrame *frame, int32_t span_id) {
    if (rt->gc_stress_enabled && keel_rt_nursery_used(rt) > 0) keel_gc_minor(rt);
    if (span_id >= 0) frame->last_span = span_id;
    if (rt->ctfe_budget != NULL) {
        if (*rt->ctfe_budget == 0) {
            return keel_raise_fatal_span_id(rt, "constant evaluation step budget exceeded", frame->last_span);
        }
        (*rt->ctfe_budget)--;
    }
    return KEEL_OK;
}

int32_t keel_rt_const_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t const_idx,
                          int32_t span_id, int32_t next_pc) {
    if (const_idx < 0 || const_idx >= rt->const_count) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Const_get", span_id);
    }
    if (rt->const_states[const_idx] == KEEL_CONST_DONE) {
        frame->hdr.slots[dst] = rt->consts[const_idx];
        return KEEL_OK;
    }
    const char *cname = rt->mod->consts[const_idx].name;
    if (!rt->ctfe_budget) {
        return keel_raise_fatal_fmt2(rt, "missing constant ", cname, keel_get_span(rt, span_id));
    }
    if (rt->const_states[const_idx] == KEEL_CONST_ACTIVE) {
        return keel_raise_fatal_fmt2(rt, "cyclic constant ", cname, keel_get_span(rt, span_id));
    }
    rt->const_states[const_idx] = KEEL_CONST_ACTIVE;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;

    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_CONST_INIT, 1, frame->depth, span_id);
    cf->cont_aux0 = const_idx;
    keel_task_push_frame(rt->current_task, cf);

    int32_t fn_id = rt->mod->consts[const_idx].fn_id;
    int32_t st = keel_push_llvm_call(rt, cf, fn_id, NULL, 0, frame->depth + 1, span_id, 0, -1);
    if (st == KEEL_STEP_PANICKED) {
        rt->const_states[const_idx] = KEEL_CONST_UNINIT;
        keel_prof_detach_frame(rt, cf);
        rt->current_task->top_frame = cf->parent;
        keel_frame_free_rt(rt, cf);
    }
    return st;
}

int32_t keel_rt_call_direct(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t fn_id,
                            const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    /* Zero-copy synchronous direct-call fast path when not profiling or in bounded CTFE. */
    if (!rt->prof && !rt->ctfe_budget && frame && frame->kind == KEEL_FRAME_LLVM &&
        next_pc >= 0 && rt->mod && fn_id >= 0 && fn_id < rt->mod->fn_count &&
        rt->sync_call_depth < 48u && !rt->has_fatal &&
        !rt->current_task->pending_panic && !rt->current_task->pending_cancel) {
        const KeelFnDesc *desc = &rt->mod->fns[fn_id];
        int32_t call_depth = frame->depth + 1;
        if (call_depth <= rt->max_call_depth && argc == desc->param_count) {
            volatile uint8_t stack_probe = 0;
            uintptr_t sp = (uintptr_t)&stack_probe;
            uintptr_t stack_used = (rt->sync_stack_base != 0)
                ? ((sp > rt->sync_stack_base) ? (sp - rt->sync_stack_base) : (rt->sync_stack_base - sp))
                : (192u * 1024u);
            if (stack_used < (192u * 1024u)) {
                KeelFrame *callee = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, call_depth, span_id);
                callee->fn_id = fn_id;
                callee->step_fn = desc->step;
                callee->hdr.pc = desc->entry_pc;
                const KeelVal *src_slots = frame->hdr.slots;
                KeelVal *dst_slots = callee->hdr.slots;
                const int32_t *pslots = desc->param_slots;
                for (int32_t i = 0; i < argc; i++) {
                    dst_slots[pslots[i]] = src_slots[args[i]];
                }
                if (span_id >= 0) frame->last_span = span_id;
                frame->hdr.pc = next_pc;
                frame->resume_dst = dst;
                KeelObjTask *task = rt->current_task;
                keel_task_push_frame(task, callee);
                rt->sync_call_depth++;
                int32_t st = callee->step_fn(rt, callee);
                rt->sync_call_depth--;
                if (rt->has_fatal) return KEEL_STEP_PANICKED; /* fatal aborts scheduler; callee stays linked for backtrace & rt destroy */
                task = rt->current_task;
                if (st == KEEL_STEP_DONE && task && task->top_frame == callee && !task->pending_panic && !task->pending_cancel) {
                    KeelVal res = callee->hdr.result;
                    task->top_frame = callee->parent;
                    keel_frame_free_rt(rt, callee);
                    if (dst >= 0) {
                        frame->hdr.slots[dst] = res;
                        frame->resume_dst = -1;
                    }
                    return KEEL_OK;
                }
                if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
                    return KEEL_STEP_SUSPENDED;
                }
                return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
            }
        }
    }
    KeelVal stack_vals[32];
    KeelVal *vals = (argc <= 32) ? stack_vals : (KeelVal *)malloc((size_t)argc * sizeof(KeelVal));
    if (!vals) abort();
    for (int32_t i = 0; i < argc; i++) vals[i] = frame->hdr.slots[args[i]];
    int32_t st = keel_push_llvm_call(rt, frame, fn_id, vals, argc, frame->depth + 1, span_id, dst, next_pc);
    if (vals != stack_vals) free(vals);
    return st;
}

int32_t keel_rt_call_indirect(KeelRt *rt, KeelFrame *frame, int32_t dst,
                              const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_indirect", span_id);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: expected closure", span_id);
    }
    int32_t extra_n = argc - 1;
    KeelVal stack_vals[32];
    KeelVal *extra = (extra_n <= 32) ? stack_vals : (KeelVal *)malloc((size_t)extra_n * sizeof(KeelVal));
    if (!extra) abort();
    for (int32_t i = 0; i < extra_n; i++) extra[i] = frame->hdr.slots[args[i + 1]];
    int32_t st = keel_push_closure_call(rt, frame, cl, extra, extra_n, frame->depth + 1, span_id, dst, next_pc);
    if (extra != stack_vals) free(extra);
    return st;
}

int32_t keel_rt_call_witness(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *method_name,
                             const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
    KeelObjEvidence *ev = (KeelObjEvidence *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ev || ev->hdr.kind != KEEL_OBJ_EVIDENCE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
    }

    char target_stack[256];
    char *target = keel_format_owner_method(ev->owner, method_name, target_stack, sizeof(target_stack));
    int32_t fn_id = keel_find_fn_by_name(rt, target);
    if (target != target_stack) free(target);

    if (fn_id >= 0) {
        int32_t dep_n = (int32_t)ev->len;
        int32_t rest_n = argc - 1;
        int32_t total = dep_n + rest_n;
        KeelVal stack_vals[32];
        KeelVal *vals = (total <= 32) ? stack_vals : (KeelVal *)malloc((size_t)total * sizeof(KeelVal));
        if (!vals) abort();
        for (int32_t i = 0; i < dep_n; i++) vals[i] = ev->deps[i];
        for (int32_t i = 0; i < rest_n; i++) vals[dep_n + i] = frame->hdr.slots[args[i + 1]];
        int32_t st = keel_push_llvm_call(rt, frame, fn_id, vals, total, frame->depth + 1, span_id, dst, next_pc);
        if (vals != stack_vals) free(vals);
        return st;
    }

    if (strcmp(method_name, "show") == 0 && argc == 2) {
        bool ok = false;
        KeelVal s = keel_scalar_string_val(rt, frame->hdr.slots[args[1]], &ok);
        if (!ok) return keel_raise_fatal_span_id(rt, "invalid verified IR: witness show", span_id);
        frame->hdr.slots[dst] = s;
        return KEEL_OK;
    }
    if (strcmp(method_name, "eq") == 0 && argc == 3) {
        KeelVal a = frame->hdr.slots[args[1]];
        KeelVal b = frame->hdr.slots[args[2]];
        int eq = keel_try_equal_sync(rt, true, a, b, 0);
        if (eq >= 0) {
            frame->hdr.slots[dst] = keel_val_bool(eq != 0);
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        size_t ra = keel_gc_root_push(rt, a);
        size_t rb = keel_gc_root_push(rt, b);
        int32_t st = keel_start_cont_equal(rt, frame, dst, next_pc, span_id, true, false, ra, rb);
        keel_gc_root_pop(rt, mark);
        return st;
    }
    if (strcmp(method_name, "hash") == 0 && argc == 3) {
        KeelVal key = frame->hdr.slots[args[1]];
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(frame->hdr.slots[args[2]]);
        if (!hs || hs->hdr.kind != KEEL_OBJ_HASH_STATE) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: witness hash", span_id);
        }
        int64_t new_h = 0;
        if (keel_try_hash_sync(hs->state, key, &new_h, 0)) {
            hs->state = new_h;
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        size_t rk = keel_gc_root_push(rt, key);
        size_t rhs = keel_gc_root_push(rt, frame->hdr.slots[args[2]]);
        int32_t st = keel_start_cont_hash(rt, frame, dst, next_pc, span_id, rk, hs->state, rhs, true);
        keel_gc_root_pop(rt, mark);
        return st;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
}

static void frame_push_guard(KeelFrame *frame, KeelGuard g) {
    if (frame->guard_count == frame->guard_cap) {
        if (frame->guards == NULL) {
            frame->guards = frame->inline_guards;
            frame->guard_cap = KEEL_FRAME_INLINE_GUARDS;
        } else {
            int32_t new_cap = frame->guard_cap * 2;
            KeelGuard *ng;
            if (frame->guards == frame->inline_guards) {
                ng = (KeelGuard *)malloc((size_t)new_cap * sizeof(KeelGuard));
                if (!ng) abort();
                memcpy(ng, frame->inline_guards, (size_t)frame->guard_count * sizeof(KeelGuard));
            } else {
                ng = (KeelGuard *)realloc(frame->guards, (size_t)new_cap * sizeof(KeelGuard));
                if (!ng) abort();
            }
            frame->guards = ng;
            frame->guard_cap = new_cap;
        }
    }
    frame->guards[frame->guard_count++] = g;
}

int32_t keel_rt_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot) {
    (void)rt;
    KeelGuard g;
    g.kind = KEEL_GUARD_CLEANUP;
    g.handler_pc = 0;
    g.handler_slot = KEEL_CLEANUP_CLOSURE;
    g.cleanup = frame->hdr.slots[cb_slot];
    g.arena_mark = 0;
    g.arena_epoch = 0; /* cleanups never rewind the stack arena */
    g.fast_imm = 0;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_fast_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst,
                             int32_t fn_id, int32_t mode, int32_t cap_slot, int64_t imm) {
    (void)rt;
    KeelGuard g;
    g.kind = KEEL_GUARD_CLEANUP;
    g.handler_pc = fn_id;
    g.handler_slot = mode;
    g.cleanup = (cap_slot >= 0) ? frame->hdr.slots[cap_slot] : keel_val_unit();
    g.arena_mark = 0;
    g.arena_epoch = 0;
    g.fast_imm = imm;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_defer_run(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t span_id, int32_t next_pc) {
    if (frame->guard_count <= 0 || frame->guards[frame->guard_count - 1].kind != KEEL_GUARD_CLEANUP) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Defer_run", span_id);
    }
    KeelGuard g = frame->guards[--frame->guard_count];
    frame->hdr.slots[dst] = keel_val_unit();
    return keel_run_cleanup_guard(rt, frame, g, span_id, next_pc);
}

int32_t keel_rt_recover_enter(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t handler_pc, int32_t handler_slot) {
    KeelGuard g;
    g.kind = KEEL_GUARD_HANDLER;
    g.handler_pc = handler_pc;
    g.handler_slot = handler_slot;
    g.cleanup = keel_val_unit();
    g.arena_mark = rt->stack_arena_used;
    g.arena_epoch = rt->stack_arena_epoch;
    g.fast_imm = 0;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_recover_exit(KeelRt *rt, KeelFrame *frame, int32_t dst) {
    if (frame->guard_count <= 0 || frame->guards[frame->guard_count - 1].kind != KEEL_GUARD_HANDLER) {
        return keel_raise_fatal(rt, "invalid verified IR: Recover_exit", keel_no_span());
    }
    frame->guard_count--;
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

static KeelObjFailure *alloc_failure_str_rooted(KeelRt *rt, size_t str_root, KeelSpan at) {
    KeelObjFailure *f = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));
    KeelObjString *ps = (KeelObjString *)keel_val_as_obj(rt->temp_roots[str_root]);
    f->primary = ps;
    f->at = at;
    f->sup_len = 0;
    f->sup_msgs = NULL;
    f->sup_spans = NULL;
    f->bt_frames = NULL;
    f->bt_len = 0;
    f->bt_omitted = 0;
    keel_gc_write_barrier_obj(rt, &f->hdr, &ps->hdr);
    return f;
}

int32_t keel_rt_panic(KeelRt *rt, KeelFrame *frame, int32_t msg_slot, int32_t span_id) {
    KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[msg_slot]);
    if (!o || o->kind != KEEL_OBJ_STRING) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Panic", span_id);
    }
    size_t mark = rt->temp_root_count;
    size_t r_s = keel_gc_root_push(rt, frame->hdr.slots[msg_slot]);
    KeelSpan at = keel_get_span(rt, span_id >= 0 ? span_id : frame->last_span);
    KeelObjFailure *f = alloc_failure_str_rooted(rt, r_s, at);
    size_t r_f = keel_gc_root_push(rt, keel_val_obj(&f->hdr));
    const KeelFrame *bt_top = (rt->current_task && rt->current_task->top_frame)
                                  ? rt->current_task->top_frame
                                  : rt->bt_parent_frame;
    if (bt_top) {
        keel_capture_backtrace_from(rt, r_f, bt_top, at);
    }
    f = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_f]);
    if (rt->current_task) {
        rt->current_task->pending_panic = f;
        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &f->hdr);
    } else {
        rt->has_fatal = true;
        rt->fatal_failure = f;
    }
    keel_gc_root_pop(rt, mark);
    return KEEL_STEP_PANICKED;
}

/* Per-shard KeelObjGuard allocation (NO shared m->has_cached_guard!).
 * Prefers the scoped stack arena; falls back to the caller shard's nursery. */
static KeelObjGuard *mutex_guard(KeelRt *rt, size_t r_m, size_t r_val) {
    KeelObjGuard *g = (KeelObjGuard *)keel_gc_alloc_scoped(rt, KEEL_OBJ_GUARD, sizeof(*g));
    KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(rt->temp_roots[r_m]);
    KeelVal v = rt->temp_roots[r_val];
    g->mutex = m;
    g->val = v;
    g->local_dirty = 0u;
    keel_gc_write_barrier_obj(rt, &g->hdr, &m->hdr);
    keel_gc_write_barrier(rt, &g->hdr, v);
    return g;
}

int32_t keel_rt_mutex_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                         const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 1) {
        KeelVal v = frame->hdr.slots[args[0]];
        KeelSendBlob *init_blob = NULL;
        if (v.tag == KEEL_VAL_OBJ && v.payload != 0) {
            char ebuf[128];
            init_blob = keel_send_encode_val(rt, v, true, ebuf, sizeof(ebuf));
            if (!init_blob) {
                return keel_raise_fatal_span_id(rt, ebuf[0] ? ebuf : "non-Sendable Mutex value", span_id);
            }
        }
        uint64_t init_bytes = init_blob ? (uint64_t)keel_send_blob_est_bytes(init_blob) : 0u;
        uint64_t hdr_bytes = (uint64_t)sizeof(KeelSharedMutex);
        if (!keel_exec_shared_budget_reserve(rt->exec, hdr_bytes + init_bytes)) {
            if (init_blob) keel_send_blob_free(init_blob);
            return keel_raise_panic(rt, frame, "shared memory budget exceeded", span_id);
        }
        /* shared_hdr_init also accounts hdr_bytes; subtract pre-reserved hdr_bytes right after. */
        KeelSharedMutex *sm = keel_shared_mutex_new(rt->exec);
        keel_exec_shared_account_sub(rt->exec, hdr_bytes);
        if (init_blob) {
            sm->mode = (uint8_t)KEEL_MTX_VAL_BLOB;
            sm->blob = init_blob;
        } else {
            sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
            sm->scalar_val = v;
        }
        KeelObjMutex *m = keel_wrap_shared_mutex(rt, sm);
        keel_shared_release(&sm->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&m->hdr);
        return KEEL_OK;
    }
    if (strcmp(op, "get") == 0 && argc == 1) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD || !g->mutex) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.get", span_id);
        }
        frame->hdr.slots[dst] = g->val;
        return KEEL_OK;
    }
    if (strcmp(op, "set") == 0 && argc == 2) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD || !g->mutex) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.set", span_id);
        }
        KeelVal v = frame->hdr.slots[args[1]];
        g->val = v;
        g->local_dirty = 1u;
        keel_gc_write_barrier(rt, &g->hdr, v);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "with_lock") == 0 && argc == 2) {
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (!m || m->hdr.kind != KEEL_OBJ_MUTEX || !m->shared ||
            !cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.with_lock", span_id);
        }
        KeelSharedMutex *sm = m->shared;
        uintptr_t self_rt = (uintptr_t)rt;
        if (keel_atomic_load_ptr(&sm->owner_rt) == self_rt) {
            return keel_raise_panic(rt, frame, "mutex already locked", span_id);
        }
        keel_os_lock_acquire(sm->os_lock);
        if (sm->poisoned) {
            keel_os_lock_release(sm->os_lock);
            return keel_raise_panic(rt, frame, "mutex poisoned", span_id);
        }
        sm->locked = 1u;
        keel_atomic_store_ptr(&sm->owner_rt, self_rt);
        rt->held_mutex_count++;

        KeelVal init_val;
        if (sm->mode == (uint8_t)KEEL_MTX_VAL_BLOB && sm->blob) {
            init_val = keel_send_decode_val(rt, sm->blob);
            if (rt->has_fatal) {
                m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
                mutex_unlock_rt(rt, m, NULL, false);
                return KEEL_STEP_PANICKED;
            }
        } else {
            init_val = sm->scalar_val;
        }

        size_t root_mark = rt->temp_root_count;
        size_t r_m = keel_gc_root_push(rt, frame->hdr.slots[args[0]]);
        size_t r_val = keel_gc_root_push(rt, init_val);
        KeelObjGuard *guard = mutex_guard(rt, r_m, r_val);
        size_t guard_mark = 0;
        uint64_t guard_epoch = 0;
        if (rt->stack_arena_base != NULL && keel_stack_arena_contains(rt, guard)) {
            guard_mark = (size_t)((uint8_t *)guard - rt->stack_arena_base);
            guard_epoch = rt->stack_arena_epoch;
        }
        /* The callback can clear its guard parameter before its last safepoint. */
        keel_gc_root_pop(rt, root_mark);
        size_t rg = keel_gc_root_push(rt, keel_val_obj(&guard->hdr));
        m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);

        /* Fast path: run synchronous closure without allocating KEEL_FRAME_CONT_MUTEX_LOCK
         * or returning through the scheduler trampoline. Falls back by splicing cf on suspend/panic. */
        if (rt->mod && cl->fn_id >= 0 && cl->fn_id < rt->mod->fn_count) {
            const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
            if (desc->param_count > 0 && cl->len == (size_t)(desc->param_count - 1) &&
                !rt->prof && !rt->ctfe_budget && !rt->has_fatal &&
                rt->current_task && rt->current_task->top_frame == frame && frame->kind == KEEL_FRAME_LLVM &&
                !rt->current_task->pending_panic && !rt->current_task->pending_cancel) {
                int32_t cap_n = desc->param_count - 1;
                KeelFrame *callee = keel_fast_enter_sync(rt, frame, cl->fn_id, desc->slot_count,
                                                         desc->entry_pc, desc->step, span_id, 0);
                if (callee) {
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
                    for (int32_t i = 0; i < cap_n; i++) {
                        callee->hdr.slots[desc->param_slots[i]] = cl->captures[i];
                    }
                    callee->hdr.slots[desc->param_slots[cap_n]] = rt->temp_roots[rg];
                    int32_t st = callee->step_fn(rt, callee);
                    rt->sync_call_depth--;
                    m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
                    KeelObjGuard *g_cur = (KeelObjGuard *)keel_val_as_obj(rt->temp_roots[rg]);
                    KeelObjTask *task = rt->current_task;
                    if (!rt->has_fatal && st == KEEL_STEP_DONE && task && task->top_frame == callee &&
                        !task->pending_panic && !task->pending_cancel) {
                        mutex_unlock_rt(rt, m, g_cur, false);
                        keel_gc_root_pop(rt, root_mark);
                        KeelVal res = callee->hdr.result;
                        task->top_frame = callee->parent;
                        if (guard_epoch != 0 && guard_mark < rt->stack_arena_used) {
                            keel_stack_arena_rewind(rt, guard_mark, guard_epoch);
                        }
                        keel_frame_free_guards(callee);
                        int32_t b = callee->pool_bucket;
                        if (b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
                            callee->parent = rt->frame_pool[b];
                            rt->frame_pool[b] = callee;
                            rt->frame_pool_count[b]++;
                        } else {
                            free(callee);
                        }
                        if (dst >= 0) frame->hdr.slots[dst] = res;
                        frame->resume_dst = -1;
                        return KEEL_OK;
                    }
                    if (rt->has_fatal) {
                        mutex_unlock_rt(rt, m, g_cur, true);
                        keel_gc_root_pop(rt, root_mark);
                        return KEEL_STEP_PANICKED;
                    }
                    /* Slow path (suspend, panic, cancel, or deferred unwind):
                     * splice KEEL_FRAME_CONT_MUTEX_LOCK right above `frame` so
                     * normal completion/unwinding owns unlock & poisoning. */
                    frame->hdr.pc = next_pc;
                    frame->resume_dst = dst;
                    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 3, frame->depth, span_id);
                    cf->arena_mark = guard_mark;
                    cf->arena_epoch = guard_epoch;
                    cf->resume_dst = 1;
                    cf->hdr.slots[0] = keel_val_obj(&m->hdr);
                    cf->hdr.slots[2] = keel_val_obj(&g_cur->hdr);
                    keel_gc_root_pop(rt, root_mark);
                    if (st == KEEL_STEP_DONE && task && task->top_frame == callee) {
                        cf->hdr.slots[1] = callee->hdr.result;
                        cf->parent = frame;
                        task->top_frame = cf;
                        keel_frame_free_guards(callee);
                        int32_t b = callee->pool_bucket;
                        if (b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
                            callee->parent = rt->frame_pool[b];
                            rt->frame_pool[b] = callee;
                            rt->frame_pool_count[b]++;
                        } else {
                            free(callee);
                        }
                        return KEEL_STEP_SUSPENDED;
                    }
                    KeelFrame *child = task ? task->top_frame : NULL;
                    while (child && child->parent != frame) child = child->parent;
                    if (child) {
                        cf->parent = frame;
                        child->parent = cf;
                    } else if (task) {
                        cf->parent = task->top_frame;
                        task->top_frame = cf;
                    } else {
                        mutex_unlock_rt(rt, m, g_cur, st == KEEL_STEP_PANICKED);
                        keel_frame_free_rt(rt, cf);
                        return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                    }
                    if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
                        return KEEL_STEP_SUSPENDED;
                    }
                    return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                }
                m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
                cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            }
        }

        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;

        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 3, frame->depth, span_id);
        cf->arena_mark = guard_mark;
        cf->arena_epoch = guard_epoch;
        cf->hdr.slots[0] = keel_val_obj(&m->hdr);
        cf->hdr.slots[2] = rt->temp_roots[rg];
        keel_task_push_frame(rt->current_task, cf);
        keel_gc_root_pop(rt, root_mark);

        KeelVal gv = cf->hdr.slots[2];
        int32_t st = cl->len == 0
            ? keel_push_llvm_call(rt, cf, cl->fn_id, &gv, 1, frame->depth + 1, span_id, 1, -1)
            : keel_push_closure_call(rt, cf, cl, &gv, 1, frame->depth + 1, span_id, 1, -1);
        if (st == KEEL_STEP_PANICKED) {
            m = (KeelObjMutex *)keel_val_as_obj(cf->hdr.slots[0]);
            KeelObjGuard *g_cur = (KeelObjGuard *)keel_val_as_obj(cf->hdr.slots[2]);
            mutex_unlock_rt(rt, m, g_cur, true);
            keel_prof_detach_frame(rt, cf);
            rt->current_task->top_frame = cf->parent;
            keel_frame_free_rt(rt, cf);
        }
        return st;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex_op", span_id);
}

static void channel_push_msg_locked(KeelSharedChannel *sc, KeelChanMsg cm) {
    size_t cap = sc->msg_cap;
    if (sc->msg_len == cap) {
        size_t new_cap = cap ? cap * 2u : 8u;
        KeelChanMsg *nb = (KeelChanMsg *)calloc(new_cap, sizeof(KeelChanMsg));
        if (!nb) abort();
        for (size_t i = 0; i < sc->msg_len; i++) {
            nb[i] = sc->msgs[(sc->msg_head + i) % cap];
        }
        free(sc->msgs);
        sc->msgs = nb;
        sc->msg_head = 0u;
        sc->msg_cap = new_cap;
        cap = new_cap;
    }
    size_t tail = (sc->msg_head + sc->msg_len) % cap;
    sc->msgs[tail] = cm;
    sc->msg_len++;
}

int32_t keel_rt_channel_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                           const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 0) {
        uint64_t ch_bytes = (uint64_t)sizeof(KeelSharedChannel);
        if (!keel_exec_shared_budget_reserve(rt->exec, ch_bytes)) {
            return keel_raise_panic(rt, frame, "shared memory budget exceeded", span_id);
        }
        KeelSharedChannel *sc = keel_shared_channel_new(rt->exec);
        keel_exec_shared_account_sub(rt->exec, ch_bytes);
        KeelObjChannel *ch = keel_wrap_shared_channel(rt, sc);
        keel_shared_release(&sc->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&ch->hdr);
        return KEEL_OK;
    }
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    KeelObjChannel *ch = (KeelObjChannel *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ch || ch->hdr.kind != KEEL_OBJ_CHANNEL || !ch->shared) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    }
    KeelSharedChannel *sc = ch->shared;

    if (strcmp(op, "send") == 0 && argc == 2) {
        KeelVal msg = frame->hdr.slots[args[1]];
        KeelSendBlob *blob = NULL;
        bool is_obj = (msg.tag == KEEL_VAL_OBJ && msg.payload != 0);
        /* Encode before acquiring sc->os_lock so lock nesting depth stays strictly 1. */
        if (is_obj) {
            char ebuf[128];
            blob = keel_send_encode_val(rt, msg, true, ebuf, sizeof(ebuf));
            if (!blob) {
                return keel_raise_fatal_span_id(rt, ebuf[0] ? ebuf : "non-Sendable Channel message", span_id);
            }
        }
        KeelWaitToken *woken_tok = NULL;
        keel_os_lock_acquire(sc->os_lock);
        if (sc->closed) {
            keel_os_lock_release(sc->os_lock);
            if (blob) keel_send_blob_free(blob);
            return keel_raise_panic(rt, frame, "send on closed channel", span_id);
        }
        while (sc->readers_head) {
            KeelWaitNode *n = sc->readers_head;
            waiter_list_unlink(&sc->readers_head, &sc->readers_tail, n);
            KeelWaitToken *tok = n->token;
            if (tok) tok->node = NULL;
            keel_wait_node_free(n);
            if (!tok) continue;
            if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
                woken_tok = tok;
                break;
            }
            keel_token_release(tok);
        }
        if (!woken_tok) {
            uint64_t bbytes = blob ? (uint64_t)keel_send_blob_est_bytes(blob) : 0u;
            if (bbytes > 0u && !keel_exec_shared_budget_reserve(sc->hdr.exec, bbytes)) {
                keel_os_lock_release(sc->os_lock);
                keel_send_blob_free(blob);
                return keel_raise_panic(rt, frame, "shared memory budget exceeded", span_id);
            }
            KeelChanMsg cm;
            memset(&cm, 0, sizeof(cm));
            if (blob) {
                cm.is_blob = 1u;
                cm.u.blob = blob;
                blob = NULL;
            } else {
                cm.is_blob = 0u;
                cm.u.scalar = msg;
            }
            channel_push_msg_locked(sc, cm);
            keel_os_lock_release(sc->os_lock);
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        keel_os_lock_release(sc->os_lock);
        wake_channel_waiter_cross(rt, woken_tok, false, msg, blob);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }

    if (strcmp(op, "recv") == 0 && argc == 1) {
        KeelChanMsg cm;
        memset(&cm, 0, sizeof(cm));
        bool has_msg = false;
        bool is_closed = false;
        keel_os_lock_acquire(sc->os_lock);
        if (sc->msg_len > 0u) {
            cm = sc->msgs[sc->msg_head];
            memset(&sc->msgs[sc->msg_head], 0, sizeof(KeelChanMsg));
            sc->msg_head = (sc->msg_head + 1u) % sc->msg_cap;
            sc->msg_len--;
            has_msg = true;
        } else if (sc->closed) {
            is_closed = true;
        } else {
            frame->hdr.pc = next_pc;
            frame->resume_dst = dst;
            task_park_channel(rt, rt->current_task, sc);
            keel_os_lock_release(sc->os_lock);
            if (rt->current_task->pending_cancel) {
                KeelObjFailure *reason = rt->current_task->pending_cancel;
                rt->current_task->pending_cancel = NULL;
                task_interrupt(rt, rt->current_task, reason);
            }
            return KEEL_STEP_SUSPENDED;
        }
        keel_os_lock_release(sc->os_lock);

        if (has_msg) {
            KeelVal payload = cm.u.scalar;
            if (cm.is_blob && cm.u.blob) {
                keel_exec_shared_account_sub(sc->hdr.exec, (uint64_t)keel_send_blob_est_bytes(cm.u.blob));
                payload = keel_send_decode_val(rt, cm.u.blob);
                keel_send_blob_free(cm.u.blob);
            }
            size_t mark = rt->temp_root_count;
            size_t r_p = keel_gc_root_push(rt, payload);
            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_p)->hdr);
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
        (void)is_closed;
        frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        return KEEL_OK;
    }

    if (strcmp(op, "close") == 0 && argc == 1) {
        KeelWaitNode *readers = NULL;
        keel_os_lock_acquire(sc->os_lock);
        sc->closed = 1u;
        readers = keel_waiter_list_detach_all_locked(&sc->readers_head, &sc->readers_tail);
        keel_os_lock_release(sc->os_lock);

        while (readers) {
            KeelWaitNode *n = readers;
            readers = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (!tok) continue;
            if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
                wake_channel_waiter_cross(rt, tok, true, keel_val_unit(), NULL);
            } else {
                keel_token_release(tok);
            }
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
}

int32_t keel_rt_task_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                        const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc != 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
    KeelObjTask *target = (KeelObjTask *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!target || target->hdr.kind != KEEL_OBJ_TASK || !target->shared) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
    }
    if (strcmp(op, "cancel") == 0) {
        task_cancel(rt, target, span_id);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "join") == 0) {
        if (keel_atomic_load_u32(&target->shared->done) != 0u) {
            frame->hdr.slots[dst] = materialize_task_join_result(rt, target);
            return KEEL_OK;
        }
        if (span_id >= 0) frame->last_span = span_id;
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_TASK_JOIN, 1, frame->depth, span_id);
        cf->hdr.slots[0] = keel_val_obj(&target->hdr);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
}

static KeelRt *pick_spawn_target_rt(KeelRt *rt, KeelObjTask *owner) {
#if defined(__wasi__)
    (void)owner;
    return rt;
#else
    if (!rt || !rt->exec) return rt;
    KeelPoolGroup *pool = owner ? owner->active_pool : NULL;
    if (pool && keel_atomic_load_u32(&pool->closed) == 0u) {
        /* An open async.pool is authoritative even for threads==1 (Astra #5). */
        if (pool->shard_count <= 1u || !pool->workers) return pool->owner_rt;
        uint32_t idx = keel_atomic_fetch_add_u32(&pool->next_rr, 1u) % pool->shard_count;
        if (idx == 0u) return pool->owner_rt;
        if (idx - 1u < pool->worker_count && pool->workers[idx - 1u]) {
            return pool->workers[idx - 1u];
        }
        return pool->owner_rt;
    }
    KeelExecState *exec = rt->exec;
    if (exec->configured_threads > 1u && !rt->ctfe_budget) {
        if (exec->shard_count == 1u && !rt->is_worker_shard) {
            (void)keel_exec_ensure_mt(rt, true, false);
        }
        KeelRt *chosen = rt;
        keel_os_lock_acquire(exec->sched_lock);
        if (exec->shard_count > 1u && exec->shards && exec->workers_stop == 0u) {
            uint32_t idx = keel_atomic_fetch_add_u32(&exec->spawn_rr, 1u) % exec->shard_count;
            if (exec->shards[idx]) chosen = exec->shards[idx];
        }
        keel_os_lock_release(exec->sched_lock);
        return chosen;
    }
    return rt;
#endif
}

int32_t keel_rt_async_spawn(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot, int32_t span_id) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_spawn", span_id);
    }
    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    if ((int32_t)cl->len != desc->param_count) {
        return keel_raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
    }

    KeelObjTask *owner = rt->current_task;
    KeelRt *target_rt = pick_spawn_target_rt(rt, owner);

    if (target_rt != rt && target_rt && target_rt->inbox) {
        char ebuf[128];
        ebuf[0] = '\0';
        KeelSendBlob *cl_blob = keel_send_encode_val(rt, frame->hdr.slots[cb_slot], true, ebuf, sizeof(ebuf));
        if (!cl_blob) {
            return keel_raise_fatal_span_id(rt, ebuf[0] ? ebuf : "non-Sendable closure in async.spawn", span_id);
        }
        size_t mark = rt->temp_root_count;
        size_t r_sc = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
        uint32_t tid = rt->exec ? keel_atomic_fetch_add_u32(&rt->exec->next_task_id, 1u)
                                : keel_atomic_fetch_add_u32(&rt->next_task_id, 1u);
        KeelSharedTask *st = keel_shared_task_new(rt->exec, target_rt, tid, NULL);
        keel_atomic_store_u32(&st->exported, 1u);

        KeelObjTask *proxy = keel_wrap_shared_task(rt, st);
        size_t r_px = keel_gc_root_push(rt, keel_val_obj(&proxy->hdr));
        KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[r_sc]);
        KeelSharedScope *ss_ref = (sc && sc->shared) ? keel_shared_scope_retain(sc->shared) : NULL;
        if (sc) {
            if (sc->shared) {
                st->scope_reg_seq = keel_atomic_fetch_add_u64(&sc->shared->next_seq, 1u) + 1u;
            }
            if ((sc->is_imported || rt->is_worker_shard) && sc->shared) {
                keel_shared_scope_add_task(sc->shared, st);
            } else {
                scope_add_task_rooted(rt, r_sc, (KeelObjTask *)keel_val_as_obj(rt->temp_roots[r_px]));
            }
        }

        KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
        if (!msg) abort();
        msg->kind = KEEL_MPSC_TASK_SPAWN;
        msg->is_blob = 1u;
        msg->payload_blob = cl_blob;
        msg->shared_task = st; /* transfers initial ref from keel_shared_task_new */
        msg->shared_scope = ss_ref;
        msg->pool_group = keel_pool_retain(owner->active_pool);
        msg->cancel_span = keel_get_span(rt, span_id);

        if (!mpsc_push_counted(rt->exec, target_rt->inbox, msg)) {
            keel_shared_task_abandon(st);
        }
        frame->hdr.slots[dst] = rt->temp_roots[r_px];
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }

    size_t mark = rt->temp_root_count;
    size_t r_sc = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
    KeelObjTask *child = keel_sched_task_create_rooted(rt, r_sc);
    child->active_pool = keel_pool_retain(owner->active_pool);
    /* Reload closure after potential GC */
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    desc = &rt->mod->fns[cl->fn_id];
    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, span_id);
    entry_f->fn_id = cl->fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    for (size_t i = 0; i < cl->len; i++) {
        entry_f->hdr.slots[desc->param_slots[i]] = cl->captures[i];
    }
    keel_task_push_frame(child, entry_f);
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[r_sc]);
    if (sc != NULL) {
        if (sc->shared) {
            child->shared->scope_reg_seq = keel_atomic_fetch_add_u64(&sc->shared->next_seq, 1u) + 1u;
        }
        if ((sc->is_imported || rt->is_worker_shard) && sc->shared) {
            keel_atomic_store_u32(&child->shared->exported, 1u);
            keel_shared_scope_add_task(sc->shared, child->shared);
        } else {
            scope_add_task_rooted(rt, r_sc, child);
        }
    }
    keel_sched_task_schedule_launch(rt, child);
    keel_gc_root_pop(rt, mark);

    frame->hdr.slots[dst] = keel_val_obj(&child->hdr);
    return KEEL_OK;
}

int32_t keel_rt_async_await(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t val_slot,
                            int32_t span_id, int32_t next_pc) {
    if (span_id >= 0) frame->last_span = span_id;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;
    task_park_yield(rt, rt->current_task, frame->hdr.slots[val_slot]);
    return KEEL_STEP_SUSPENDED;
}

static int32_t async_scope_enter_with_pool(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot,
                                           int32_t span_id, int32_t next_pc, KeelPoolGroup *owned_pool) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        if (owned_pool) {
            keel_pool_shutdown(owned_pool);
            keel_pool_release(owned_pool);
        }
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_scope", span_id);
    }
    KeelObjTask *owner = rt->current_task;
    size_t mark = rt->temp_root_count;
    size_t r_prev = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
    KeelObjScope *new_sc = keel_sched_alloc_scope(rt);
    size_t r_cur = keel_gc_root_push(rt, keel_val_obj(&new_sc->hdr));

    /* Reload after allocation */
    new_sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[r_cur]);
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    owner->scope = new_sc;
    keel_gc_write_barrier_obj(rt, &owner->hdr, &new_sc->hdr);

    if (span_id >= 0) frame->last_span = span_id;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;

    KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, frame->depth, span_id);
    sf->hdr.slots[0] = rt->temp_roots[r_prev];
    sf->hdr.slots[1] = rt->temp_roots[r_cur];
    sf->cont_state = 0;
    if (owned_pool) {
        sf->cont_pool_prev = owner->active_pool; /* transfers owner's ref */
        sf->cont_pool_owned = keel_pool_retain(owned_pool);
        owner->active_pool = owned_pool; /* transfers caller's initial ref */
    }
    keel_task_push_frame(owner, sf);

    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    int32_t extra_n = ((int32_t)cl->len < desc->param_count) ? 1 : 0;
    KeelVal sc_arg = rt->temp_roots[r_cur];
    int32_t st = keel_push_closure_call(rt, sf, cl, extra_n ? &sc_arg : NULL, extra_n,
                                   frame->depth + 1, span_id, 2, -1);
    keel_gc_root_pop(rt, mark);
    if (st == KEEL_STEP_PANICKED) {
        return KEEL_STEP_PANICKED;
    }
    return st;
}

int32_t keel_rt_async_scope(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot,
                            int32_t span_id, int32_t next_pc) {
    return async_scope_enter_with_pool(rt, frame, dst, cb_slot, span_id, next_pc, NULL);
}

int32_t keel_sched_async_pool(KeelRt *rt, KeelFrame *frame, int32_t dst,
                              int32_t threads_slot, int32_t cb_slot,
                              int32_t span_id, int32_t next_pc) {
    KeelVal tv = frame->hdr.slots[threads_slot];
    if (tv.tag != KEEL_VAL_INT) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_pool", span_id);
    }
    if (tv.payload <= 0) {
        return keel_raise_panic(rt, frame, "async.pool requires threads >= 1", span_id);
    }
    uint32_t req = (tv.payload > (int64_t)KEEL_ASYNC_MAX_THREADS)
                       ? KEEL_ASYNC_MAX_THREADS
                       : (uint32_t)tv.payload;
    KeelPoolGroup *pool = pool_group_create(rt, req);
    return async_scope_enter_with_pool(rt, frame, dst, cb_slot, span_id, next_pc, pool);
}
