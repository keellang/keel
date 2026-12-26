#include "keel_rt_internal.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(__wasi__)
#include <pthread.h>
#endif

/* ============================================================================
 * Ready Queue & Task Waiter Helpers
 * ============================================================================ */

static void ready_push(KeelRt *rt, KeelReadyAction act) {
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

static KeelReadyAction ready_pop(KeelRt *rt) {
    KeelReadyAction act = rt->ready_buf[rt->ready_head];
    rt->ready_head = (rt->ready_head + 1) % rt->ready_cap;
    rt->ready_len--;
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

void keel_token_unlink_waiter(KeelWaitToken *tok) {
    if (!tok) return;
    if (tok->kind == KEEL_WAIT_NET_READ || tok->kind == KEEL_WAIT_NET_WRITE ||
        tok->kind == KEEL_WAIT_TIMER) {
        keel_reactor_unlink_waiter(tok);
        return;
    }
    if (tok->node) {
        if (tok->kind == KEEL_WAIT_CHANNEL && tok->channel) {
            waiter_list_unlink(&tok->channel->readers_head, &tok->channel->readers_tail, tok->node);
        } else if (tok->kind == KEEL_WAIT_TASK && tok->target_task) {
            waiter_list_unlink(&tok->target_task->waiters_head, &tok->target_task->waiters_tail, tok->node);
        }
        keel_wait_node_free(tok->node);
        tok->node = NULL;
    }
    tok->channel = NULL;
    tok->target_task = NULL;
}

static bool token_wake(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val) {
    if (!tok || !tok->waiting) return false;
    tok->waiting = false;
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
    return token_wake(rt, tok, resume_val);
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
    KeelObjScope *sc = (KeelObjScope *)keel_gc_alloc_young(rt, KEEL_OBJ_SCOPE, sizeof(KeelObjScope));
    sc->len = 0;
    sc->tasks = NULL;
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
    t->task_id = rt->next_task_id++;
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
        tok->waiting = false;
        tok->runnable = false;
        keel_token_unlink_waiter(tok);
        keel_token_release(tok);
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
    keel_sched_task_active_remove(rt, task);

    /* Wake all task waiters in FIFO order */
    while (task->waiters_head) {
        KeelWaitNode *n = task->waiters_head;
        waiter_list_unlink(&task->waiters_head, &task->waiters_tail, n);
        KeelWaitToken *tok = n->token;
        if (tok) {
            tok->node = NULL;
            tok->target_task = NULL;
        }
        keel_wait_node_free(n);
        if (tok) token_wake(rt, tok, keel_val_unit());
    }
}

static void task_interrupt(KeelRt *rt, KeelObjTask *task, KeelObjFailure *reason) {
    if (!task || task->done) return;
    KeelWaitToken *tok = task->active_wait;
    if (!tok) return;
    task->active_wait = NULL;
    if (task == rt->current_task) rt->step_yielded = true;

    if (tok->kind == KEEL_WAIT_LAUNCH) {
        bool was_runnable = tok->runnable;
        tok->waiting = false;
        tok->runnable = false;
        keel_token_release(tok);
        if (was_runnable) {
            task_finish(rt, task, true, keel_val_unit(), reason);
        }
        return;
    }

    tok->waiting = false;
    keel_token_unlink_waiter(tok);
    tok->runnable = false;
    keel_token_release(tok);

    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_INTERRUPT;
    act.task = task;
    act.cancel_err = reason;
    ready_push(rt, act);
}

static void task_cancel(KeelRt *rt, KeelObjTask *task, int32_t span_id) {
    if (!task || task->done) return;
    KeelObjFailure *reason = keel_alloc_failure(rt, "cancelled", 9, keel_get_span(rt, span_id));
    if (task->active_wait) {
        task_interrupt(rt, task, reason);
    } else {
        task->pending_cancel = reason;
        keel_gc_write_barrier_obj(rt, &task->hdr, &reason->hdr);
    }
}

void keel_sched_task_schedule_launch(KeelRt *rt, KeelObjTask *task) {
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) abort();
    tok->kind = KEEL_WAIT_LAUNCH;
    tok->refs = 1;
    tok->waiting = true;
    tok->runnable = true;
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
    tok->refs = 2; /* active_wait and the queued resume, including cancellation */
    tok->waiting = false;
    tok->runnable = true;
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

static void task_park_channel(KeelRt *rt, KeelObjTask *task, KeelObjChannel *ch) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_CHANNEL;
    tok->refs = 1;
    tok->waiting = true;
    tok->runnable = true;
    tok->task = task;
    tok->channel = ch;
    tok->node = node;
    node->token = tok;
    waiter_list_append(&ch->readers_head, &ch->readers_tail, node);
    task->active_wait = tok;

    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

static void task_park_task(KeelRt *rt, KeelObjTask *task, KeelObjTask *target) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_TASK;
    tok->refs = 1;
    tok->waiting = true;
    tok->runnable = true;
    tok->task = task;
    tok->target_task = target;
    tok->node = node;
    node->token = tok;
    waiter_list_append(&target->waiters_head, &target->waiters_tail, node);
    task->active_wait = tok;

    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

/* ============================================================================
 * Cross-Thread Mutex OS Lock & Atomic Helpers
 * ============================================================================ */

static inline uint32_t par_atomic_load_u32(const uint32_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
#elif defined(_WIN32)
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
#else
    return *p;
#endif
}

static inline void par_atomic_store_u32(uint32_t *p, uint32_t v) {
#if defined(__clang__) || defined(__GNUC__)
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
#elif defined(_WIN32)
    InterlockedExchange((volatile LONG *)p, (LONG)v);
#else
    *p = v;
#endif
}

static void mutex_init_os_lock(KeelObjMutex *m) {
#if defined(_WIN32)
    SRWLOCK *lk = (SRWLOCK *)malloc(sizeof(SRWLOCK));
    if (!lk) abort();
    InitializeSRWLock(lk);
    m->os_lock = lk;
#elif !defined(__wasi__)
    pthread_mutex_t *lk = (pthread_mutex_t *)malloc(sizeof(pthread_mutex_t));
    if (!lk) abort();
    if (pthread_mutex_init(lk, NULL) != 0) abort();
    m->os_lock = lk;
#else
    m->os_lock = NULL;
#endif
}

void keel_gc_free_mutex_aux(KeelObjMutex *m) {
    if (!m || !m->os_lock) return;
#if defined(_WIN32)
    free(m->os_lock);
#elif !defined(__wasi__)
    pthread_mutex_destroy((pthread_mutex_t *)m->os_lock);
    free(m->os_lock);
#endif
    m->os_lock = NULL;
}

static void mutex_os_acquire(KeelObjMutex *m) {
    if (!m || !m->os_lock) return;
#if defined(_WIN32)
    AcquireSRWLockExclusive((SRWLOCK *)m->os_lock);
#elif !defined(__wasi__)
    if (pthread_mutex_lock((pthread_mutex_t *)m->os_lock) != 0) abort();
#endif
}

static void mutex_os_release(KeelObjMutex *m) {
    if (!m || !m->os_lock) return;
#if defined(_WIN32)
    ReleaseSRWLockExclusive((SRWLOCK *)m->os_lock);
#elif !defined(__wasi__)
    if (pthread_mutex_unlock((pthread_mutex_t *)m->os_lock) != 0) abort();
#endif
}

static void mutex_unlock_rt(KeelRt *rt, KeelObjMutex *m, bool poison) {
    if (!m) return;
    m->locked = 0;
    if (poison) m->poisoned = 1;
    par_atomic_store_u32(&m->owner_id, 0u);
    mutex_os_release(m);
    if (rt && rt->held_mutex_count > 0) {
        rt->held_mutex_count--;
    }
}

void keel_mutex_unlock_abandoned(KeelObjMutex *m) {
    if (!m || par_atomic_load_u32(&m->owner_id) == 0u) return;
    m->locked = 0;
    par_atomic_store_u32(&m->owner_id, 0u);
    mutex_os_release(m);
}

static int32_t step_cont_mutex_lock(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=mutex, [1]=cb_result */
    KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]);
    if (m) mutex_unlock_rt(rt, m, false);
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

static int32_t step_cont_task_join(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=target_task */
    KeelObjTask *target = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[0]);
    if (!target->done) {
        task_park_task(rt, rt->current_task, target);
        return KEEL_STEP_SUSPENDED;
    }
    target->joined = 1;
    size_t mark = rt->temp_root_count;
    if (target->has_failure) {
        size_t rf = keel_gc_root_push(rt, keel_val_obj(&target->outcome_failure->hdr));
        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Err", rf)->hdr);
    } else {
        size_t rv = keel_gc_root_push(rt, target->outcome_val);
        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", rv)->hdr);
    }
    keel_gc_root_pop(rt, mark);
    return KEEL_STEP_DONE;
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
            /* Drain batch from cur_scope in LIFO order */
            KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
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
                f->hdr.slots[4] = keel_val_obj(&batch->hdr);
                f->cont_aux0 = 0;         /* batch_idx */
                f->cont_aux1 = (int32_t)n; /* batch_len */

                /* Cancel every child in this batch in LIFO order */
                for (size_t i = 0; i < n; i++) {
                    batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
                    KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[i]);
                    task_cancel(rt, child, f->last_span);
                }
                f->cont_state = 2;
                continue;
            }
            /* Scope completely drained: restore previous scope */
            KeelObjScope *prev = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[0]);
            owner->scope = prev;
            if (prev) keel_gc_write_barrier_obj(rt, &owner->hdr, &prev->hdr);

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
            if (!child->done) {
                task_park_task(rt, owner, child);
                return KEEL_STEP_SUSPENDED;
            }
            if (child->has_failure && !child->joined && child->outcome_failure) {
                size_t mark = rt->temp_root_count;
                bool has_base = (keel_val_as_obj(f->hdr.slots[3]) != NULL);
                size_t r_base = keel_gc_root_push(rt, f->hdr.slots[3]);
                size_t r_cf = keel_gc_root_push(rt, keel_val_obj(&child->outcome_failure->hdr));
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
        if (m) mutex_unlock_rt(rt, m, true);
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
    }

    rt->current_task = NULL;
    rt->sync_stack_base = prev_stack_base;
    keel_gc_root_pop(rt, mark);
    keel_stack_arena_release(rt, arena_entry);
    rt->stack_arena_epoch++;
}

void keel_sched_run_until_done(KeelRt *rt) {
    uint32_t sched_ticks = 0;
    while (rt->root_task && !rt->root_task->done && !rt->has_fatal) {
        if (rt->ready_len == 0) {
            if (keel_reactor_has_waiters(rt)) {
                keel_reactor_poll(rt, -1);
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
            } else {
                task_finish(rt, rt->root_task, true, keel_val_unit(), reason);
                break;
            }
        } else if ((++sched_ticks & 63u) == 0u && keel_reactor_has_waiters(rt)) {
            keel_reactor_poll(rt, 0);
        }
        KeelReadyAction act = ready_pop(rt);
        if (act.kind == KEEL_ACT_LAUNCH || act.kind == KEEL_ACT_RESUME) {
            bool run = act.token && act.token->runnable && !act.task->done;
            if (run) {
                act.token->waiting = false;
                act.token->runnable = false;
                if (act.task->active_wait == act.token) {
                    act.task->active_wait = NULL;
                    keel_token_release(act.token);
                }
            }
            if (act.token) keel_token_release(act.token);
            if (run) {
                bool resume = act.kind == KEEL_ACT_RESUME;
                keel_sched_drive_task(rt, act.task, resume, act.resume_val, NULL);
            }
        } else if (act.kind == KEEL_ACT_INTERRUPT) {
            if (!act.task->done) {
                keel_sched_drive_task(rt, act.task, false, keel_val_unit(), act.cancel_err);
            }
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

/* The collector scans only mutex.val. Keep heap guards in that traced
 * slot alongside the protected value. Arena guards must never escape. */
static KeelObjGuard *mutex_guard(KeelRt *rt, KeelObjMutex *m) {
    if (m->has_cached_guard) {
        KeelObjValArray *pair = (KeelObjValArray *)keel_val_as_obj(m->val);
        return (KeelObjGuard *)keel_val_as_obj(pair->items[1]);
    }
    KeelObjGuard *g;
    /* Prefer the scoped bump allocation. A parallel worker must never
     * publish an object from its private nursery into a shared mutex. */
    if (rt->worker_id != 0 || (rt->stack_arena_base &&
        sizeof(*g) <= rt->stack_arena_cap - rt->stack_arena_used)) {
        g = (KeelObjGuard *)keel_gc_alloc_scoped(rt, KEEL_OBJ_GUARD, sizeof(*g));
    } else {
        /* Mutex objects are pinned. Publish the pair before allocating the guard. */
        KeelObjValArray *pair = keel_alloc_val_array(rt, 2);
        pair->items[0] = m->val;
        keel_gc_write_barrier(rt, &pair->hdr, m->val);
        m->val = keel_val_obj(&pair->hdr);
        keel_gc_write_barrier(rt, &m->hdr, m->val);
        g = (KeelObjGuard *)keel_gc_alloc_young(rt, KEEL_OBJ_GUARD, sizeof(*g));
        pair = (KeelObjValArray *)keel_val_as_obj(m->val);
        pair->items[1] = keel_val_obj(&g->hdr);
        keel_gc_write_barrier(rt, &pair->hdr, pair->items[1]);
        m->has_cached_guard = 1;
    }
    g->mutex = m;
    keel_gc_write_barrier_obj(rt, &g->hdr, &m->hdr);
    return g;
}

int32_t keel_rt_mutex_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                         const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 1) {
        KeelObjMutex *m = (KeelObjMutex *)keel_gc_alloc_old(rt, KEEL_OBJ_MUTEX, sizeof(KeelObjMutex));
        KeelVal v = frame->hdr.slots[args[0]];
        m->val = v;
        m->locked = 0;
        m->poisoned = 0;
        m->has_cached_guard = 0;
        m->owner_id = 0;
        mutex_init_os_lock(m);
        keel_gc_write_barrier(rt, &m->hdr, v);
        frame->hdr.slots[dst] = keel_val_obj(&m->hdr);
        return KEEL_OK;
    }
    if (strcmp(op, "get") == 0 && argc == 1) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD) return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.get", span_id);
        KeelVal value = g->mutex->val;
        if (g->mutex->has_cached_guard)
            value = ((KeelObjValArray *)keel_val_as_obj(value))->items[0];
        frame->hdr.slots[dst] = value;
        return KEEL_OK;
    }
    if (strcmp(op, "set") == 0 && argc == 2) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD) return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.set", span_id);
        KeelVal v = frame->hdr.slots[args[1]];
        if (g->mutex->has_cached_guard) {
            KeelObjValArray *pair = (KeelObjValArray *)keel_val_as_obj(g->mutex->val);
            pair->items[0] = v;
            keel_gc_write_barrier(rt, &pair->hdr, v);
        } else {
            g->mutex->val = v;
            keel_gc_write_barrier(rt, &g->mutex->hdr, v);
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "with_lock") == 0 && argc == 2) {
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (!m || m->hdr.kind != KEEL_OBJ_MUTEX || !cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.with_lock", span_id);
        }
        uint32_t self_id = (uint32_t)rt->worker_id + 1u;
        if (par_atomic_load_u32(&m->owner_id) == self_id) {
            return keel_raise_panic(rt, frame, "mutex already locked", span_id);
        }
        mutex_os_acquire(m);
        if (m->poisoned) {
            mutex_os_release(m);
            return keel_raise_panic(rt, frame, "mutex poisoned", span_id);
        }
        m->locked = 1;
        par_atomic_store_u32(&m->owner_id, self_id);
        rt->held_mutex_count++;

        size_t guard_mark = rt->stack_arena_used;
        uint64_t guard_epoch = rt->stack_arena_epoch;
        KeelObjGuard *guard = mutex_guard(rt, m);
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
                size_t root_mark = rt->temp_root_count;
                size_t rg = keel_gc_root_push(rt, keel_val_obj(&guard->hdr));
                KeelFrame *callee = keel_fast_enter_sync(rt, frame, cl->fn_id, desc->slot_count,
                                                         desc->entry_pc, desc->step, span_id, 0);
                KeelObjGuard *g_cur = (KeelObjGuard *)keel_val_as_obj(rt->temp_roots[rg]);
                keel_gc_root_pop(rt, root_mark);
                if (callee) {
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
                    for (int32_t i = 0; i < cap_n; i++) {
                        callee->hdr.slots[desc->param_slots[i]] = cl->captures[i];
                    }
                    callee->hdr.slots[desc->param_slots[cap_n]] = keel_val_obj(&g_cur->hdr);
                    int32_t st = callee->step_fn(rt, callee);
                    rt->sync_call_depth--;
                    KeelObjTask *task = rt->current_task;
                    if (!rt->has_fatal && st == KEEL_STEP_DONE && task && task->top_frame == callee &&
                        !task->pending_panic && !task->pending_cancel) {
                        mutex_unlock_rt(rt, m, false);
                        KeelVal res = callee->hdr.result;
                        task->top_frame = callee->parent;
                        if (guard_mark < rt->stack_arena_used) {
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
                        mutex_unlock_rt(rt, m, false);
                        return KEEL_STEP_PANICKED;
                    }
                    /* Slow path (suspend, panic, cancel, or deferred unwind):
                     * splice KEEL_FRAME_CONT_MUTEX_LOCK right above `frame` so
                     * normal completion/unwinding owns unlock & poisoning. */
                    frame->hdr.pc = next_pc;
                    frame->resume_dst = dst;
                    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 2, frame->depth, span_id);
                    cf->arena_mark = guard_mark;
                    cf->arena_epoch = guard_epoch;
                    cf->resume_dst = 1;
                    cf->hdr.slots[0] = keel_val_obj(&m->hdr);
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
                        mutex_unlock_rt(rt, m, st == KEEL_STEP_PANICKED);
                        keel_frame_free_rt(rt, cf);
                        return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                    }
                    if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
                        return KEEL_STEP_SUSPENDED;
                    }
                    return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                }
                guard = g_cur;
                cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            }
        }

        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;

        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 2, frame->depth, span_id);
        keel_stack_arena_mark_frame(rt, cf, guard_mark);
        cf->hdr.slots[0] = keel_val_obj(&m->hdr);
        keel_task_push_frame(rt->current_task, cf);

        KeelVal gv = keel_val_obj(&guard->hdr);
        int32_t st = cl->len == 0
            ? keel_push_llvm_call(rt, cf, cl->fn_id, &gv, 1, frame->depth + 1, span_id, 1, -1)
            : keel_push_closure_call(rt, cf, cl, &gv, 1, frame->depth + 1, span_id, 1, -1);
        if (st == KEEL_STEP_PANICKED) {
            m = (KeelObjMutex *)keel_val_as_obj(cf->hdr.slots[0]);
            mutex_unlock_rt(rt, m, !rt->has_fatal);
            keel_prof_detach_frame(rt, cf);
            rt->current_task->top_frame = cf->parent;
            keel_frame_free_rt(rt, cf);
        }
        return st;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex_op", span_id);
}

static void channel_push_msg(KeelRt *rt, KeelObjChannel *ch, size_t val_root) {
    size_t cap = ch->msg_buf ? ch->msg_buf->cap : 0;
    if (ch->msg_len == cap) {
        size_t new_cap = cap ? cap * 2 : 8;
        KeelObjValArray *nb = keel_alloc_val_array(rt, new_cap);
        /* ch is old-gen so ch pointer does not move */
        if (ch->msg_buf && ch->msg_len > 0) {
            for (size_t i = 0; i < ch->msg_len; i++) {
                KeelVal item = ch->msg_buf->items[(ch->msg_head + i) % cap];
                nb->items[i] = item;
                keel_gc_write_barrier(rt, &nb->hdr, item);
            }
        }
        ch->msg_buf = nb;
        ch->msg_head = 0;
        keel_gc_write_barrier_obj(rt, &ch->hdr, &nb->hdr);
        cap = new_cap;
    }
    size_t tail = (ch->msg_head + ch->msg_len) & (cap - 1);
    KeelVal val = rt->temp_roots[val_root];
    ch->msg_buf->items[tail] = val;
    keel_gc_write_barrier(rt, &ch->msg_buf->hdr, val);
    ch->msg_len++;
}

int32_t keel_rt_channel_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                           const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 0) {
        KeelObjChannel *ch = (KeelObjChannel *)keel_gc_alloc_old(
            rt, KEEL_OBJ_CHANNEL, sizeof(KeelObjChannel));
        frame->hdr.slots[dst] = keel_val_obj(&ch->hdr);
        return KEEL_OK;
    }
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    KeelObjChannel *ch = (KeelObjChannel *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ch || ch->hdr.kind != KEEL_OBJ_CHANNEL) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    }

    if (strcmp(op, "send") == 0 && argc == 2) {
        if (ch->closed) return keel_raise_panic(rt, frame, "send on closed channel", span_id);
        while (ch->readers_head) {
            KeelWaitNode *n = ch->readers_head;
            waiter_list_unlink(&ch->readers_head, &ch->readers_tail, n);
            KeelWaitToken *tok = n->token;
            if (tok) {
                tok->node = NULL;
                tok->channel = NULL;
            }
            keel_wait_node_free(n);
            if (tok && tok->waiting) {
                KeelVal msg = frame->hdr.slots[args[1]];
                KeelVal wrapped;
                const size_t tsz = (keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                                         1, sizeof(KeelVal), 0) + 7u) & ~(size_t)7u;
                uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
                uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
                if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= tsz) {
                    KeelObjVariant *sv = (KeelObjVariant *)rt->hdr.nursery_cur;
                    rt->hdr.nursery_cur += tsz;
                    sv->hdr.kind = KEEL_OBJ_VARIANT;
                    sv->hdr.flags = 0;
                    sv->hdr.reserved = 0;
                    sv->hdr.reserved2 = 0;
                    sv->hdr.obj_size = tsz;
                    sv->hdr.gc_next = NULL;
                    sv->owner = "Option";
                    sv->tag = "Some";
                    sv->len = 1;
                    sv->items[0] = msg;
                    wrapped = keel_val_obj(&sv->hdr);
                } else {
                    size_t mark = rt->temp_root_count;
                    size_t r_v = keel_gc_root_push(rt, msg);
                    wrapped = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_v)->hdr);
                    keel_gc_root_pop(rt, mark);
                }
                if (token_wake(rt, tok, wrapped)) {
                    frame->hdr.slots[dst] = keel_val_unit();
                    return KEEL_OK;
                }
            }
        }
        size_t mark = rt->temp_root_count;
        size_t r_v = keel_gc_root_push(rt, frame->hdr.slots[args[1]]);
        channel_push_msg(rt, ch, r_v);
        keel_gc_root_pop(rt, mark);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }

    if (strcmp(op, "recv") == 0 && argc == 1) {
        if (ch->msg_len > 0) {
            /* The pinned channel roots the message across allocation. */
            KeelObjValArray *buf = ch->msg_buf;
            KeelVal msg = buf->items[ch->msg_head];
            KeelObjVariant *sv;
            const size_t tsz = (keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                                     1, sizeof(KeelVal), 0) + 7u) & ~(size_t)7u;
            uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
            uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
            if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= tsz) {
                sv = (KeelObjVariant *)rt->hdr.nursery_cur;
                rt->hdr.nursery_cur += tsz;
                sv->hdr.kind = KEEL_OBJ_VARIANT;
                sv->hdr.flags = 0;
                sv->hdr.reserved = 0;
                sv->hdr.reserved2 = 0;
                sv->hdr.obj_size = tsz;
                sv->hdr.gc_next = NULL;
                sv->owner = "Option";
                sv->tag = "Some";
                sv->len = 1;
                sv->items[0] = msg;
            } else {
                sv = keel_ops_alloc_unary(rt, "Option", "Some");
                buf = ch->msg_buf;
                sv->items[0] = buf->items[ch->msg_head];
                keel_gc_write_barrier(rt, &sv->hdr, sv->items[0]);
            }
            buf->items[ch->msg_head] = keel_val_unit();
            ch->msg_head = (ch->msg_head + 1) & (buf->cap - 1);
            ch->msg_len--;
            frame->hdr.slots[dst] = keel_val_obj(&sv->hdr);
            return KEEL_OK;
        }
        if (ch->closed) {
            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        task_park_channel(rt, rt->current_task, ch);
        return KEEL_STEP_SUSPENDED;
    }

    if (strcmp(op, "close") == 0 && argc == 1) {
        ch->closed = 1;
        if (ch->readers_head) {
            size_t mark = rt->temp_root_count;
            KeelVal none_v = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
            size_t r_none = keel_gc_root_push(rt, none_v);
            while (ch->readers_head) {
                KeelWaitNode *n = ch->readers_head;
                waiter_list_unlink(&ch->readers_head, &ch->readers_tail, n);
                KeelWaitToken *tok = n->token;
                if (tok) {
                    tok->node = NULL;
                    tok->channel = NULL;
                }
                keel_wait_node_free(n);
                if (tok) token_wake(rt, tok, rt->temp_roots[r_none]);
            }
            keel_gc_root_pop(rt, mark);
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
    if (!target || target->hdr.kind != KEEL_OBJ_TASK) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
    }
    if (strcmp(op, "cancel") == 0) {
        task_cancel(rt, target, span_id);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "join") == 0) {
        if (target->done) {
            target->joined = 1;
            size_t mark = rt->temp_root_count;
            if (target->has_failure) {
                size_t rf = keel_gc_root_push(rt, keel_val_obj(&target->outcome_failure->hdr));
                frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Err", rf)->hdr);
            } else {
                size_t rv = keel_gc_root_push(rt, target->outcome_val);
                frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", rv)->hdr);
            }
            keel_gc_root_pop(rt, mark);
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

int32_t keel_rt_async_spawn(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot, int32_t span_id) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_spawn", span_id);
    }
    size_t mark = rt->temp_root_count;
    KeelObjTask *owner = rt->current_task;
    size_t r_sc = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
    KeelObjTask *child = keel_sched_task_create_rooted(rt, r_sc);
    /* Reload closure after potential GC */
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    if ((int32_t)cl->len != desc->param_count) {
        keel_gc_root_pop(rt, mark);
        return keel_raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
    }
    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, span_id);
    entry_f->fn_id = cl->fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    for (size_t i = 0; i < cl->len; i++) {
        entry_f->hdr.slots[desc->param_slots[i]] = cl->captures[i];
    }
    keel_task_push_frame(child, entry_f);
    if (keel_val_as_obj(rt->temp_roots[r_sc]) != NULL) {
        scope_add_task_rooted(rt, r_sc, child);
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

int32_t keel_rt_async_scope(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot,
                            int32_t span_id, int32_t next_pc) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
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
    keel_task_push_frame(owner, sf);

    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    int32_t extra_n = ((int32_t)cl->len < desc->param_count) ? 1 : 0;
    KeelVal sc_arg = rt->temp_roots[r_cur];
    int32_t st = keel_push_closure_call(rt, sf, cl, extra_n ? &sc_arg : NULL, extra_n,
                                   frame->depth + 1, span_id, 2, -1);
    keel_gc_root_pop(rt, mark);
    if (st == KEEL_STEP_PANICKED) {
        /* If pushing the body call itself failed (e.g. stack overflow), let drive_task deliver panic to sf */
        return KEEL_STEP_PANICKED;
    }
    return st;
}
