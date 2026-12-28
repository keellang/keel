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

#include "keel_sched_internal.h"

/* ============================================================================
 * Portable OS Lock / Condvar Wrappers (Zero Windows/POSIX headers in internal.h)
 * ============================================================================ */

void *keel_os_lock_alloc(void) {
#if defined(_WIN32)
    SRWLOCK *lk = (SRWLOCK *)malloc(sizeof(SRWLOCK));
    if (!lk) abort();
    InitializeSRWLock(lk);
    return lk;
#elif !defined(__wasi__)
    pthread_mutex_t *lk = (pthread_mutex_t *)malloc(sizeof(pthread_mutex_t));
    if (!lk) abort();
    if (pthread_mutex_init(lk, NULL) != 0) abort();
    return lk;
#else
    return NULL;
#endif
}

void keel_os_lock_free(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    free(ptr);
#elif !defined(__wasi__)
    pthread_mutex_destroy((pthread_mutex_t *)ptr);
    free(ptr);
#endif
}

void keel_os_lock_acquire(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    AcquireSRWLockExclusive((SRWLOCK *)ptr);
#elif !defined(__wasi__)
    if (pthread_mutex_lock((pthread_mutex_t *)ptr) != 0) abort();
#endif
}

void keel_os_lock_release(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    ReleaseSRWLockExclusive((SRWLOCK *)ptr);
#elif !defined(__wasi__)
    if (pthread_mutex_unlock((pthread_mutex_t *)ptr) != 0) abort();
#endif
}

void *keel_os_cv_alloc(void) {
#if defined(_WIN32)
    CONDITION_VARIABLE *cv = (CONDITION_VARIABLE *)malloc(sizeof(CONDITION_VARIABLE));
    if (!cv) abort();
    InitializeConditionVariable(cv);
    return cv;
#elif !defined(__wasi__)
    pthread_cond_t *cv = (pthread_cond_t *)malloc(sizeof(pthread_cond_t));
    if (!cv) abort();
    if (pthread_cond_init(cv, NULL) != 0) abort();
    return cv;
#else
    return NULL;
#endif
}

void keel_os_cv_free(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    free(ptr);
#elif !defined(__wasi__)
    pthread_cond_destroy((pthread_cond_t *)ptr);
    free(ptr);
#endif
}

void keel_os_cv_wait(void *cv, void *lock) {
    if (!cv || !lock) return;
#if defined(_WIN32)
    SleepConditionVariableSRW((CONDITION_VARIABLE *)cv, (SRWLOCK *)lock, INFINITE, 0);
#elif !defined(__wasi__)
    if (pthread_cond_wait((pthread_cond_t *)cv, (pthread_mutex_t *)lock) != 0) abort();
#endif
}

void keel_os_cv_signal(void *cv) {
    if (!cv) return;
#if defined(_WIN32)
    WakeConditionVariable((CONDITION_VARIABLE *)cv);
#elif !defined(__wasi__)
    if (pthread_cond_signal((pthread_cond_t *)cv) != 0) abort();
#endif
}

void keel_os_cv_broadcast(void *cv) {
    if (!cv) return;
#if defined(_WIN32)
    WakeAllConditionVariable((CONDITION_VARIABLE *)cv);
#elif !defined(__wasi__)
    if (pthread_cond_broadcast((pthread_cond_t *)cv) != 0) abort();
#endif
}

/* ============================================================================
 * Shared Scope Helpers (Cross-Shard Child Task Registration)
 * ============================================================================ */

KeelSharedScope *keel_shared_scope_new(void) {
    KeelSharedScope *ss = (KeelSharedScope *)calloc(1, sizeof(KeelSharedScope));
    if (!ss) abort();
    keel_atomic_store_u32(&ss->refs, 1u);
    ss->os_lock = keel_os_lock_alloc();
    return ss;
}

KeelSharedScope *keel_shared_scope_retain(KeelSharedScope *ss) {
    if (ss) (void)keel_atomic_fetch_add_u32(&ss->refs, 1u);
    return ss;
}

void keel_shared_scope_release(KeelSharedScope *ss) {
    if (!ss) return;
    if (keel_atomic_fetch_sub_u32(&ss->refs, 1u) != 1u) return;
    keel_os_lock_acquire(ss->os_lock);
    KeelSharedTask **tasks = ss->tasks;
    size_t len = ss->len;
    ss->tasks = NULL;
    ss->len = 0u;
    ss->cap = 0u;
    keel_os_lock_release(ss->os_lock);
    for (size_t i = 0; i < len; i++) {
        if (tasks[i]) keel_shared_release(&tasks[i]->hdr);
    }
    free(tasks);
    keel_os_lock_free(ss->os_lock);
    ss->os_lock = NULL;
    free(ss);
}

void keel_shared_scope_add_task(KeelSharedScope *ss, KeelSharedTask *st) {
    if (!ss || !st) return;
    keel_os_lock_acquire(ss->os_lock);
    if (ss->len == ss->cap) {
        size_t nc = ss->cap ? ss->cap * 2u : 8u;
        KeelSharedTask **nt = (KeelSharedTask **)realloc(ss->tasks, nc * sizeof(KeelSharedTask *));
        if (!nt) abort();
        ss->tasks = nt;
        ss->cap = nc;
    }
    ss->tasks[ss->len++] = (KeelSharedTask *)keel_shared_retain(&st->hdr);
    keel_os_lock_release(ss->os_lock);
}

KeelSharedTask **keel_shared_scope_take_all(KeelSharedScope *ss, size_t *out_len) {
    *out_len = 0u;
    if (!ss) return NULL;
    keel_os_lock_acquire(ss->os_lock);
    KeelSharedTask **tasks = ss->tasks;
    *out_len = ss->len;
    ss->tasks = NULL;
    ss->len = 0u;
    ss->cap = 0u;
    keel_os_lock_release(ss->os_lock);
    return tasks;
}

void keel_gc_free_scope_aux(KeelObjScope *sc) {
    if (!sc) return;
    if (sc->shared) {
        KeelSharedScope *ss = sc->shared;
        sc->shared = NULL;
        keel_shared_scope_release(ss);
    }
}

/* ============================================================================
 * Astra #11 Shared-Handle Memory Accounting & Env Helpers
 * ============================================================================ */

uint64_t keel_parse_async_env_u64(const char *name) {
    const char *env = getenv(name);
    if (!env || env[0] < '0' || env[0] > '9') return 0u;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(env, &end, 10);
    if (errno != 0 || !end || *end != '\0') return 0u;
    return (uint64_t)v;
}

static uint32_t async_detect_hw_threads(void) {
#if defined(__wasi__)
    return 1u;
#elif defined(_WIN32)
    DWORD active = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    uint32_t n = (active > 0) ? (uint32_t)active : 0u;
    if (n == 0u) {
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        n = (si.dwNumberOfProcessors > 0) ? (uint32_t)si.dwNumberOfProcessors : 1u;
    }
    if (n > KEEL_ASYNC_MAX_THREADS) n = KEEL_ASYNC_MAX_THREADS;
    return (n < 1u) ? 1u : n;
#else
    long sc = sysconf(_SC_NPROCESSORS_ONLN);
    uint32_t n = (sc > 0) ? (uint32_t)sc : 1u;
    if (n > KEEL_ASYNC_MAX_THREADS) n = KEEL_ASYNC_MAX_THREADS;
    return (n < 1u) ? 1u : n;
#endif
}

uint32_t keel_async_configured_threads(void) {
#if defined(__wasi__)
    return 1u;
#else
    uint64_t ov = keel_parse_async_env_u64("KEEL_ASYNC_THREADS");
    if (ov >= 1u) {
        if (ov > KEEL_ASYNC_MAX_THREADS) return KEEL_ASYNC_MAX_THREADS;
        return (uint32_t)ov;
    }
    return async_detect_hw_threads();
#endif
}

uint64_t keel_shared_hdr_est_bytes(KeelSharedKind kind) {
    switch (kind) {
    case KEEL_SHARED_ATOMIC:  return (uint64_t)sizeof(KeelSharedAtomic);
    case KEEL_SHARED_MUTEX:   return (uint64_t)sizeof(KeelSharedMutex);
    case KEEL_SHARED_CHANNEL: return (uint64_t)sizeof(KeelSharedChannel);
    case KEEL_SHARED_TASK:    return (uint64_t)sizeof(KeelSharedTask);
    }
    return (uint64_t)sizeof(KeelSharedHdr);
}

bool keel_exec_shared_budget_reserve(KeelExecState *exec, uint64_t add_bytes) {
    if (!exec || add_bytes == 0u) return true;
    uint64_t max_b = exec->shared_max_bytes;
    if (max_b == 0u) {
        (void)keel_atomic_fetch_add_u64(&exec->shared_est_bytes, add_bytes);
        return true;
    }
    if (add_bytes > max_b) return false;
    uint64_t cur = keel_atomic_load_u64(&exec->shared_est_bytes);
    for (;;) {
        if (cur > max_b - add_bytes) return false;
        if (keel_atomic_cas_u64(&exec->shared_est_bytes, &cur, cur + add_bytes)) {
            return true;
        }
    }
}

void keel_exec_shared_account_add(KeelExecState *exec, uint64_t bytes) {
    if (exec && bytes > 0u) (void)keel_atomic_fetch_add_u64(&exec->shared_est_bytes, bytes);
}

void keel_exec_shared_account_sub(KeelExecState *exec, uint64_t bytes) {
    if (!exec || bytes == 0u) return;
    uint64_t prev = keel_atomic_fetch_sub_u64(&exec->shared_est_bytes, bytes);
    if (prev < bytes) keel_atomic_store_u64(&exec->shared_est_bytes, 0u);
}

/* ============================================================================
 * Gamma Phase 2: Executor Shared-Handle Registry & Intrusive Teardown List
 * ============================================================================ */

static void shared_list_append_locked(KeelExecState *exec, KeelSharedHdr *sh) {
    sh->all_prev = exec->shared_tail;
    sh->all_next = NULL;
    if (exec->shared_tail) exec->shared_tail->all_next = sh;
    else exec->shared_head = sh;
    exec->shared_tail = sh;
    sh->detached = 0u;
}

void keel_shared_list_unlink_locked(KeelExecState *exec, KeelSharedHdr *sh) {
    if (sh->detached) return;
    if (sh->all_prev) sh->all_prev->all_next = sh->all_next;
    else exec->shared_head = sh->all_next;
    if (sh->all_next) sh->all_next->all_prev = sh->all_prev;
    else exec->shared_tail = sh->all_prev;
    sh->all_prev = NULL;
    sh->all_next = NULL;
    sh->detached = 1u;
}

static void shared_hdr_init(KeelExecState *exec, KeelSharedHdr *sh, KeelSharedKind kind) {
    sh->kind = (uint32_t)kind;
    keel_atomic_store_u32(&sh->refs, 1u);
    sh->exec = exec;
    sh->all_prev = NULL;
    sh->all_next = NULL;
    sh->torn_down = 0u;
    sh->detached = 1u;
    if (exec) {
        (void)keel_atomic_fetch_add_u64(&exec->shared_live_count, 1u);
        keel_exec_shared_account_add(exec, keel_shared_hdr_est_bytes(kind));
        keel_os_lock_acquire(exec->shared_lock);
        shared_list_append_locked(exec, sh);
        keel_os_lock_release(exec->shared_lock);
    }
}

void keel_release_wl_init(KeelSharedReleaseWl *wl) {
    wl->items = wl->inline_buf;
    wl->len = 0u;
    wl->cap = 16u;
}

void keel_release_wl_fini(KeelSharedReleaseWl *wl) {
    if (wl->items && wl->items != wl->inline_buf) {
        free(wl->items);
    }
    wl->items = NULL;
    wl->len = 0u;
    wl->cap = 0u;
}

void keel_release_wl_push(KeelSharedReleaseWl *wl, KeelSharedHdr *sh) {
    if (!sh) return;
    if (wl->len == wl->cap) {
        size_t nc = wl->cap * 2u;
        if (nc <= wl->cap || nc > SIZE_MAX / sizeof(KeelSharedHdr *)) abort();
        KeelSharedHdr **nb;
        if (wl->items == wl->inline_buf) {
            nb = (KeelSharedHdr **)malloc(nc * sizeof(KeelSharedHdr *));
            if (!nb) abort();
            memcpy(nb, wl->inline_buf, wl->len * sizeof(KeelSharedHdr *));
        } else {
            nb = (KeelSharedHdr **)realloc(wl->items, nc * sizeof(KeelSharedHdr *));
            if (!nb) abort();
        }
        wl->items = nb;
        wl->cap = nc;
    }
    wl->items[wl->len++] = sh;
}


void keel_shared_release_into_wl(KeelSharedHdr *sh, KeelSharedReleaseWl *wl) {
    if (!sh) return;
    if (!wl) {
        keel_shared_release(sh);
        return;
    }
    if (keel_atomic_fetch_sub_u32(&sh->refs, 1u) != 1u) return;
    keel_release_wl_push(wl, sh);
}

void keel_shared_destroy_payloads_wl(KeelSharedHdr *sh, KeelSharedReleaseWl *wl) {
    switch ((KeelSharedKind)sh->kind) {
    case KEEL_SHARED_ATOMIC:
        break;
    case KEEL_SHARED_MUTEX: {
        KeelSharedMutex *sm = (KeelSharedMutex *)sh;
        KeelSendBlob *blob = NULL;
        keel_os_lock_acquire(sm->os_lock);
        blob = sm->blob;
        sm->blob = NULL;
        sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
        sm->scalar_val = keel_val_unit();
        keel_os_lock_release(sm->os_lock);
        if (blob) {
            keel_exec_shared_account_sub(sh->exec, (uint64_t)keel_send_blob_est_bytes(blob));
            keel_send_blob_free_wl(blob, wl);
        }
        break;
    }
    case KEEL_SHARED_CHANNEL: {
        KeelSharedChannel *sc = (KeelSharedChannel *)sh;
        KeelChanMsg *msgs = NULL;
        size_t head = 0, len = 0, cap = 0;
        KeelWaitNode *readers = NULL;
        keel_os_lock_acquire(sc->os_lock);
        msgs = sc->msgs;
        head = sc->msg_head;
        len = sc->msg_len;
        cap = sc->msg_cap;
        sc->msgs = NULL;
        sc->msg_head = 0;
        sc->msg_len = 0;
        sc->msg_cap = 0;
        sc->closed = 1u;
        readers = keel_waiter_list_detach_all_locked(&sc->readers_head, &sc->readers_tail);
        keel_os_lock_release(sc->os_lock);
        if (msgs && cap > 0) {
            for (size_t i = 0; i < len; i++) {
                KeelChanMsg *cm = &msgs[(head + i) % cap];
                if (cm->is_blob && cm->u.blob) {
                    keel_exec_shared_account_sub(sh->exec, (uint64_t)keel_send_blob_est_bytes(cm->u.blob));
                    keel_send_blob_free_wl(cm->u.blob, wl);
                    cm->u.blob = NULL;
                }
            }
        }
        free(msgs);
        while (readers) {
            KeelWaitNode *n = readers;
            readers = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (tok) {
                (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
                keel_token_release(tok);
            }
        }
        break;
    }
    case KEEL_SHARED_TASK: {
        KeelSharedTask *st = (KeelSharedTask *)sh;
        KeelSendBlob *ob = NULL, *fb = NULL;
        KeelWaitNode *waiters = NULL;
        keel_os_lock_acquire(st->os_lock);
        ob = st->outcome_blob;
        fb = st->failure_blob;
        st->outcome_blob = NULL;
        st->failure_blob = NULL;
        st->outcome_is_blob = 0u;
        st->outcome_scalar = keel_val_unit();
        st->owner_local_task = NULL;
        waiters = keel_waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
        keel_os_lock_release(st->os_lock);
        if (ob) {
            keel_exec_shared_account_sub(sh->exec, (uint64_t)keel_send_blob_est_bytes(ob));
            keel_send_blob_free_wl(ob, wl);
        }
        if (fb) {
            keel_exec_shared_account_sub(sh->exec, (uint64_t)keel_send_blob_est_bytes(fb));
            keel_send_blob_free_wl(fb, wl);
        }
        while (waiters) {
            KeelWaitNode *n = waiters;
            waiters = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (tok) {
                (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
                keel_token_release(tok);
            }
        }
        break;
    }
    }
}

void keel_shared_free_mem(KeelSharedHdr *sh) {
    KeelExecState *exec = sh->exec;
    KeelSharedKind kind = (KeelSharedKind)sh->kind;
    switch (kind) {
    case KEEL_SHARED_ATOMIC:
        break;
    case KEEL_SHARED_MUTEX:
        keel_os_lock_free(((KeelSharedMutex *)sh)->os_lock);
        ((KeelSharedMutex *)sh)->os_lock = NULL;
        break;
    case KEEL_SHARED_CHANNEL:
        keel_os_lock_free(((KeelSharedChannel *)sh)->os_lock);
        ((KeelSharedChannel *)sh)->os_lock = NULL;
        break;
    case KEEL_SHARED_TASK: {
        KeelSharedTask *st = (KeelSharedTask *)sh;
        if (st->owner_inbox) {
            keel_mpsc_release(st->owner_inbox);
            st->owner_inbox = NULL;
        }
        keel_os_lock_free(st->os_lock);
        st->os_lock = NULL;
        break;
    }
    }
    if (exec) {
        uint64_t prev_cnt = keel_atomic_fetch_sub_u64(&exec->shared_live_count, 1u);
        if (prev_cnt == 0u) keel_atomic_store_u64(&exec->shared_live_count, 0u);
        keel_exec_shared_account_sub(exec, keel_shared_hdr_est_bytes(kind));
    }
    free(sh);
}

KeelExecState *keel_exec_create(void) {
    KeelExecState *exec = (KeelExecState *)calloc(1, sizeof(KeelExecState));
    if (!exec) abort();
    exec->shared_lock = keel_os_lock_alloc();
    exec->sched_lock = keel_os_lock_alloc();
    exec->log_lock = keel_os_lock_alloc();
    exec->configured_threads = keel_async_configured_threads();
    exec->shared_max_bytes = keel_parse_async_env_u64("KEEL_ASYNC_SHARED_MAX_BYTES");
    exec->shard_count = 1u;
    exec->total_live_shards = 1u;
    keel_atomic_store_u32(&exec->next_shard_id, 1u);
    keel_atomic_store_u32(&exec->next_task_id, 1u);
    keel_atomic_store_u32(&exec->rt_refs, 1u);
    keel_atomic_store_u32(&exec->tearing_down, 0u);
    return exec;
}

void keel_exec_attach_rt(KeelExecState *exec, KeelRt *rt) {
    if (!exec || !rt) return;
    (void)keel_atomic_fetch_add_u32(&exec->rt_refs, 1u);
    rt->exec = exec;
}

void keel_exec_reset_logs(KeelExecState *exec) {
    if (!exec || !exec->log_lock) return;
    keel_os_lock_acquire(exec->log_lock);
    for (size_t i = 0; i < exec->trace_log_count; i++) free(exec->trace_logs[i].data);
    exec->trace_log_count = 0u;
    for (size_t i = 0; i < exec->output_log_count; i++) free(exec->output_logs[i].data);
    exec->output_log_count = 0u;
    exec->output_log_bytes = 0u;
    keel_os_lock_release(exec->log_lock);
}

void keel_exec_record_trace(KeelExecState *exec, const char *data, size_t len) {
    if (!exec || !exec->log_lock) return;
    char *copy = (char *)malloc(len + 1u);
    if (!copy) abort();
    if (len > 0u) memcpy(copy, data, len);
    copy[len] = '\0';
    keel_os_lock_acquire(exec->log_lock);
    if (exec->trace_log_count == exec->trace_log_cap) {
        size_t nc = exec->trace_log_cap ? exec->trace_log_cap * 2u : 32u;
        KeelExecTraceEntry *nt = (KeelExecTraceEntry *)realloc(
            exec->trace_logs, nc * sizeof(KeelExecTraceEntry));
        if (!nt) abort();
        exec->trace_logs = nt;
        exec->trace_log_cap = nc;
    }
    exec->trace_logs[exec->trace_log_count].data = copy;
    exec->trace_logs[exec->trace_log_count].len = len;
    exec->trace_log_count++;
    keel_os_lock_release(exec->log_lock);
}

bool keel_exec_record_output(KeelExecState *exec, bool is_stderr, bool is_binary,
                             const char *data, size_t len, bool newline) {
    if (!exec || !exec->log_lock || len >= SIZE_MAX - 2u) return false;
    char *copy = (char *)malloc(len + (newline ? 2u : 1u));
    if (!copy) return false;
    if (len > 0u) memcpy(copy, data, len);
    if (newline) copy[len++] = '\n';
    copy[len] = '\0';
    keel_os_lock_acquire(exec->log_lock);
    if (exec->output_log_count == exec->output_log_cap) {
        size_t nc = exec->output_log_cap ? exec->output_log_cap * 2u : 16u;
        KeelOutputEvent *no = (KeelOutputEvent *)realloc(
            exec->output_logs, nc * sizeof(KeelOutputEvent));
        if (!no) {
            keel_os_lock_release(exec->log_lock);
            free(copy);
            return false;
        }
        exec->output_logs = no;
        exec->output_log_cap = nc;
    }
    exec->output_logs[exec->output_log_count++] = (KeelOutputEvent){is_stderr, is_binary, copy, len};
    exec->output_log_bytes += len;
    keel_os_lock_release(exec->log_lock);
    return true;
}

void keel_exec_flush_logs_to_root(KeelRt *root_rt) {
    if (!root_rt || !root_rt->exec || !root_rt->exec->log_lock) return;
    KeelExecState *exec = root_rt->exec;
    KeelExecTraceEntry *traces = NULL;
    size_t tcount = 0u;
    KeelOutputEvent *outs = NULL;
    size_t ocount = 0u;

    keel_os_lock_acquire(exec->log_lock);
    if (exec->trace_log_count > 0u) {
        traces = exec->trace_logs;
        tcount = exec->trace_log_count;
        exec->trace_logs = NULL;
        exec->trace_log_count = 0u;
        exec->trace_log_cap = 0u;
    }
    if (exec->output_log_count > 0u) {
        outs = exec->output_logs;
        ocount = exec->output_log_count;
        exec->output_logs = NULL;
        exec->output_log_count = 0u;
        exec->output_log_cap = 0u;
        exec->output_log_bytes = 0u;
    }
    keel_os_lock_release(exec->log_lock);

    for (size_t i = 0; i < tcount; i++) {
        KeelObjString *s = keel_alloc_string(root_rt, traces[i].data, traces[i].len);
        free(traces[i].data);
        if (root_rt->trace_count == root_rt->trace_cap) {
            size_t nc = root_rt->trace_cap ? root_rt->trace_cap * 2u : 32u;
            KeelVal *nb = (KeelVal *)realloc(root_rt->traces, nc * sizeof(KeelVal));
            if (!nb) abort();
            root_rt->traces = nb;
            root_rt->trace_cap = nc;
        }
        root_rt->traces[root_rt->trace_count++] = keel_val_obj(&s->hdr);
    }
    free(traces);

    if (ocount > 0u) {
        if (!root_rt->output_count) root_rt->output_bytes = 0u;
        size_t need = root_rt->output_count + ocount;
        if (need > root_rt->output_cap) {
            size_t nc = root_rt->output_cap ? root_rt->output_cap : 16u;
            while (nc < need) nc *= 2u;
            KeelOutputEvent *no = (KeelOutputEvent *)realloc(
                root_rt->outputs, nc * sizeof(KeelOutputEvent));
            if (!no) abort();
            root_rt->outputs = no;
            root_rt->output_cap = nc;
        }
        for (size_t i = 0; i < ocount; i++) {
            root_rt->outputs[root_rt->output_count++] = outs[i];
            root_rt->output_bytes += outs[i].len;
        }
    }
    free(outs);
}

void keel_exec_detach_rt(KeelExecState *exec) {
    if (!exec) return;
    uint32_t prev_refs = keel_atomic_fetch_sub_u32(&exec->rt_refs, 1u);
    if (prev_refs != 1u) {
        /* Astra #6: if the last unmanaged external producer just detached, wake root
         * so single-thread deadlock detection re-evaluates quiescence immediately. */
        if (prev_refs == 2u && exec->sched_lock) {
            KeelShardWake *rw = NULL;
            keel_os_lock_acquire(exec->sched_lock);
            if (exec->root_rt && exec->root_rt->wake) {
                rw = keel_shard_wake_retain(exec->root_rt->wake);
            }
            keel_os_lock_release(exec->sched_lock);
            if (rw) {
                keel_shard_wake_signal(rw);
                keel_shard_wake_release(rw);
            }
        }
        return;
    }

    keel_atomic_store_u32(&exec->tearing_down, 1u);
    keel_exec_shutdown_workers(exec);
    keel_reactor_destroy_exec(exec);

    /* Step 1: Detach every remaining KeelShared* from the intrusive list under lock. */
    keel_os_lock_acquire(exec->shared_lock);
    KeelSharedHdr *orphans = exec->shared_head;
    exec->shared_head = NULL;
    exec->shared_tail = NULL;
    for (KeelSharedHdr *sh = orphans; sh != NULL; sh = sh->all_next) {
        sh->detached = 1u;
        sh->torn_down = 1u;
    }
    keel_os_lock_release(exec->shared_lock);

    /* Step 2: Break cycles (Mutex[Option[Node]], Channel[Channel[...]], Task blobs).
     * Child shared_release calls see detached==1 and defer freeing to Step 3. */
    KeelSharedReleaseWl wl;
    keel_release_wl_init(&wl);
    for (KeelSharedHdr *sh = orphans; sh != NULL; sh = sh->all_next) {
        keel_shared_destroy_payloads_wl(sh, &wl);
    }
    /* Drain any non-detached foreign nodes pushed into wl (if any). */
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *dexec = dead->exec;
        if (dexec) {
            keel_os_lock_acquire(dexec->shared_lock);
            if (dead->detached) {
                keel_os_lock_release(dexec->shared_lock);
                continue;
            }
            keel_shared_list_unlink_locked(dexec, dead);
            keel_os_lock_release(dexec->shared_lock);
        }
        keel_shared_destroy_payloads_wl(dead, &wl);
        keel_shared_free_mem(dead);
    }
    keel_release_wl_fini(&wl);

    /* Step 3: Free all detached shared headers and OS locks. */
    KeelSharedHdr *cur = orphans;
    while (cur) {
        KeelSharedHdr *next = cur->all_next;
        keel_shared_free_mem(cur);
        cur = next;
    }

    keel_exec_reset_logs(exec);
    free(exec->fatal_msg);
    exec->fatal_msg = NULL;
    free(exec->trace_logs);
    free(exec->output_logs);
    free(exec->all_shards);
    free(exec->shards);
    keel_os_lock_free(exec->log_lock);
    keel_os_lock_free(exec->sched_lock);
    keel_os_lock_free(exec->shared_lock);
    exec->log_lock = NULL;
    exec->sched_lock = NULL;
    exec->shared_lock = NULL;
    free(exec);
}

KeelSharedHdr *keel_shared_retain(KeelSharedHdr *sh) {
    if (sh) (void)keel_atomic_fetch_add_u32(&sh->refs, 1u);
    return sh;
}

void keel_shared_release(KeelSharedHdr *sh) {
    if (!sh) return;
    if (keel_atomic_fetch_sub_u32(&sh->refs, 1u) != 1u) return;

    /* Iterative worklist prevents C-stack exhaustion on deep acyclic Channel/Mutex chains. */
    KeelSharedReleaseWl wl;
    keel_release_wl_init(&wl);
    keel_release_wl_push(&wl, sh);
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *exec = dead->exec;
        if (exec) {
            keel_os_lock_acquire(exec->shared_lock);
            if (dead->detached) {
                /* Executor teardown owns freeing this node in Step 3. */
                keel_os_lock_release(exec->shared_lock);
                continue;
            }
            keel_shared_list_unlink_locked(exec, dead);
            keel_os_lock_release(exec->shared_lock);
        }
        keel_shared_destroy_payloads_wl(dead, &wl);
        keel_shared_free_mem(dead);
    }
    keel_release_wl_fini(&wl);
}

KeelSharedAtomic *keel_shared_atomic_new(KeelExecState *exec, uint8_t val_kind, int64_t payload) {
    KeelSharedAtomic *sa = (KeelSharedAtomic *)calloc(1, sizeof(KeelSharedAtomic));
    if (!sa) abort();
    sa->val_kind = val_kind;
    keel_atomic_store_i64(&sa->payload, payload);
    shared_hdr_init(exec, &sa->hdr, KEEL_SHARED_ATOMIC);
    return sa;
}

KeelSharedMutex *keel_shared_mutex_new(KeelExecState *exec) {
    KeelSharedMutex *sm = (KeelSharedMutex *)calloc(1, sizeof(KeelSharedMutex));
    if (!sm) abort();
    sm->os_lock = keel_os_lock_alloc();
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
    sm->scalar_val = keel_val_unit();
    shared_hdr_init(exec, &sm->hdr, KEEL_SHARED_MUTEX);
    return sm;
}

KeelSharedChannel *keel_shared_channel_new(KeelExecState *exec) {
    KeelSharedChannel *sc = (KeelSharedChannel *)calloc(1, sizeof(KeelSharedChannel));
    if (!sc) abort();
    sc->os_lock = keel_os_lock_alloc();
    shared_hdr_init(exec, &sc->hdr, KEEL_SHARED_CHANNEL);
    return sc;
}

KeelSharedTask *keel_shared_task_new(KeelExecState *exec, KeelRt *owner_rt, uint32_t task_id,
                                     KeelObjTask *local_task) {
    KeelSharedTask *st = (KeelSharedTask *)calloc(1, sizeof(KeelSharedTask));
    if (!st) abort();
    st->os_lock = keel_os_lock_alloc();
    st->task_id = task_id;
    st->owner_rt = owner_rt;
    st->owner_inbox = (owner_rt && owner_rt->inbox) ? keel_mpsc_retain(owner_rt->inbox) : NULL;
    st->owner_local_task = local_task;
    st->cancel_gen = keel_rt_next_wait_gen(owner_rt);
    st->outcome_scalar = keel_val_unit();
    shared_hdr_init(exec, &st->hdr, KEEL_SHARED_TASK);
    return st;
}

KeelObjAtomic *keel_wrap_shared_atomic(KeelRt *rt, KeelSharedAtomic *sa) {
    KeelObjAtomic *a = (KeelObjAtomic *)keel_gc_alloc_old(rt, KEEL_OBJ_ATOMIC, sizeof(KeelObjAtomic));
    a->shared = (KeelSharedAtomic *)keel_shared_retain(&sa->hdr);
    return a;
}

KeelObjMutex *keel_wrap_shared_mutex(KeelRt *rt, KeelSharedMutex *sm) {
    KeelObjMutex *m = (KeelObjMutex *)keel_gc_alloc_old(rt, KEEL_OBJ_MUTEX, sizeof(KeelObjMutex));
    m->shared = (KeelSharedMutex *)keel_shared_retain(&sm->hdr);
    return m;
}

KeelObjChannel *keel_wrap_shared_channel(KeelRt *rt, KeelSharedChannel *sc) {
    KeelObjChannel *ch = (KeelObjChannel *)keel_gc_alloc_old(rt, KEEL_OBJ_CHANNEL, sizeof(KeelObjChannel));
    ch->shared = (KeelSharedChannel *)keel_shared_retain(&sc->hdr);
    return ch;
}

KeelObjTask *keel_wrap_shared_task(KeelRt *rt, KeelSharedTask *st) {
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    t->shared = (KeelSharedTask *)keel_shared_retain(&st->hdr);
    t->task_id = st->task_id;
    /* Every decoded Task wrapper is a proxy (even on st->owner_rt), because it has
     * no execution frame or local outcome_val/outcome_failure fields. */
    t->is_remote_proxy = 1u;
    t->done = (uint8_t)(keel_atomic_load_u32(&st->done) != 0u ? 1u : 0u);
    t->has_failure = (uint8_t)(keel_atomic_load_u32(&st->has_failure) != 0u ? 1u : 0u);
    t->outcome_val = keel_val_unit();
    t->resume_val = keel_val_unit();
    return t;
}

/* ============================================================================
 * Gamma Phase 2/3: Generation-Tagged Per-Shard MPSC Inbox
 * ============================================================================ */

static void mpsc_wake_shard_cb(void *ctx) {
    keel_shard_wake_signal((KeelShardWake *)ctx);
}

void keel_mpsc_msg_dispose(KeelMpscMsg *m) {
    if (!m) return;
    if (m->is_blob && m->payload_blob) {
        keel_send_blob_free(m->payload_blob);
        m->payload_blob = NULL;
    }
    if (m->tok) {
        keel_token_release(m->tok);
        m->tok = NULL;
    }
    if (m->shared_task) {
        keel_shared_release(&m->shared_task->hdr);
        m->shared_task = NULL;
    }
    if (m->shared_scope) {
        keel_shared_scope_release(m->shared_scope);
        m->shared_scope = NULL;
    }
    if (m->pool_group) {
        keel_pool_release(m->pool_group);
        m->pool_group = NULL;
    }
    free(m);
}

KeelMpscInbox *keel_mpsc_create(void) {
    KeelMpscInbox *in = (KeelMpscInbox *)calloc(1, sizeof(KeelMpscInbox));
    if (!in) abort();
    keel_atomic_store_u32(&in->refs, 1u);
    in->os_lock = keel_os_lock_alloc();
    return in;
}

void keel_mpsc_set_wake(KeelMpscInbox *inbox, KeelShardWake *wake) {
    if (!inbox) return;
    KeelShardWake *old_w = NULL;
    keel_os_lock_acquire(inbox->os_lock);
    if (inbox->wake_is_shard_wake && inbox->wake_ctx) {
        old_w = (KeelShardWake *)inbox->wake_ctx;
    }
    if (wake) {
        inbox->wake_fn = mpsc_wake_shard_cb;
        inbox->wake_ctx = keel_shard_wake_retain(wake);
        inbox->wake_is_shard_wake = 1u;
    } else {
        inbox->wake_fn = NULL;
        inbox->wake_ctx = NULL;
        inbox->wake_is_shard_wake = 0u;
    }
    keel_os_lock_release(inbox->os_lock);
    if (old_w) keel_shard_wake_release(old_w);
}

KeelMpscInbox *keel_mpsc_retain(KeelMpscInbox *inbox) {
    if (inbox) (void)keel_atomic_fetch_add_u32(&inbox->refs, 1u);
    return inbox;
}

void keel_mpsc_release(KeelMpscInbox *inbox) {
    if (!inbox) return;
    if (keel_atomic_fetch_sub_u32(&inbox->refs, 1u) != 1u) return;
    keel_mpsc_close_and_drain(inbox);
    if (inbox->wake_is_shard_wake && inbox->wake_ctx) {
        KeelShardWake *w = (KeelShardWake *)inbox->wake_ctx;
        inbox->wake_ctx = NULL;
        inbox->wake_is_shard_wake = 0u;
        keel_shard_wake_release(w);
    }
    keel_os_lock_free(inbox->os_lock);
    inbox->os_lock = NULL;
    free(inbox);
}

bool keel_mpsc_push_msg(KeelMpscInbox *inbox, KeelMpscMsg *msg) {
    if (!inbox || !msg) {
        keel_mpsc_msg_dispose(msg);
        return false;
    }
    msg->next = NULL;
    void (*wake_fn)(void *) = NULL;
    void *wake_ctx = NULL;
    bool is_sw = false;
    keel_os_lock_acquire(inbox->os_lock);
    if (inbox->closed) {
        keel_os_lock_release(inbox->os_lock);
        keel_mpsc_msg_dispose(msg);
        return false;
    }
    if (inbox->tail) inbox->tail->next = msg;
    else inbox->head = msg;
    inbox->tail = msg;
    (void)keel_atomic_fetch_add_u32(&inbox->approx_len, 1u);
    wake_fn = inbox->wake_fn;
    wake_ctx = inbox->wake_ctx;
    is_sw = (inbox->wake_is_shard_wake != 0u && wake_ctx != NULL);
    if (is_sw) (void)keel_shard_wake_retain((KeelShardWake *)wake_ctx);
    keel_os_lock_release(inbox->os_lock);
    if (wake_fn) wake_fn(wake_ctx);
    if (is_sw) keel_shard_wake_release((KeelShardWake *)wake_ctx);
    return true;
}


KeelMpscMsg *keel_mpsc_take_all(KeelMpscInbox *inbox) {
    if (!inbox || keel_atomic_load_u32(&inbox->approx_len) == 0u) return NULL;
    keel_os_lock_acquire(inbox->os_lock);
    KeelMpscMsg *head = inbox->head;
    inbox->head = NULL;
    inbox->tail = NULL;
    keel_atomic_store_u32(&inbox->approx_len, 0u);
    keel_os_lock_release(inbox->os_lock);
    return head;
}

void keel_mpsc_close_and_drain(KeelMpscInbox *inbox) {
    if (!inbox) return;
    keel_os_lock_acquire(inbox->os_lock);
    inbox->closed = 1u;
    KeelMpscMsg *head = inbox->head;
    inbox->head = NULL;
    inbox->tail = NULL;
    keel_atomic_store_u32(&inbox->approx_len, 0u);
    keel_os_lock_release(inbox->os_lock);
    while (head) {
        KeelMpscMsg *next = head->next;
        keel_mpsc_msg_dispose(head);
        head = next;
    }
}

/* keel_mpsc_destroy removed: lifetime is governed by keel_mpsc_retain/release. */

