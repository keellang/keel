#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(__wasi__)
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#endif

/* ============================================================================
 * Disentangled Multi-Core Fork-Join Engine (par.map / par.reduce)
 * ============================================================================ */

#if !defined(__wasi__)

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


#define KEEL_MAX_PAR_WORKERS        64u
#define KEEL_DEFAULT_PAR_THRESHOLD  64u
#define KEEL_PAR_PROBE_MIN_REM_NS   128000ull
#define KEEL_PAR_WORKER_STACK_SIZE  (2u * 1024u * 1024u)
#define KEEL_PAR_MAX_REDUCE_LEAVES  64u

enum {
    PAR_RES_OK    = 0,
    PAR_RES_PANIC = 1,
    PAR_RES_FATAL = 2
};

typedef struct KeelParResultItem {
    size_t index;
    size_t root_slot;
    uint8_t status;
} KeelParResultItem;

typedef struct KeelParSlotCache {
    KeelRt rt;
    KeelParResultItem *results;
    size_t result_count;
    size_t result_cap;
} KeelParSlotCache;

typedef void (*KeelParWorkerFn)(void *ctx, uint32_t slot_idx);

typedef struct KeelParThreadBoot {
    uint32_t slot_idx;
    uint64_t init_gen;
} KeelParThreadBoot;

typedef struct KeelParPool {
#if defined(_WIN32)
    SRWLOCK lock;
    CONDITION_VARIABLE wake_cv;
    CONDITION_VARIABLE done_cv;
    HANDLE threads[KEEL_MAX_PAR_WORKERS];
#else
    pthread_mutex_t lock;
    pthread_cond_t wake_cv;
    pthread_cond_t done_cv;
    pthread_t threads[KEEL_MAX_PAR_WORKERS];
    bool atexit_registered;
#endif
    bool busy;
    bool shutdown;
    uint32_t spawned;
    uint64_t generation;
    uint32_t active_bg;
    uint32_t remaining_bg;
    KeelParWorkerFn job_fn;
    void *job_ctx;
} KeelParPool;

static KeelParPool g_par_pool = {
#if defined(_WIN32)
    .lock = SRWLOCK_INIT,
    .wake_cv = CONDITION_VARIABLE_INIT,
    .done_cv = CONDITION_VARIABLE_INIT,
#else
    .lock = PTHREAD_MUTEX_INITIALIZER,
    .wake_cv = PTHREAD_COND_INITIALIZER,
    .done_cv = PTHREAD_COND_INITIALIZER,
#endif
};

static KeelParSlotCache g_par_slots[KEEL_MAX_PAR_WORKERS];
static KeelParThreadBoot g_par_boot[KEEL_MAX_PAR_WORKERS];

static inline size_t par_atomic_load_zu(const size_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    return (size_t)InterlockedCompareExchange64((volatile LONGLONG *)p, 0, 0);
#else
    return (size_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
#endif
}

static inline size_t par_atomic_fetch_add_zu(size_t *p, size_t d) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_fetch_add(p, d, __ATOMIC_ACQ_REL);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    return (size_t)InterlockedExchangeAdd64((volatile LONGLONG *)p, (LONGLONG)d);
#else
    return (size_t)InterlockedExchangeAdd((volatile LONG *)p, (LONG)d);
#endif
}

static inline void par_atomic_min_zu(size_t *p, size_t candidate) {
#if defined(__clang__) || defined(__GNUC__)
    size_t cur = __atomic_load_n(p, __ATOMIC_RELAXED);
    while (candidate < cur) {
        if (__atomic_compare_exchange_n(p, &cur, candidate, true,
                                        __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
            break;
        }
    }
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    for (;;) {
        LONGLONG cur = InterlockedCompareExchange64((volatile LONGLONG *)p, 0, 0);
        if ((size_t)cur <= candidate) break;
        if (InterlockedCompareExchange64((volatile LONGLONG *)p, (LONGLONG)candidate, cur) == cur) break;
    }
#else
    for (;;) {
        LONG cur = InterlockedCompareExchange((volatile LONG *)p, 0, 0);
        if ((size_t)cur <= candidate) break;
        if (InterlockedCompareExchange((volatile LONG *)p, (LONG)candidate, cur) == cur) break;
    }
#endif
}

static uint32_t par_detect_hw_threads(void) {
    static uint32_t cached = 0;
    uint32_t cur = par_atomic_load_u32(&cached);
    if (cur != 0) return cur;
    uint32_t n = 1;
#if defined(_WIN32)
    DWORD active = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
    if (active > 0) {
        n = (uint32_t)active;
    } else {
        SYSTEM_INFO si;
        GetSystemInfo(&si);
        if (si.dwNumberOfProcessors > 0) n = (uint32_t)si.dwNumberOfProcessors;
    }
#else
    long sc = sysconf(_SC_NPROCESSORS_ONLN);
    if (sc > 0) n = (uint32_t)sc;
#endif
    if (n > 32u) n = 32u;
    if (n < 1u) n = 1u;
    par_atomic_store_u32(&cached, n);
    return n;
}

static uint32_t par_configured_threads(void) {
    const char *env = getenv("KEEL_PAR_THREADS");
    if (env && env[0]) {
        unsigned char c0 = (unsigned char)env[0];
        if (c0 >= '0' && c0 <= '9') {
            errno = 0;
            char *end = NULL;
            unsigned long parsed = strtoul(env, &end, 10);
            if (errno == 0 && end && *end == '\0' && parsed >= 1ul) {
                if (parsed > KEEL_MAX_PAR_WORKERS) return KEEL_MAX_PAR_WORKERS;
                return (uint32_t)parsed;
            }
        }
    }
    return par_detect_hw_threads();
}

static int64_t par_now_ns(void) {
#if defined(_WIN32)
    static volatile LONGLONG cached_freq = 0;
    LONGLONG f = InterlockedCompareExchange64(&cached_freq, 0, 0);
    if (f == 0) {
        LARGE_INTEGER qf;
        if (!QueryPerformanceFrequency(&qf) || qf.QuadPart <= 0) return 0;
        f = qf.QuadPart;
        InterlockedCompareExchange64(&cached_freq, f, 0);
    }
    LARGE_INTEGER now;
    if (!QueryPerformanceCounter(&now) || now.QuadPart <= 0) return 0;
    uint64_t q = (uint64_t)now.QuadPart / (uint64_t)f;
    uint64_t r = (uint64_t)now.QuadPart % (uint64_t)f;
    return (int64_t)(q * 1000000000ULL + (r * 1000000000ULL) / (uint64_t)f);
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (int64_t)((uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec);
#endif
}

static size_t par_configured_threshold_ex(bool *out_explicit) {
    if (out_explicit) *out_explicit = false;
    const char *env = getenv("KEEL_PAR_THRESHOLD");
    if (env && env[0] >= '0' && env[0] <= '9') {
        char *end = NULL;
        errno = 0;
        unsigned long long parsed = strtoull(env, &end, 10);
        if (errno != ERANGE && end && *end == '\0' && parsed >= 1ull && parsed <= (unsigned long long)SIZE_MAX) {
            if (out_explicit) *out_explicit = true;
            return (parsed < 2ull) ? 2u : (size_t)parsed;
        }
    }
    return KEEL_DEFAULT_PAR_THRESHOLD;
}

static size_t par_configured_threshold(void) {
    return par_configured_threshold_ex(NULL);
}

static void par_pool_lock(void) {
#if defined(_WIN32)
    AcquireSRWLockExclusive(&g_par_pool.lock);
#else
    if (pthread_mutex_lock(&g_par_pool.lock) != 0) abort();
#endif
}

static void par_pool_unlock(void) {
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&g_par_pool.lock);
#else
    if (pthread_mutex_unlock(&g_par_pool.lock) != 0) abort();
#endif
}

static void par_worker_loop(uint32_t slot_idx, uint64_t last_gen) {
    for (;;) {
        par_pool_lock();
        while (!g_par_pool.shutdown &&
               (g_par_pool.generation == last_gen || slot_idx > g_par_pool.active_bg)) {
#if defined(_WIN32)
            SleepConditionVariableSRW(&g_par_pool.wake_cv, &g_par_pool.lock, INFINITE, 0);
#else
            pthread_cond_wait(&g_par_pool.wake_cv, &g_par_pool.lock);
#endif
        }
        if (g_par_pool.shutdown) {
            par_pool_unlock();
            return;
        }
        last_gen = g_par_pool.generation;
        KeelParWorkerFn fn = g_par_pool.job_fn;
        void *ctx = g_par_pool.job_ctx;
        par_pool_unlock();

        fn(ctx, slot_idx);

        par_pool_lock();
        if (--g_par_pool.remaining_bg == 0) {
#if defined(_WIN32)
            WakeAllConditionVariable(&g_par_pool.done_cv);
#else
            pthread_cond_signal(&g_par_pool.done_cv);
#endif
        }
        par_pool_unlock();
    }
}

#if defined(_WIN32)
static DWORD WINAPI par_worker_thread_entry(LPVOID arg) {
    KeelParThreadBoot *boot = (KeelParThreadBoot *)arg;
    par_worker_loop(boot->slot_idx, boot->init_gen);
    return 0;
}
#else
static void *par_worker_thread_entry(void *arg) {
    KeelParThreadBoot *boot = (KeelParThreadBoot *)arg;
    par_worker_loop(boot->slot_idx, boot->init_gen);
    return NULL;
}

static void par_pool_atexit_shutdown(void) {
    par_pool_lock();
    g_par_pool.shutdown = true;
    uint32_t n = g_par_pool.spawned;
    pthread_cond_broadcast(&g_par_pool.wake_cv);
    par_pool_unlock();

    for (uint32_t s = 1; s <= n; s++) {
        pthread_join(g_par_pool.threads[s], NULL);
    }
    for (uint32_t s = 0; s < KEEL_MAX_PAR_WORKERS; s++) {
        KeelParSlotCache *sc = &g_par_slots[s];
        keel_frame_pool_destroy(&sc->rt);
        keel_wait_pool_destroy(&sc->rt);
        free(sc->rt.ready_buf);
        free(sc->rt.nursery_base);
        free(sc->rt.remset);
        free(sc->rt.worklist);
        free(sc->rt.temp_roots);
        free(sc->results);
        memset(sc, 0, sizeof(*sc));
    }
}
#endif

static bool par_pool_acquire(uint32_t requested_workers, uint32_t *out_workers) {
    if (requested_workers < 2u) return false;
    if (requested_workers > KEEL_MAX_PAR_WORKERS) requested_workers = KEEL_MAX_PAR_WORKERS;
    uint32_t bg_want = requested_workers - 1u;

    par_pool_lock();
    if (g_par_pool.busy || g_par_pool.shutdown) {
        par_pool_unlock();
        return false;
    }
#if !defined(_WIN32)
    if (!g_par_pool.atexit_registered) {
        atexit(par_pool_atexit_shutdown);
        g_par_pool.atexit_registered = true;
    }
#endif
    while (g_par_pool.spawned < bg_want) {
        uint32_t next_slot = g_par_pool.spawned + 1u;
        g_par_boot[next_slot].slot_idx = next_slot;
        g_par_boot[next_slot].init_gen = g_par_pool.generation;
#if defined(_WIN32)
        HANDLE h = CreateThread(NULL, KEEL_PAR_WORKER_STACK_SIZE,
                                par_worker_thread_entry, &g_par_boot[next_slot], 0, NULL);
        if (!h) break;
        g_par_pool.threads[next_slot] = h;
#else
        pthread_attr_t attr;
        if (pthread_attr_init(&attr) != 0) break;
        (void)pthread_attr_setstacksize(&attr, KEEL_PAR_WORKER_STACK_SIZE);
        int rc = pthread_create(&g_par_pool.threads[next_slot], &attr,
                                par_worker_thread_entry, &g_par_boot[next_slot]);
        pthread_attr_destroy(&attr);
        if (rc != 0) break;
#endif
        g_par_pool.spawned = next_slot;
    }
    uint32_t bg_avail = (g_par_pool.spawned < bg_want) ? g_par_pool.spawned : bg_want;
    if (bg_avail == 0u) {
        par_pool_unlock();
        return false;
    }
    g_par_pool.busy = true;
    *out_workers = bg_avail + 1u;
    par_pool_unlock();
    return true;
}

static void par_pool_execute(KeelParWorkerFn fn, void *ctx, uint32_t total_workers) {
    uint32_t bg = total_workers - 1u;
    par_pool_lock();
    g_par_pool.job_fn = fn;
    g_par_pool.job_ctx = ctx;
    g_par_pool.active_bg = bg;
    g_par_pool.remaining_bg = bg;
    g_par_pool.generation++;
#if defined(_WIN32)
    WakeAllConditionVariable(&g_par_pool.wake_cv);
#else
    pthread_cond_broadcast(&g_par_pool.wake_cv);
#endif
    par_pool_unlock();

    /* Parent participates as slot 0 */
    fn(ctx, 0u);

    par_pool_lock();
    while (g_par_pool.remaining_bg > 0u) {
#if defined(_WIN32)
        SleepConditionVariableSRW(&g_par_pool.done_cv, &g_par_pool.lock, INFINITE, 0);
#else
        pthread_cond_wait(&g_par_pool.done_cv, &g_par_pool.lock);
#endif
    }
    g_par_pool.job_fn = NULL;
    g_par_pool.job_ctx = NULL;
    g_par_pool.active_bg = 0u;
    par_pool_unlock();
}

static void par_pool_release(void) {
    par_pool_lock();
    g_par_pool.busy = false;
    par_pool_unlock();
}

static void par_slot_prepare(KeelParSlotCache *slot, uint32_t slot_idx,
                             const KeelRt *parent_rt, const KeelFrame *caller_frame) {
    KeelRt *wrt = &slot->rt;
    size_t max_cap = parent_rt->nursery_cap;
    size_t init_cap = max_cap > KEEL_DEFAULT_WORKER_NURSERY_BYTES
        ? KEEL_DEFAULT_WORKER_NURSERY_BYTES
        : max_cap;
    wrt->worker_nursery_max = max_cap;
    if (!wrt->nursery_base || wrt->nursery_cap != init_cap) {
        free(wrt->nursery_base);
        wrt->nursery_base = (uint8_t *)malloc(init_cap);
        if (!wrt->nursery_base) abort();
        wrt->nursery_cap = init_cap;
    }
    wrt->hdr.nursery_cur = wrt->nursery_base;
    wrt->mod = parent_rt->mod;
    wrt->max_call_depth = parent_rt->max_call_depth;
    wrt->ctfe_budget = NULL;
    wrt->gc_stats_enabled = parent_rt->gc_stats_enabled;
    wrt->gc_stress_enabled = parent_rt->gc_stress_enabled;
    keel_rt_sync_ticks_needed(wrt);
#ifdef KEEL_DEBUG_GC
    wrt->gc_shadow_check_enabled = parent_rt->gc_shadow_check_enabled;
    wrt->gc_shadow_checks = 0;
#endif
    wrt->backtrace_enabled = parent_rt->backtrace_enabled;
    wrt->json_backtrace = parent_rt->json_backtrace;
    wrt->capture_output = false;
    wrt->embedded_mode = parent_rt->embedded_mode;
    wrt->next_task_id = 1;
    wrt->prof = NULL;
    wrt->reactor = NULL;
    wrt->fn_table = parent_rt->fn_table;
    wrt->fn_table_cap = parent_rt->fn_table_cap;
    wrt->consts = parent_rt->consts;
    wrt->const_states = parent_rt->const_states;
    wrt->const_count = parent_rt->const_count;
    wrt->traces = NULL;
    wrt->trace_count = 0;
    wrt->trace_cap = 0;
    wrt->outputs = NULL;
    wrt->output_count = 0;
    wrt->output_cap = 0;
    wrt->output_bytes = 0;
    wrt->temp_root_count = 0;
    wrt->old_head = NULL;
    wrt->old_bytes = 0;
    wrt->old_count = 0;
    wrt->major_min_threshold = parent_rt->major_min_threshold;
    wrt->major_threshold = parent_rt->major_min_threshold;
    wrt->remset_count = 0;
    memset(&wrt->gc_stats, 0, sizeof(KeelGcStats));
    wrt->root_task = NULL;
    wrt->current_task = NULL;
    wrt->active_tasks_head = NULL;
    wrt->active_tasks_tail = NULL;
    wrt->ready_head = 0;
    wrt->ready_len = 0;
    wrt->has_fatal = false;
    wrt->fatal_failure = NULL;
    wrt->sync_call_depth = 0;
    wrt->sync_stack_base = 0;
    wrt->step_yielded = false;
    wrt->worker_id = (uint16_t)(slot_idx + 1u);
    wrt->par_depth = parent_rt->par_depth + 1u;
    wrt->held_mutex_count = 0;
    wrt->bt_parent_frame = caller_frame;
    wrt->fast_ii_i_tbl = parent_rt->fast_ii_i_tbl;
    wrt->fast_ii_i_owned = false;
    wrt->exec = parent_rt->exec;
    wrt->inbox = NULL;
    wrt->tearing_down = 0;
    keel_rt_sync_nursery_limit(wrt);
    slot->result_count = 0;
}

static void par_slot_record(KeelParSlotCache *slot, size_t index, KeelVal v, uint8_t status) {
    size_t root_slot = keel_gc_root_push(&slot->rt, v);
    if (slot->result_count == slot->result_cap) {
        size_t new_cap = slot->result_cap ? slot->result_cap * 2u : 64u;
        KeelParResultItem *nb = (KeelParResultItem *)realloc(
            slot->results, new_cap * sizeof(KeelParResultItem));
        if (!nb) abort();
        slot->results = nb;
        slot->result_cap = new_cap;
    }
    slot->results[slot->result_count++] = (KeelParResultItem){
        .index = index,
        .root_slot = root_slot,
        .status = status
    };
}

static KeelObjTask *par_worker_ensure_task(KeelRt *wrt, KeelObjTask **cached_task) {
    if (*cached_task == NULL) {
        KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(wrt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        t->task_id = wrt->next_task_id++;
        keel_sched_task_active_add(wrt, t);
        *cached_task = t;
    }
    KeelObjTask *t = *cached_task;
    if (!t->shared) {
        t->shared = keel_shared_task_new(wrt->exec, wrt, t->task_id, t);
    }
    t->done = 0;
    t->has_failure = 0;
    t->launched = 1;
    t->is_remote_proxy = 0;
    keel_atomic_store_u32(&t->shared->done, 0u);
    keel_atomic_store_u32(&t->shared->has_failure, 0u);
    keel_atomic_store_u32(&t->shared->joined, 0u);
    t->scope = NULL;
    t->outcome_val = keel_val_unit();
    t->outcome_failure = NULL;
    t->pending_cancel = NULL;
    t->resume_val = keel_val_unit();
    t->pending_panic = NULL;
    t->top_frame = NULL;
    keel_sched_task_active_add(wrt, t);
    wrt->root_task = t;
    return t;
}

static void par_worker_finish_heap(KeelParSlotCache *slot, KeelObjTask *w_task) {
    KeelRt *wrt = &slot->rt;
    if (wrt->ready_buf && wrt->ready_len > 0) {
        for (size_t i = 0; i < wrt->ready_len; i++) {
            size_t idx = (wrt->ready_head + i) % wrt->ready_cap;
            if (wrt->ready_buf[idx].token) {
                keel_token_unlink_waiter(wrt->ready_buf[idx].token);
                keel_token_release(wrt->ready_buf[idx].token);
                wrt->ready_buf[idx].token = NULL;
            }
        }
        wrt->ready_head = 0;
        wrt->ready_len = 0;
    }
    if (w_task != NULL) {
        keel_sched_task_active_remove(wrt, w_task);
        keel_gc_free_task_aux(w_task);
        w_task->scope = NULL;
        w_task->outcome_val = keel_val_unit();
        w_task->outcome_failure = NULL;
        w_task->pending_cancel = NULL;
        w_task->resume_val = keel_val_unit();
        w_task->pending_panic = NULL;
    }
    wrt->root_task = NULL;
    wrt->current_task = NULL;
    wrt->has_fatal = false;
    wrt->fatal_failure = NULL;
    wrt->held_mutex_count = 0;
    if (keel_rt_nursery_used(wrt) > 0 || wrt->remset_count > 0) {
        keel_gc_evacuate_nursery(wrt);
    }
}

static void par_splice_worker_heaps(KeelRt *parent_rt, uint32_t total_workers) {
    for (uint32_t s = 0; s < total_workers; s++) {
        KeelRt *wrt = &g_par_slots[s].rt;
        KeelObjHdr *head = wrt->old_head;
        if (head != NULL) {
            KeelObjHdr *tail = head;
            for (;;) {
                tail->reserved = 0;
                if (tail->gc_next == NULL) break;
                tail = tail->gc_next;
            }
            tail->gc_next = parent_rt->old_head;
            parent_rt->old_head = head;
            parent_rt->old_count += wrt->old_count;
            parent_rt->old_bytes += wrt->old_bytes;
            wrt->old_head = NULL;
            wrt->old_count = 0;
            wrt->old_bytes = 0;
        }
        parent_rt->gc_stats.minor_gcs += wrt->gc_stats.minor_gcs;
        parent_rt->gc_stats.major_gcs += wrt->gc_stats.major_gcs;
        parent_rt->gc_stats.young_allocs += wrt->gc_stats.young_allocs;
        parent_rt->gc_stats.young_bytes += wrt->gc_stats.young_bytes;
        parent_rt->gc_stats.old_direct_allocs += wrt->gc_stats.old_direct_allocs;
        parent_rt->gc_stats.promoted_objs += wrt->gc_stats.promoted_objs;
        parent_rt->gc_stats.promoted_bytes += wrt->gc_stats.promoted_bytes;
        parent_rt->gc_stats.major_swept_objs += wrt->gc_stats.major_swept_objs;
        parent_rt->gc_stats.major_swept_bytes += wrt->gc_stats.major_swept_bytes;
        parent_rt->gc_stats.write_barriers += wrt->gc_stats.write_barriers;
        if (wrt->gc_stats.peak_nursery_bytes > parent_rt->gc_stats.peak_nursery_bytes) {
            parent_rt->gc_stats.peak_nursery_bytes = wrt->gc_stats.peak_nursery_bytes;
        }
#ifdef KEEL_DEBUG_GC
        parent_rt->gc_shadow_checks += wrt->gc_shadow_checks;
#endif
    }
    if (parent_rt->old_bytes > parent_rt->gc_stats.peak_old_bytes) {
        parent_rt->gc_stats.peak_old_bytes = parent_rt->old_bytes;
    }
}

static void par_reset_slots_post_harvest(uint32_t total_workers) {
    for (uint32_t s = 0; s < total_workers; s++) {
        g_par_slots[s].rt.temp_root_count = 0;
        g_par_slots[s].rt.bt_parent_frame = NULL;
        g_par_slots[s].rt.fast_ii_i_tbl = NULL;
        g_par_slots[s].result_count = 0;
    }
}

typedef struct ParMapJobCtx {
    KeelObjList *list;
    KeelObjClosure *closure;
    size_t len;
    uint32_t workers;
    int32_t caller_depth;
    int32_t span_id;
    size_t next_idx;
    size_t min_fail_idx;
} ParMapJobCtx;

static void par_map_worker_fn(void *raw_ctx, uint32_t slot_idx) {
    ParMapJobCtx *ctx = (ParMapJobCtx *)raw_ctx;
    KeelParSlotCache *slot = &g_par_slots[slot_idx];
    KeelRt *wrt = &slot->rt;
    KeelObjTask *w_task = NULL;
    size_t my_chunk = 1u;
    size_t tail_denom = (size_t)(ctx->workers ? ctx->workers : 1u) * 4u;

    for (;;) {
        size_t fail_bound = par_atomic_load_zu(&ctx->min_fail_idx);
        if (par_atomic_load_zu(&ctx->next_idx) >= fail_bound) break;
        size_t start = par_atomic_fetch_add_zu(&ctx->next_idx, my_chunk);
        if (start >= ctx->len || start >= fail_bound) break;
        size_t stop = start + my_chunk;
        if (stop > ctx->len) stop = ctx->len;
        int64_t chunk_t0 = par_now_ns();
        bool chunk_done = true;

        for (size_t idx = start; idx < stop; idx++) {
            if (idx >= par_atomic_load_zu(&ctx->min_fail_idx)) {
                chunk_done = false;
                break;
            }

            KeelObjTask *t = par_worker_ensure_task(wrt, &w_task);
            wrt->current_task = t;
            KeelVal item = keel_list_get(ctx->list, idx);
            int32_t st = keel_push_closure_call(wrt, NULL, ctx->closure, &item, 1,
                                           ctx->caller_depth + 1, ctx->span_id, -1, -1);
            wrt->current_task = NULL;

            if (st == KEEL_STEP_PANICKED) {
                if (wrt->has_fatal) {
                    KeelObjFailure *ff = wrt->fatal_failure
                        ? wrt->fatal_failure
                        : keel_alloc_failure(wrt, "fatal error", 11, keel_no_span());
                    wrt->has_fatal = false;
                    wrt->fatal_failure = NULL;
                    keel_gc_free_task_aux(t);
                    par_slot_record(slot, idx, keel_val_obj(&ff->hdr), PAR_RES_FATAL);
                } else {
                    KeelObjFailure *pf = t->pending_panic
                        ? t->pending_panic
                        : keel_alloc_failure(wrt, "panic", 5, keel_no_span());
                    t->pending_panic = NULL;
                    keel_gc_free_task_aux(t);
                    par_slot_record(slot, idx, keel_val_obj(&pf->hdr), PAR_RES_PANIC);
                }
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }

            keel_sched_drive_task(wrt, t, false, keel_val_unit(), NULL);
            if (!t->done && !wrt->has_fatal) {
                keel_sched_run_until_done(wrt);
            }

            if (wrt->has_fatal) {
                KeelObjFailure *ff = wrt->fatal_failure
                    ? wrt->fatal_failure
                    : keel_alloc_failure(wrt, "fatal error", 11, keel_no_span());
                wrt->has_fatal = false;
                wrt->fatal_failure = NULL;
                keel_gc_free_task_aux(t);
                par_slot_record(slot, idx, keel_val_obj(&ff->hdr), PAR_RES_FATAL);
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }
            if (t->has_failure) {
                KeelObjFailure *pf = t->outcome_failure
                    ? t->outcome_failure
                    : keel_alloc_failure(wrt, "panic", 5, keel_no_span());
                keel_gc_free_task_aux(t);
                par_slot_record(slot, idx, keel_val_obj(&pf->hdr), PAR_RES_PANIC);
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }
            par_slot_record(slot, idx, t->outcome_val, PAR_RES_OK);
        }

        if (chunk_done && stop < ctx->len && chunk_t0 > 0) {
            int64_t chunk_t1 = par_now_ns();
            if (chunk_t1 > chunk_t0) {
                int64_t dt = chunk_t1 - chunk_t0;
                size_t rem_cap = (ctx->len - stop) / tail_denom;
                if (rem_cap < 1u) rem_cap = 1u;
                else if (rem_cap > 256u) rem_cap = 256u;
                if (dt > 80000 && my_chunk > 1u) {
                    my_chunk = 1u;
                } else if (my_chunk > rem_cap) {
                    my_chunk = rem_cap;
                } else if (dt < 20000 && my_chunk < rem_cap) {
                    my_chunk = (my_chunk <= rem_cap / 2u) ? (my_chunk * 2u) : rem_cap;
                }
            }
        }
    }

    par_worker_finish_heap(slot, w_task);
}

typedef struct ParReduceTreeNode {
    int32_t start;
    int32_t count;
    int32_t left;
    int32_t right;
    int32_t leaf_idx;
} ParReduceTreeNode;

typedef struct ParReduceJobCtx {
    KeelObjList *list;
    KeelObjClosure *closure;
    const ParReduceTreeNode *leaves[KEEL_PAR_MAX_REDUCE_LEAVES];
    size_t leaf_count;
    int32_t caller_depth;
    int32_t span_id;
    size_t next_leaf;
    uint32_t leaf0_failed;
} ParReduceJobCtx;

static int32_t par_build_reduce_tree(ParReduceTreeNode *nodes, int32_t *node_count,
                                     const ParReduceTreeNode **leaves, size_t *leaf_count,
                                     int32_t start, int32_t count,
                                     uint32_t depth, uint32_t max_depth) {
    int32_t idx = (*node_count)++;
    nodes[idx].start = start;
    nodes[idx].count = count;
    if (depth >= max_depth || count < 2) {
        int32_t k = (int32_t)(*leaf_count);
        nodes[idx].left = -1;
        nodes[idx].right = -1;
        nodes[idx].leaf_idx = k;
        leaves[*leaf_count] = &nodes[idx];
        (*leaf_count)++;
        return idx;
    }
    int32_t half = count / 2;
    nodes[idx].leaf_idx = -1;
    int32_t l = par_build_reduce_tree(nodes, node_count, leaves, leaf_count,
                                      start, half, depth + 1u, max_depth);
    int32_t r = par_build_reduce_tree(nodes, node_count, leaves, leaf_count,
                                      start + half, count - half, depth + 1u, max_depth);
    nodes[idx].left = l;
    nodes[idx].right = r;
    return idx;
}

static void par_reduce_worker_fn(void *raw_ctx, uint32_t slot_idx) {
    ParReduceJobCtx *ctx = (ParReduceJobCtx *)raw_ctx;
    KeelParSlotCache *slot = &g_par_slots[slot_idx];
    KeelRt *wrt = &slot->rt;
    KeelObjTask *w_task = NULL;

    for (;;) {
        if (par_atomic_load_u32(&ctx->leaf0_failed) != 0u) break;
        size_t k = par_atomic_fetch_add_zu(&ctx->next_leaf, 1u);
        if (k >= ctx->leaf_count) break;
        if (k > 0u && par_atomic_load_u32(&ctx->leaf0_failed) != 0u) break;

        const ParReduceTreeNode *leaf = ctx->leaves[k];
        if (leaf->count == 1) {
            par_slot_record(slot, k, keel_list_get(ctx->list, (size_t)leaf->start), PAR_RES_OK);
            continue;
        }

        KeelObjTask *t = par_worker_ensure_task(wrt, &w_task);
        KeelFrame *cf = keel_frame_alloc_rt(wrt, KEEL_FRAME_CONT_PAR_REDUCE, 5,
                                            ctx->caller_depth, ctx->span_id);
        cf->hdr.slots[0] = keel_val_obj(&ctx->list->hdr);
        cf->hdr.slots[1] = keel_val_obj(&ctx->closure->hdr);
        cf->cont_state = 0;
        cf->cont_aux0 = leaf->start;
        cf->cont_aux1 = leaf->count;
        cf->cont_i64 = 0;
        keel_task_push_frame(t, cf);

        keel_sched_drive_task(wrt, t, false, keel_val_unit(), NULL);
        if (!t->done && !wrt->has_fatal) {
            keel_sched_run_until_done(wrt);
        }

        if (wrt->has_fatal) {
            KeelObjFailure *ff = wrt->fatal_failure
                ? wrt->fatal_failure
                : keel_alloc_failure(wrt, "fatal error", 11, keel_no_span());
            wrt->has_fatal = false;
            wrt->fatal_failure = NULL;
            keel_gc_free_task_aux(t);
            par_slot_record(slot, k, keel_val_obj(&ff->hdr), PAR_RES_FATAL);
            if (k == 0u) par_atomic_store_u32(&ctx->leaf0_failed, 1u);
        } else if (t->has_failure) {
            KeelObjFailure *pf = t->outcome_failure
                ? t->outcome_failure
                : keel_alloc_failure(wrt, "panic", 5, keel_no_span());
            keel_gc_free_task_aux(t);
            par_slot_record(slot, k, keel_val_obj(&pf->hdr), PAR_RES_PANIC);
            if (k == 0u) par_atomic_store_u32(&ctx->leaf0_failed, 1u);
        } else {
            par_slot_record(slot, k, t->outcome_val, PAR_RES_OK);
        }
    }

    par_worker_finish_heap(slot, w_task);
}

/* Evaluates cl(args...) synchronously above base_frame on parent_rt
 * while keeping base_frame and its ancestors intact on current_task->top_frame. */
static uint8_t par_eval_call_above(KeelRt *rt, KeelFrame *base_frame,
                                   size_t r_cb, const size_t *r_args, size_t argc,
                                   int32_t span_id, size_t r_out) {
    KeelObjTask *task = rt->current_task;
    int32_t saved_pc = base_frame->hdr.pc;
    int32_t saved_resume_dst = base_frame->resume_dst;

    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(rt->temp_roots[r_cb]);
    int32_t fn_id = cl->fn_id;
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    int32_t call_depth = base_frame->depth + 1;
    if (call_depth > rt->max_call_depth) {
        keel_raise_panic(rt, base_frame, "stack overflow", span_id);
        KeelObjFailure *pf = task->pending_panic;
        task->pending_panic = NULL;
        rt->temp_roots[r_out] = pf ? keel_val_obj(&pf->hdr) : keel_val_unit();
        return PAR_RES_PANIC;
    }

    KeelFrame *callee = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, call_depth, span_id);
    callee->fn_id = fn_id;
    callee->step_fn = desc->step;
    callee->hdr.pc = desc->entry_pc;
    for (size_t i = 0; i < cl->len; i++) {
        callee->hdr.slots[desc->param_slots[i]] = cl->captures[i];
    }
    for (size_t i = 0; i < argc; i++) {
        callee->hdr.slots[desc->param_slots[cl->len + i]] = rt->temp_roots[r_args[i]];
    }

    const KeelFrame *parent_llvm = base_frame;
    while (parent_llvm && parent_llvm->kind != KEEL_FRAME_LLVM) {
        parent_llvm = parent_llvm->parent;
    }
    callee->prof_stack_depth = parent_llvm ? (parent_llvm->prof_stack_depth + 1u) : 1u;
    keel_task_push_frame(task, callee);

    volatile uint8_t stack_anchor = 0;
    uintptr_t prev_stack_base = rt->sync_stack_base;
    rt->sync_stack_base = (uintptr_t)&stack_anchor;

    size_t mark = rt->temp_root_count;
    size_t r_cur_fail = keel_gc_root_push(rt, keel_val_unit());
    uint8_t status = PAR_RES_OK;

    while (task->top_frame != base_frame && !rt->has_fatal) {
        KeelFrame *f = task->top_frame;
        KeelObjFailure *cur_fail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cur_fail]);

        if (cur_fail != NULL) {
            if (f->kind == KEEL_FRAME_LLVM) {
                if (f->unwinding_failure != NULL) {
                    size_t umark = rt->temp_root_count;
                    size_t r_base = keel_gc_root_push(rt, keel_val_obj(&f->unwinding_failure->hdr));
                    f->unwinding_failure = keel_failure_append(rt, r_base, r_cur_fail);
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

        if (f->kind == KEEL_FRAME_LLVM && f->unwinding_failure != NULL) {
            if (f->guard_count == 0) {
                KeelVal fv = keel_val_obj(&f->unwinding_failure->hdr);
                task->top_frame = f->parent;
                keel_frame_free_rt(rt, f);
                if (task->top_frame == base_frame) {
                    rt->temp_roots[r_out] = fv;
                    status = PAR_RES_PANIC;
                    break;
                }
                rt->temp_roots[r_cur_fail] = fv;
                continue;
            }
            KeelGuard g = f->guards[--f->guard_count];
            if (g.kind == KEEL_GUARD_HANDLER) {
                keel_stack_arena_rewind(rt, g.arena_mark, g.arena_epoch);
                f->hdr.pc = g.handler_pc;
                f->hdr.slots[g.handler_slot] = keel_val_obj(&f->unwinding_failure->hdr);
                f->unwinding_failure = NULL;
                continue;
            }
            int32_t gst = keel_run_cleanup_guard(rt, f, g, f->last_span, -1);
            if (gst == KEEL_STEP_PANICKED) {
                if (rt->has_fatal) break;
                rt->temp_roots[r_cur_fail] = task->pending_panic
                    ? keel_val_obj(&task->pending_panic->hdr) : keel_val_unit();
                task->pending_panic = NULL;
            }
            continue;
        }

        rt->step_yielded = false;
        int32_t st = (f->kind == KEEL_FRAME_LLVM) ? f->step_fn(rt, f) : keel_sched_cont_step(rt, f);
        if (rt->has_fatal) break;

        if (st == KEEL_STEP_DONE) {
            KeelVal res = f->hdr.result;
            task->top_frame = f->parent;
            keel_frame_free_rt(rt, f);
            if (task->top_frame == base_frame) {
                rt->temp_roots[r_out] = res;
                status = PAR_RES_OK;
                break;
            }
            if (task->top_frame->unwinding_failure == NULL && task->top_frame->resume_dst >= 0) {
                task->top_frame->hdr.slots[task->top_frame->resume_dst] = res;
                task->top_frame->resume_dst = -1;
            }
        } else if (st == KEEL_STEP_PANICKED || (st == KEEL_STEP_SUSPENDED && task->pending_panic != NULL)) {
            KeelObjFailure *pf = task->pending_panic;
            task->pending_panic = NULL;
            if (!pf) pf = keel_alloc_failure(rt, "panic", 5, keel_no_span());
            rt->temp_roots[r_cur_fail] = keel_val_obj(&pf->hdr);
        }
    }

    if (rt->has_fatal) {
        while (task->top_frame != base_frame && task->top_frame != NULL) {
            KeelFrame *f = task->top_frame;
            if (f->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
                keel_mutex_unlock_abandoned((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]));
            }
            task->top_frame = f->parent;
            keel_frame_free_rt(rt, f);
        }
        rt->temp_roots[r_out] = rt->fatal_failure
            ? keel_val_obj(&rt->fatal_failure->hdr) : keel_val_unit();
        status = PAR_RES_FATAL;
    }

    base_frame->hdr.pc = saved_pc;
    base_frame->resume_dst = saved_resume_dst;
    rt->sync_stack_base = prev_stack_base;
    keel_gc_root_pop(rt, mark);
    return status;
}

static uint8_t par_eval_combine_above(KeelRt *rt, KeelFrame *base_frame,
                                      size_t r_cb, size_t r_left, size_t r_right,
                                      int32_t span_id, size_t r_out) {
    size_t args[2] = { r_left, r_right };
    return par_eval_call_above(rt, base_frame, r_cb, args, 2u, span_id, r_out);
}

static uint8_t par_eval_reduce_top_tree(KeelRt *rt, KeelFrame *base_frame,
                                        const ParReduceTreeNode *nodes, int32_t node_idx,
                                        size_t r_cb, size_t r_leaf_base,
                                        const uint8_t *leaf_status,
                                        int32_t span_id, size_t r_out) {
    const ParReduceTreeNode *nd = &nodes[node_idx];
    if (nd->leaf_idx >= 0) {
        size_t k = (size_t)nd->leaf_idx;
        rt->temp_roots[r_out] = rt->temp_roots[r_leaf_base + k];
        return leaf_status[k];
    }
    size_t mark = rt->temp_root_count;
    size_t r_l = keel_gc_root_push(rt, keel_val_unit());
    size_t r_r = keel_gc_root_push(rt, keel_val_unit());

    uint8_t lst = par_eval_reduce_top_tree(rt, base_frame, nodes, nd->left,
                                           r_cb, r_leaf_base, leaf_status, span_id, r_l);
    if (lst != PAR_RES_OK) {
        rt->temp_roots[r_out] = rt->temp_roots[r_l];
        keel_gc_root_pop(rt, mark);
        return lst;
    }
    uint8_t rst = par_eval_reduce_top_tree(rt, base_frame, nodes, nd->right,
                                           r_cb, r_leaf_base, leaf_status, span_id, r_r);
    if (rst != PAR_RES_OK) {
        rt->temp_roots[r_out] = rt->temp_roots[r_r];
        keel_gc_root_pop(rt, mark);
        return rst;
    }
    uint8_t cst = par_eval_combine_above(rt, base_frame, r_cb, r_l, r_r, span_id, r_out);
    keel_gc_root_pop(rt, mark);
    return cst;
}

static uint8_t par_eval_map_item_guarded(KeelRt *rt, KeelFrame *frame,
                                         size_t r_cb, size_t r_arg,
                                         int32_t span_id, size_t r_out) {
    uint16_t prev_par_depth = rt->par_depth;
    rt->par_depth = (uint16_t)(prev_par_depth + 1u);
    uint8_t st = par_eval_call_above(rt, frame, r_cb, &r_arg, 1u, span_id, r_out);
    rt->par_depth = prev_par_depth;
    return st;
}

static bool par_eligible_base(const KeelRt *rt, uint32_t *out_nthreads) {
    if (!rt || rt->worker_id != 0 || rt->par_depth >= 1u) return false;
    if (rt->ctfe_budget != NULL || rt->prof != NULL) return false;
    if (rt->held_mutex_count > 0u || rt->current_task == NULL) return false;
    uint32_t nt = par_configured_threads();
    if (nt < 2u) return false;
    *out_nthreads = nt;
    return true;
}

static bool par_eligible(const KeelRt *rt, size_t list_len, uint32_t *out_nthreads) {
    if (!par_eligible_base(rt, out_nthreads)) return false;
    return list_len >= par_configured_threshold();
}

typedef struct ParMapFastScalarCtx {
    const uint64_t *in_items;
    uint64_t *out_items;
    KeelObjClosure *closure;
    KeelStepFn step_fn;
    int32_t fn_id;
    int32_t entry_pc;
    int32_t slot_count;
    int32_t param0_slot;
    int32_t caller_depth;
    int32_t span_id;
    int64_t in_tag;
    int64_t out_tag;
    size_t len;
    size_t chunk_size;
    size_t next_idx;
    size_t min_fail_idx;
    uint32_t fallback_needed;
} ParMapFastScalarCtx;

static void par_cleanup_stack_frame(KeelRt *wrt, KeelObjTask *t, KeelFrame *sf) {
    if (t != NULL) {
        while (t->top_frame != NULL && t->top_frame != sf) {
            KeelFrame *pushed = t->top_frame;
            if (pushed->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
                KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(pushed->hdr.slots[0]);
                if (m != NULL && m->hdr.kind == KEEL_OBJ_MUTEX &&
                    m->shared != NULL &&
                    keel_atomic_load_ptr(&m->shared->owner_rt) == (uintptr_t)wrt) {
                    keel_mutex_unlock_abandoned(m);
                    if (wrt != NULL && wrt->held_mutex_count > 0u) {
                        wrt->held_mutex_count--;
                    }
                }
            }
            t->top_frame = pushed->parent;
            keel_frame_free_rt(wrt, pushed);
        }
        t->top_frame = NULL;
    }
    keel_frame_free_guards(sf);
    sf->guard_count = 0;
    sf->resume_dst = -1;
    sf->unwinding_failure = NULL;
    sf->arena_mark = 0;
    sf->arena_epoch = 0;
}

static void par_map_fast_scalar_worker_fn(void *raw_ctx, uint32_t slot_idx) {
    ParMapFastScalarCtx *ctx = (ParMapFastScalarCtx *)raw_ctx;
    KeelParSlotCache *slot = &g_par_slots[slot_idx];
    KeelRt *wrt = &slot->rt;
    KeelObjTask *w_task = NULL;

    KeelFrame wf;
    memset(&wf, 0, sizeof(wf));
    KeelVal wslots[256];
    memset(wslots, 0, (size_t)ctx->slot_count * sizeof(KeelVal));
    wf.hdr.slot_count = ctx->slot_count;
    wf.hdr.slots = wslots;
    wf.kind = KEEL_FRAME_LLVM;
    wf.fn_id = ctx->fn_id;
    wf.depth = ctx->caller_depth + 1;
    wf.last_span = ctx->span_id;
    wf.step_fn = ctx->step_fn;
    KeelObjTask *t = par_worker_ensure_task(wrt, &w_task);
    t->top_frame = &wf;
    wrt->current_task = t;
    wrt->sync_stack_base = (uintptr_t)&wf;

    for (;;) {
        if (par_atomic_load_u32(&ctx->fallback_needed) != 0u) break;
        size_t fail_bound = par_atomic_load_zu(&ctx->min_fail_idx);
        if (par_atomic_load_zu(&ctx->next_idx) >= fail_bound) break;
        size_t start = par_atomic_fetch_add_zu(&ctx->next_idx, ctx->chunk_size);
        if (start >= ctx->len || start >= fail_bound) break;
        size_t stop = start + ctx->chunk_size;
        if (stop > ctx->len) stop = ctx->len;

        for (size_t idx = start; idx < stop; idx++) {
            if (idx >= par_atomic_load_zu(&ctx->min_fail_idx) ||
                par_atomic_load_u32(&ctx->fallback_needed) != 0u) break;

            wf.hdr.pc = ctx->entry_pc;
            wslots[ctx->param0_slot].tag = ctx->in_tag;
            wslots[ctx->param0_slot].payload = (int64_t)ctx->in_items[idx];

            int32_t st = ctx->step_fn(wrt, &wf);
            if (st == KEEL_STEP_DONE && !wrt->has_fatal && !t->pending_panic &&
                wf.hdr.result.tag == ctx->out_tag) {
                ctx->out_items[idx] = (uint64_t)wf.hdr.result.payload;
                continue;
            }

            /* Cold path: unwind any frames pushed above stack-allocated wf, then
             * re-evaluate this pure element through the full task/frame driver. */
            par_cleanup_stack_frame(wrt, t, &wf);
            t->pending_panic = NULL;
            wrt->has_fatal = false;
            wrt->fatal_failure = NULL;
            memset(wslots, 0, (size_t)ctx->slot_count * sizeof(KeelVal));

            t = par_worker_ensure_task(wrt, &w_task);
            wrt->current_task = t;
            KeelVal item;
            item.tag = ctx->in_tag;
            item.payload = (int64_t)ctx->in_items[idx];
            int32_t sst = keel_push_closure_call(wrt, NULL, ctx->closure, &item, 1,
                                            ctx->caller_depth + 1, ctx->span_id, -1, -1);
            wrt->current_task = NULL;

            if (sst == KEEL_STEP_PANICKED) {
                if (wrt->has_fatal) {
                    KeelObjFailure *ff = wrt->fatal_failure
                        ? wrt->fatal_failure
                        : keel_alloc_failure(wrt, "fatal error", 11, keel_no_span());
                    wrt->has_fatal = false;
                    wrt->fatal_failure = NULL;
                    keel_gc_free_task_aux(t);
                    par_slot_record(slot, idx, keel_val_obj(&ff->hdr), PAR_RES_FATAL);
                } else {
                    KeelObjFailure *pf = t->pending_panic
                        ? t->pending_panic
                        : keel_alloc_failure(wrt, "panic", 5, keel_no_span());
                    t->pending_panic = NULL;
                    keel_gc_free_task_aux(t);
                    par_slot_record(slot, idx, keel_val_obj(&pf->hdr), PAR_RES_PANIC);
                }
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }

            keel_sched_drive_task(wrt, t, false, keel_val_unit(), NULL);
            if (!t->done && !wrt->has_fatal) {
                keel_sched_run_until_done(wrt);
            }

            if (wrt->has_fatal) {
                KeelObjFailure *ff = wrt->fatal_failure
                    ? wrt->fatal_failure
                    : keel_alloc_failure(wrt, "fatal error", 11, keel_no_span());
                wrt->has_fatal = false;
                wrt->fatal_failure = NULL;
                keel_gc_free_task_aux(t);
                par_slot_record(slot, idx, keel_val_obj(&ff->hdr), PAR_RES_FATAL);
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }
            if (t->has_failure) {
                KeelObjFailure *pf = t->outcome_failure
                    ? t->outcome_failure
                    : keel_alloc_failure(wrt, "panic", 5, keel_no_span());
                keel_gc_free_task_aux(t);
                par_slot_record(slot, idx, keel_val_obj(&pf->hdr), PAR_RES_PANIC);
                par_atomic_min_zu(&ctx->min_fail_idx, idx);
                break;
            }
            if (t->outcome_val.tag != ctx->out_tag) {
                par_atomic_store_u32(&ctx->fallback_needed, 1u);
                break;
            }
            ctx->out_items[idx] = (uint64_t)t->outcome_val.payload;
            t = par_worker_ensure_task(wrt, &w_task);
            t->top_frame = &wf;
            wrt->current_task = t;
            wrt->sync_stack_base = (uintptr_t)&wf;
        }
    }

    par_cleanup_stack_frame(wrt, w_task, &wf);
    wrt->current_task = NULL;
    par_worker_finish_heap(slot, w_task);
}

#endif /* !defined(__wasi__) */

int32_t keel_rt_par_map(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t list_slot,
                        int32_t cb_slot, int32_t span_id, int32_t next_pc) {
#if !defined(__wasi__)
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    uint32_t nthreads = 0;
    if (l && l->hdr.kind == KEEL_OBJ_LIST &&
        cl && cl->hdr.kind == KEEL_OBJ_CLOSURE &&
        rt->mod && cl->fn_id >= 0 && cl->fn_id < rt->mod->fn_count &&
        (int32_t)cl->len + 1 == rt->mod->fns[cl->fn_id].param_count &&
        par_eligible_base(rt, &nthreads)) {
        size_t n = l->len;
        bool explicit_threshold = false;
        size_t threshold = par_configured_threshold_ex(&explicit_threshold);
        bool probed_item0 = false;
        size_t probe_mark = rt->temp_root_count;
        size_t r_probe_cb = 0;
        size_t r_probe_res0 = 0;
        bool want_pool = (n >= threshold);

        if (!want_pool && !explicit_threshold && n >= 3u) {
            /* Probe item 0 with par_depth incremented so small outer maps with expensive
             * items (including nested par.map) parallelize once across all cores while
             * cheap small maps stay sequential with zero thread wakeup. */
            r_probe_cb = keel_gc_root_push(rt, frame->hdr.slots[cb_slot]);
            size_t r_arg0 = keel_gc_root_push(rt, keel_list_get(l, 0u));
            r_probe_res0 = keel_gc_root_push(rt, keel_val_unit());
            int64_t t0 = par_now_ns();
            uint8_t st0 = par_eval_map_item_guarded(rt, frame, r_probe_cb, r_arg0, span_id, r_probe_res0);
            int64_t t1 = par_now_ns();

            if (st0 != PAR_RES_OK) {
                KeelObjFailure *fo = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_probe_res0]);
                keel_gc_root_pop(rt, probe_mark);
                if (st0 == PAR_RES_FATAL) {
                    if (!rt->has_fatal) {
                        rt->has_fatal = true;
                        rt->fatal_failure = fo;
                    }
                } else {
                    rt->current_task->pending_panic = fo;
                    if (fo) keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &fo->hdr);
                }
                return KEEL_STEP_PANICKED;
            }

            probed_item0 = true;
            l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
            cl = (KeelObjClosure *)keel_val_as_obj(rt->temp_roots[r_probe_cb]);
            int64_t elapsed = (t0 > 0 && t1 > t0) ? (t1 - t0) : 0;
            uint64_t rem = (uint64_t)(n - 1u);
            if (elapsed > 0 && rt->held_mutex_count == 0u &&
                (uint64_t)elapsed >= (KEEL_PAR_PROBE_MIN_REM_NS + (rem - 1u)) / rem) {
                want_pool = true;
            }
        }

        size_t start_idx = probed_item0 ? 1u : 0u;
        size_t max_w = probed_item0 ? (n - 1u) : (n / 2u);
        if (max_w < 2u) max_w = 2u;
        uint32_t req_w = (nthreads > max_w) ? (uint32_t)max_w : nthreads;
        uint32_t W = 0;
        if (want_pool && par_pool_acquire(req_w, &W)) {
            const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
            bool try_fast_scalar =
                !probed_item0 &&
                !rt->gc_stress_enabled &&
                cl->len == 0 &&
                desc->param_count == 1 &&
                desc->param_slots != NULL &&
                desc->slot_count > 0 && desc->slot_count <= 256 &&
                frame->depth + 1 <= rt->max_call_depth &&
                l->arr != NULL &&
                (l->arr->kind == KEEL_OBJ_I64_ARRAY || l->arr->kind == KEEL_OBJ_F64_ARRAY);

            if (try_fast_scalar) {
                /* Probe element 0 on slot 0 to verify synchronous unboxed scalar return
                 * (Int -> Int or Float -> Float) with zero heap allocation. */
                if (keel_rt_nursery_used(rt) > 0 || rt->remset_count > 0) {
                    keel_gc_minor(rt);
                    l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
                }
                par_slot_prepare(&g_par_slots[0], 0, rt, frame);
                KeelRt *wrt0 = &g_par_slots[0].rt;
                KeelFrame pf;
                memset(&pf, 0, sizeof(pf));
                KeelVal pslots[256];
                memset(pslots, 0, (size_t)desc->slot_count * sizeof(KeelVal));
                pf.hdr.pc = desc->entry_pc;
                pf.hdr.slot_count = desc->slot_count;
                pf.hdr.slots = pslots;
                pf.kind = KEEL_FRAME_LLVM;
                pf.fn_id = cl->fn_id;
                pf.depth = frame->depth + 1;
                pf.last_span = span_id;
                pf.step_fn = desc->step;
                int64_t in_tag = (l->arr->kind == KEEL_OBJ_I64_ARRAY) ? KEEL_VAL_INT : KEEL_VAL_FLOAT;
                const uint64_t *in_items = (l->arr->kind == KEEL_OBJ_I64_ARRAY)
                    ? (const uint64_t *)((const KeelObjI64Array *)l->arr)->items
                    : ((const KeelObjF64Array *)l->arr)->items;
                pslots[desc->param_slots[0]].tag = in_tag;
                pslots[desc->param_slots[0]].payload = (int64_t)in_items[0];
                KeelObjTask *t0 = NULL;
                t0 = par_worker_ensure_task(wrt0, &t0);
                t0->top_frame = &pf;
                wrt0->current_task = t0;
                wrt0->sync_stack_base = (uintptr_t)&pf;
                int32_t pst = desc->step(wrt0, &pf);
                par_cleanup_stack_frame(wrt0, t0, &pf);
                wrt0->current_task = NULL;
                bool probe_ok = (pst == KEEL_STEP_DONE && !wrt0->has_fatal && !t0->pending_panic &&
                                 keel_rt_nursery_used(wrt0) == 0 && wrt0->old_count <= 1 &&
                                 (pf.hdr.result.tag == KEEL_VAL_INT || pf.hdr.result.tag == KEEL_VAL_FLOAT));
                wrt0->has_fatal = false;
                wrt0->fatal_failure = NULL;
                par_worker_finish_heap(&g_par_slots[0], t0);
                par_splice_worker_heaps(rt, 1);
                par_reset_slots_post_harvest(1);
                if (probe_ok) {
                    KeelListElemKind out_kind = (pf.hdr.result.tag == KEEL_VAL_INT)
                        ? KEEL_LIST_ELEM_I64 : KEEL_LIST_ELEM_F64;
                    size_t mark = rt->temp_root_count;
                    KeelObjList *out_list = keel_alloc_list_typed(rt, n, out_kind);
                    size_t r_out = keel_gc_root_push(rt, keel_val_obj(&out_list->hdr));
                    if (keel_rt_nursery_used(rt) > 0 || rt->remset_count > 0) {
                        keel_gc_minor(rt);
                    }
                    l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
                    out_list = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_out]);
                    in_items = (l->arr->kind == KEEL_OBJ_I64_ARRAY)
                        ? (const uint64_t *)((const KeelObjI64Array *)l->arr)->items
                        : ((const KeelObjF64Array *)l->arr)->items;
                    uint64_t *out_items = (out_kind == KEEL_LIST_ELEM_I64)
                        ? (uint64_t *)((KeelObjI64Array *)out_list->arr)->items
                        : ((KeelObjF64Array *)out_list->arr)->items;
                    out_items[0] = (uint64_t)pf.hdr.result.payload;

                    for (uint32_t s = 0; s < W; s++) {
                        par_slot_prepare(&g_par_slots[s], s, rt, frame);
                    }

                    size_t chunk = n / ((size_t)W * 4u);
                    if (chunk < 8u) chunk = (n >= (size_t)W * 8u) ? 8u : 1u;
                    else if (chunk > 256u) chunk = 256u;

                    ParMapFastScalarCtx fctx = {
                        .in_items = in_items,
                        .out_items = out_items,
                        .closure = cl,
                        .step_fn = desc->step,
                        .fn_id = cl->fn_id,
                        .entry_pc = desc->entry_pc,
                        .slot_count = desc->slot_count,
                        .param0_slot = desc->param_slots[0],
                        .caller_depth = frame->depth,
                        .span_id = span_id,
                        .in_tag = in_tag,
                        .out_tag = pf.hdr.result.tag,
                        .len = n,
                        .chunk_size = chunk,
                        .next_idx = 1,
                        .min_fail_idx = n,
                        .fallback_needed = 0
                    };

                    par_pool_execute(par_map_fast_scalar_worker_fn, &fctx, W);
                    par_splice_worker_heaps(rt, W);

                    size_t best_fail_idx = n;
                    uint8_t best_fail_status = PAR_RES_OK;
                    KeelObjFailure *best_fail_obj = NULL;
                    for (uint32_t s = 0; s < W; s++) {
                        const KeelParSlotCache *sc = &g_par_slots[s];
                        for (size_t i = 0; i < sc->result_count; i++) {
                            KeelParResultItem it = sc->results[i];
                            if (it.status != PAR_RES_OK && it.index < best_fail_idx) {
                                best_fail_idx = it.index;
                                best_fail_status = it.status;
                                best_fail_obj = (KeelObjFailure *)keel_val_as_obj(sc->rt.temp_roots[it.root_slot]);
                            }
                        }
                    }

                    par_reset_slots_post_harvest(W);

                    if (best_fail_idx < n) {
                        par_pool_release();
                        keel_gc_root_pop(rt, mark);
                        if (best_fail_status == PAR_RES_FATAL) {
                            rt->has_fatal = true;
                            rt->fatal_failure = best_fail_obj;
                        } else {
                            rt->current_task->pending_panic = best_fail_obj;
                            if (best_fail_obj) {
                                keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &best_fail_obj->hdr);
                            }
                        }
                        return KEEL_STEP_PANICKED;
                    }

                    if (fctx.fallback_needed == 0u) {
                        par_pool_release();
                        out_list->len = n;
                        frame->hdr.slots[dst] = keel_val_obj(&out_list->hdr);
                        keel_gc_root_pop(rt, mark);
                        return KEEL_OK;
                    }
                    keel_gc_root_pop(rt, mark);
                    l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
                }
            }

            KeelObjList *out_list = keel_alloc_list(rt, n);
            size_t r_out = keel_gc_root_push(rt, keel_val_obj(&out_list->hdr));

            /* Pre-fork minor GC: empty parent nursery; all shared inputs are now KEEL_GC_OLD (reserved == 0) */
            if (keel_rt_nursery_used(rt) > 0u || rt->remset_count > 0u) {
                keel_gc_minor(rt);
            }
            l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
            cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
            out_list = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_out]);

            for (uint32_t s = 0; s < W; s++) {
                par_slot_prepare(&g_par_slots[s], s, rt, frame);
            }

            /* Start at 1 item so front/tail skew never clumps onto one worker,
             * then adapt chunk size per worker to a ~20-80us target (capped at
             * remaining / (W * 4) and 256) so tiny uniform maps keep low atomic
             * contention while heavy items and P+E cores auto-balance. */
            ParMapJobCtx ctx = {
                .list = l,
                .closure = cl,
                .len = n,
                .workers = W,
                .caller_depth = frame->depth,
                .span_id = span_id,
                .next_idx = start_idx,
                .min_fail_idx = n
            };

            par_pool_execute(par_map_worker_fn, &ctx, W);
            par_splice_worker_heaps(rt, W);

            if (probed_item0) {
                KeelVal v0 = rt->temp_roots[r_probe_res0];
                KeelObjValArray *ova = (KeelObjValArray *)out_list->arr;
                ova->items[0] = v0;
                keel_gc_write_barrier(rt, &ova->hdr, v0);
            }

            size_t best_fail_idx = n;
            uint8_t best_fail_status = PAR_RES_OK;
            KeelObjFailure *best_fail_obj = NULL;

            for (uint32_t s = 0; s < W; s++) {
                const KeelParSlotCache *sc = &g_par_slots[s];
                for (size_t i = 0; i < sc->result_count; i++) {
                    KeelParResultItem it = sc->results[i];
                    KeelVal v = sc->rt.temp_roots[it.root_slot];
                    if (it.status == PAR_RES_OK) {
                        KeelObjValArray *ova = (KeelObjValArray *)out_list->arr;
                        ova->items[it.index] = v;
                        keel_gc_write_barrier(rt, &ova->hdr, v);
                    } else if (it.index < best_fail_idx) {
                        best_fail_idx = it.index;
                        best_fail_status = it.status;
                        best_fail_obj = (KeelObjFailure *)keel_val_as_obj(v);
                    }
                }
            }

            par_reset_slots_post_harvest(W);
            par_pool_release();

            if (best_fail_idx < n) {
                keel_gc_root_pop(rt, probe_mark);
                if (best_fail_status == PAR_RES_FATAL) {
                    rt->has_fatal = true;
                    rt->fatal_failure = best_fail_obj;
                } else {
                    rt->current_task->pending_panic = best_fail_obj;
                    if (best_fail_obj) {
                        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &best_fail_obj->hdr);
                    }
                }
                return KEEL_STEP_PANICKED;
            }

            out_list->len = n;
            frame->hdr.slots[dst] = keel_val_obj(&out_list->hdr);
            keel_gc_root_pop(rt, probe_mark);
            return KEEL_OK;
        }
        if (probed_item0) {
            /* Item 0 already ran; finish 1..n-1 sequentially without re-evaluating index 0. */
            KeelObjList *out_list = keel_alloc_list(rt, n);
            size_t r_out = keel_gc_root_push(rt, keel_val_obj(&out_list->hdr));
            size_t r_arg = keel_gc_root_push(rt, keel_val_unit());
            KeelVal v0 = rt->temp_roots[r_probe_res0];
            KeelObjValArray *ova = (KeelObjValArray *)out_list->arr;
            ova->items[0] = v0;
            keel_gc_write_barrier(rt, &ova->hdr, v0);
            for (size_t idx = 1u; idx < n; idx++) {
                l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
                rt->temp_roots[r_arg] = keel_list_get(l, idx);
                uint8_t st = par_eval_map_item_guarded(rt, frame, r_probe_cb, r_arg, span_id, r_probe_res0);
                if (st != PAR_RES_OK) {
                    KeelObjFailure *fo = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_probe_res0]);
                    keel_gc_root_pop(rt, probe_mark);
                    if (st == PAR_RES_FATAL) {
                        if (!rt->has_fatal) {
                            rt->has_fatal = true;
                            rt->fatal_failure = fo;
                        }
                    } else {
                        rt->current_task->pending_panic = fo;
                        if (fo) keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &fo->hdr);
                    }
                    return KEEL_STEP_PANICKED;
                }
                out_list = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_out]);
                KeelVal vi = rt->temp_roots[r_probe_res0];
                ova = (KeelObjValArray *)out_list->arr;
                ova->items[idx] = vi;
                keel_gc_write_barrier(rt, &ova->hdr, vi);
            }
            out_list = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_out]);
            out_list->len = n;
            frame->hdr.slots[dst] = keel_val_obj(&out_list->hdr);
            keel_gc_root_pop(rt, probe_mark);
            return KEEL_OK;
        }
    }
#endif
    int32_t args[2] = { list_slot, cb_slot };
    return keel_rt_collection_op(rt, frame, dst, "map", args, 2, span_id, next_pc);
}

int32_t keel_rt_par_reduce(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t list_slot,
                           int32_t cb_slot, int32_t span_id, int32_t next_pc) {
#if !defined(__wasi__)
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    uint32_t nthreads = 0;
    if (l && l->hdr.kind == KEEL_OBJ_LIST && l->len <= (size_t)INT32_MAX &&
        cl && cl->hdr.kind == KEEL_OBJ_CLOSURE &&
        rt->mod && cl->fn_id >= 0 && cl->fn_id < rt->mod->fn_count &&
        (int32_t)cl->len + 2 == rt->mod->fns[cl->fn_id].param_count &&
        par_eligible(rt, l->len, &nthreads)) {
        size_t n = l->len;
        size_t max_w = n / 2u;
        if (max_w < 2u) max_w = 2u;
        uint32_t req_w = (nthreads > max_w) ? (uint32_t)max_w : nthreads;
        uint32_t W = 0;
        if (par_pool_acquire(req_w, &W)) {
            uint32_t target_leaves = W * 4u;
            if (target_leaves > KEEL_PAR_MAX_REDUCE_LEAVES) {
                target_leaves = KEEL_PAR_MAX_REDUCE_LEAVES;
            }
            uint32_t split_depth = 1u;
            while (split_depth < 6u && (1u << split_depth) < target_leaves &&
                   ((size_t)1u << (split_depth + 1u)) <= n) {
                split_depth++;
            }

            ParReduceTreeNode nodes[2u * KEEL_PAR_MAX_REDUCE_LEAVES];
            int32_t node_count = 0;
            ParReduceJobCtx ctx;
            memset(&ctx, 0, sizeof(ctx));
            int32_t root_idx = par_build_reduce_tree(nodes, &node_count,
                                                     ctx.leaves, &ctx.leaf_count,
                                                     0, (int32_t)n, 0u, split_depth);

            /* Pre-fork minor GC: empty parent nursery */
            keel_gc_minor(rt);
            l = (KeelObjList *)keel_val_as_obj(frame->hdr.slots[list_slot]);
            cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);

            for (uint32_t s = 0; s < W; s++) {
                par_slot_prepare(&g_par_slots[s], s, rt, frame);
            }

            ctx.list = l;
            ctx.closure = cl;
            ctx.caller_depth = frame->depth;
            ctx.span_id = span_id;
            ctx.next_leaf = 0;
            ctx.leaf0_failed = 0;

            par_pool_execute(par_reduce_worker_fn, &ctx, W);

            /* Pre-reserve parent temp_roots BEFORE splicing worker old_head lists */
            size_t mark = rt->temp_root_count;
            size_t r_cb = keel_gc_root_push(rt, frame->hdr.slots[cb_slot]);
            size_t r_out = keel_gc_root_push(rt, keel_val_unit());
            size_t r_leaf_base = rt->temp_root_count;
            for (size_t k = 0; k < ctx.leaf_count; k++) {
                keel_gc_root_push(rt, keel_val_unit());
            }
            uint8_t leaf_status[KEEL_PAR_MAX_REDUCE_LEAVES];
            memset(leaf_status, PAR_RES_OK, sizeof(leaf_status));

            par_splice_worker_heaps(rt, W);

            for (uint32_t s = 0; s < W; s++) {
                const KeelParSlotCache *sc = &g_par_slots[s];
                for (size_t i = 0; i < sc->result_count; i++) {
                    KeelParResultItem it = sc->results[i];
                    if (it.index < ctx.leaf_count) {
                        rt->temp_roots[r_leaf_base + it.index] = sc->rt.temp_roots[it.root_slot];
                        leaf_status[it.index] = it.status;
                    }
                }
            }

            par_reset_slots_post_harvest(W);
            par_pool_release();

            uint8_t final_st = par_eval_reduce_top_tree(rt, frame, nodes, root_idx,
                                                        r_cb, r_leaf_base, leaf_status,
                                                        span_id, r_out);
            if (final_st != PAR_RES_OK) {
                KeelObjFailure *fo = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_out]);
                keel_gc_root_pop(rt, mark);
                if (final_st == PAR_RES_FATAL) {
                    if (!rt->has_fatal) {
                        rt->has_fatal = true;
                        rt->fatal_failure = fo;
                    }
                } else {
                    rt->current_task->pending_panic = fo;
                    if (fo) {
                        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &fo->hdr);
                    }
                }
                return KEEL_STEP_PANICKED;
            }

            KeelObjVariant *sv = keel_alloc_variant1(rt, "Option", "Some", r_out);
            frame->hdr.slots[dst] = keel_val_obj(&sv->hdr);
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
    }
#endif
    size_t mark = rt->temp_root_count;
    size_t r_l = keel_gc_root_push(rt, frame->hdr.slots[list_slot]);
    size_t r_cb = keel_gc_root_push(rt, frame->hdr.slots[cb_slot]);
    int32_t st = keel_start_cont_par_reduce(rt, frame, dst, next_pc, span_id, r_l, r_cb);
    keel_gc_root_pop(rt, mark);
    return st;
}
