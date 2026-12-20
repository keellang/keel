#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"

#ifdef _WIN32
#include <windows.h>
#else
#include <time.h>
#include <unistd.h>
#endif

#define KEEL_PROF_MAX_STACK_DEPTH 64u
#define KEEL_PROF_DEEP_TAIL       15u
#define KEEL_PROF_MAX_STACKS      16384u
#define KEEL_PROF_MAX_KEY_BYTES   (4u * 1024u * 1024u)
#define KEEL_PROF_SENTINEL_DEEP   (-2)

/* ============================================================================
 * Portable Monotonic Clock (Nanoseconds, Thread-Safe & Overflow-Safe)
 * ============================================================================ */

#ifdef _WIN32
static INIT_ONCE keel_prof_qpc_once = INIT_ONCE_STATIC_INIT;
static uint64_t keel_prof_qpc_freq = 0;

static BOOL CALLBACK keel_prof_init_qpc_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    LARGE_INTEGER freq;
    if (QueryPerformanceFrequency(&freq) && freq.QuadPart > 0) {
        keel_prof_qpc_freq = (uint64_t)freq.QuadPart;
    }
    return TRUE;
}

/* Exact, overflow-safe (ticks * 1e9) / freq saturating at UINT64_MAX. */
static uint64_t keel_scale_ticks_to_ns(uint64_t ticks, uint64_t freq) {
    if (freq == 0) return 0;
    const uint64_t NS_PER_SEC = 1000000000ULL;
    uint64_t q = ticks / freq;
    uint64_t r = ticks % freq;
    if (q > UINT64_MAX / NS_PER_SEC) return UINT64_MAX;
    uint64_t sec_ns = q * NS_PER_SEC;
    uint64_t rem_ns = 0;
    if (r <= UINT64_MAX / NS_PER_SEC) {
        rem_ns = (r * NS_PER_SEC) / freq;
    } else {
        /* 64x64 -> 128-bit product (hi, lo) = r * NS_PER_SEC, then divide by freq (r < freq => quotient < NS_PER_SEC). */
        uint64_t r_lo = r & 0xFFFFFFFFULL;
        uint64_t r_hi = r >> 32;
        uint64_t p0 = r_lo * NS_PER_SEC;
        uint64_t p1 = r_hi * NS_PER_SEC;
        uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL);
        uint64_t hi = (p1 >> 32) + (mid >> 32);
        uint64_t lo = (mid << 32) | (p0 & 0xFFFFFFFFULL);
        uint64_t rem = hi;
        for (int bit = 63; bit >= 0; bit--) {
            uint64_t carry = rem >> 63;
            rem = (rem << 1) | ((lo >> bit) & 1ULL);
            rem_ns <<= 1;
            if (carry || rem >= freq) {
                rem -= freq;
                rem_ns |= 1ULL;
            }
        }
    }
    return (UINT64_MAX - sec_ns < rem_ns) ? UINT64_MAX : (sec_ns + rem_ns);
}
#endif

static uint64_t keel_prof_now_ns(void) {
#ifdef _WIN32
    InitOnceExecuteOnce(&keel_prof_qpc_once, keel_prof_init_qpc_cb, NULL, NULL);
    if (keel_prof_qpc_freq == 0) return 0;
    LARGE_INTEGER cnt;
    if (!QueryPerformanceCounter(&cnt) || cnt.QuadPart <= 0) return 0;
    return keel_scale_ticks_to_ns((uint64_t)cnt.QuadPart, keel_prof_qpc_freq);
#elif defined(__APPLE__)
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    if (ts.tv_sec < 0) return 0;
    uint64_t sec = (uint64_t)ts.tv_sec;
    uint64_t nsec = (ts.tv_nsec > 0) ? (uint64_t)ts.tv_nsec : 0ULL;
    if (sec > UINT64_MAX / 1000000000ULL) return UINT64_MAX;
    uint64_t base = sec * 1000000000ULL;
    return (UINT64_MAX - base < nsec) ? UINT64_MAX : (base + nsec);
#endif
}

/* ============================================================================
 * Symbol Name Decoder (#symbol:<len>:<comp>... -> human-readable name)
 * ============================================================================ */

typedef struct SymSlice {
    const char *ptr;
    size_t len;
} SymSlice;

void keel_format_symbol_name(const char *raw, KeelStrBuf *out) {
    if (!raw || raw[0] == '\0') {
        keel_sb_append_str(out, "<unknown>");
        return;
    }
    if (strncmp(raw, "#symbol:", 8) != 0) {
        keel_sb_append_str(out, raw);
        return;
    }
    size_t raw_len = strlen(raw);
    SymSlice stack_comps[32];
    SymSlice *comps = stack_comps;
    size_t cap = 32;
    size_t count = 0;
    size_t off = 8;
    bool ok = true;

    while (off < raw_len) {
        if (raw[off] == '.' && off + 1 < raw_len) {
            if (count == cap) {
                size_t ncap = cap * 2;
                SymSlice *nc = (SymSlice *)malloc(ncap * sizeof(SymSlice));
                if (!nc) abort();
                memcpy(nc, comps, count * sizeof(SymSlice));
                if (comps != stack_comps) free(comps);
                comps = nc;
                cap = ncap;
            }
            comps[count].ptr = raw + off + 1;
            comps[count].len = raw_len - off - 1;
            count++;
            off = raw_len;
            break;
        }
        size_t colon = off;
        while (colon < raw_len && raw[colon] != ':') colon++;
        if (colon >= raw_len || colon == off) {
            ok = false;
            break;
        }
        size_t sz = 0;
        for (size_t i = off; i < colon; i++) {
            if (raw[i] < '0' || raw[i] > '9') {
                ok = false;
                break;
            }
            size_t digit = (size_t)(raw[i] - '0');
            if (sz > (SIZE_MAX - digit) / 10u) {
                ok = false;
                break;
            }
            sz = sz * 10u + digit;
        }
        if (!ok || sz > raw_len - (colon + 1)) {
            ok = false;
            break;
        }
        if (count == cap) {
            size_t ncap = cap * 2;
            SymSlice *nc = (SymSlice *)malloc(ncap * sizeof(SymSlice));
            if (!nc) abort();
            memcpy(nc, comps, count * sizeof(SymSlice));
            if (comps != stack_comps) free(comps);
            comps = nc;
            cap = ncap;
        }
        comps[count].ptr = raw + colon + 1;
        comps[count].len = sz;
        count++;
        off = colon + 1 + sz;
    }

    if (!ok || count < 3) {
        keel_sb_append_str(out, raw);
    } else if (comps[0].len == 8 && memcmp(comps[0].ptr, "<single>", 8) == 0 &&
               comps[1].len == 5 && memcmp(comps[1].ptr, "0.0.0", 5) == 0) {
        size_t start = (count >= 4) ? 3 : 2;
        for (size_t i = start; i < count; i++) {
            if (i > start) keel_sb_append_char(out, '.');
            keel_sb_append_mem(out, comps[i].ptr, comps[i].len);
        }
    } else {
        keel_sb_append_mem(out, comps[0].ptr, comps[0].len);
        keel_sb_append_char(out, '@');
        keel_sb_append_mem(out, comps[1].ptr, comps[1].len);
        keel_sb_append_str(out, "::");
        for (size_t i = 2; i < count; i++) {
            if (i > 2) keel_sb_append_char(out, '.');
            keel_sb_append_mem(out, comps[i].ptr, comps[i].len);
        }
    }

    if (comps != stack_comps) free(comps);
}

/* ============================================================================
 * Per-Task Recursion Depth Map
 * ============================================================================ */

typedef struct ProfDepthSlot {
    int32_t fn_id; /* -1 = empty */
    uint32_t depth;
} ProfDepthSlot;

struct KeelProfDepthMap {
    ProfDepthSlot *slots;
    size_t cap;
    size_t used;
};

static uint32_t hash_i32(int32_t x) {
    uint32_t v = (uint32_t)x;
    v ^= v >> 16;
    v *= 0x7feb352dU;
    v ^= v >> 15;
    v *= 0x846ca68bU;
    v ^= v >> 16;
    return v;
}

static KeelProfDepthMap *depth_map_create(void) {
    KeelProfDepthMap *m = (KeelProfDepthMap *)calloc(1, sizeof(KeelProfDepthMap));
    if (!m) abort();
    m->cap = 16;
    m->slots = (ProfDepthSlot *)malloc(m->cap * sizeof(ProfDepthSlot));
    if (!m->slots) abort();
    for (size_t i = 0; i < m->cap; i++) {
        m->slots[i].fn_id = -1;
        m->slots[i].depth = 0;
    }
    return m;
}

void keel_prof_free_task_depths(KeelProfDepthMap *m) {
    if (!m) return;
    free(m->slots);
    free(m);
}

static void depth_map_grow(KeelProfDepthMap *m) {
    size_t new_cap = m->cap * 2;
    ProfDepthSlot *ns = (ProfDepthSlot *)malloc(new_cap * sizeof(ProfDepthSlot));
    if (!ns) abort();
    for (size_t i = 0; i < new_cap; i++) {
        ns[i].fn_id = -1;
        ns[i].depth = 0;
    }
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < m->cap; i++) {
        if (m->slots[i].fn_id >= 0) {
            size_t idx = (size_t)hash_i32(m->slots[i].fn_id) & mask;
            while (ns[idx].fn_id >= 0) idx = (idx + 1) & mask;
            ns[idx] = m->slots[i];
        }
    }
    free(m->slots);
    m->slots = ns;
    m->cap = new_cap;
}

static uint32_t depth_map_inc(KeelObjTask *task, int32_t fn_id) {
    if (!task->prof_depths) task->prof_depths = depth_map_create();
    KeelProfDepthMap *m = task->prof_depths;
    if ((m->used + 1) * 2 >= m->cap) depth_map_grow(m);
    size_t mask = m->cap - 1;
    size_t idx = (size_t)hash_i32(fn_id) & mask;
    while (m->slots[idx].fn_id >= 0) {
        if (m->slots[idx].fn_id == fn_id) {
            return ++m->slots[idx].depth;
        }
        idx = (idx + 1) & mask;
    }
    m->slots[idx].fn_id = fn_id;
    m->slots[idx].depth = 1;
    m->used++;
    return 1;
}

static uint32_t depth_map_dec(KeelObjTask *task, int32_t fn_id) {
    if (!task || !task->prof_depths) return 0;
    KeelProfDepthMap *m = task->prof_depths;
    size_t mask = m->cap - 1;
    size_t idx = (size_t)hash_i32(fn_id) & mask;
    while (m->slots[idx].fn_id >= 0) {
        if (m->slots[idx].fn_id == fn_id) {
            if (m->slots[idx].depth > 0) m->slots[idx].depth--;
            return m->slots[idx].depth;
        }
        idx = (idx + 1) & mask;
    }
    return 0;
}

/* ============================================================================
 * Profiler State, Events, and Bounded Folded-Stack Table
 * ============================================================================ */

typedef struct ProfFnStats {
    uint64_t calls;
    uint64_t self_ns;
    uint64_t total_ns;
    uint64_t alloc_objs;
    uint64_t alloc_bytes;
} ProfFnStats;

typedef enum ProfEventKind {
    PROF_EV_FN       = 0,
    PROF_EV_GC_MINOR = 1,
    PROF_EV_GC_MAJOR = 2
} ProfEventKind;

typedef struct ProfEvent {
    ProfEventKind kind;
    int32_t fn_id;
    uint32_t tid;
    uint64_t start_ns;
    uint64_t dur_ns;
    uint64_t arg0; /* fn: alloc_bytes; gc: promoted/swept objs */
    uint64_t arg1; /* fn: alloc_objs;  gc: promoted/swept bytes */
} ProfEvent;

typedef struct ProfStackSlot {
    int32_t *fn_ids; /* NULL = empty */
    uint32_t len;
    uint64_t hash;
    uint64_t self_ns;
    uint64_t alloc_bytes;
    uint64_t alloc_objs;
} ProfStackSlot;

struct KeelProfiler {
    const KeelModule *mod;
    FILE *out_file;
    bool owns_file;
    KeelProfFormat fmt;
    KeelProfMetric metric;
    uint64_t max_events;

    uint64_t start_ns;
    uint64_t stop_ns;
    bool stopped;
    uint64_t minor_gc_ns;
    uint64_t major_gc_ns;

    KeelFrame *active_frame;

    int32_t fn_count;
    ProfFnStats *fn_stats;

    ProfEvent *events;
    uint64_t event_count;
    uint64_t event_cap;
    uint64_t events_dropped;

    ProfStackSlot *stacks;
    size_t stack_cap;
    size_t stack_count;
    size_t stack_key_bytes;

    bool has_trunc;
    uint64_t trunc_self_ns;
    uint64_t trunc_alloc_bytes;
    uint64_t trunc_alloc_objs;
};

KeelProfiler *keel_prof_create(const KeelModule *mod, const char *out_path,
                               KeelProfFormat fmt, KeelProfMetric metric,
                               uint64_t max_events, char *err_buf, size_t err_cap) {
    if (!mod || !out_path || out_path[0] == '\0') {
        if (err_buf && err_cap > 0) snprintf(err_buf, err_cap, "invalid profiler output path");
        return NULL;
    }
    FILE *fp = NULL;
    bool owns = false;
    if (strcmp(out_path, "-") == 0) {
        fp = stderr;
        owns = false;
    } else if (strncmp(out_path, "fd:", 3) == 0) {
#ifdef _WIN32
        if (err_buf && err_cap > 0) {
            snprintf(err_buf, err_cap, "fd:N profile output is not supported on Windows");
        }
        return NULL;
#else
        const char *fds = out_path + 3;
        errno = 0;
        char *end = NULL;
        long fd_val = strtol(fds, &end, 10);
        if (fds[0] < '0' || fds[0] > '9' || !end || *end != '\0' ||
            errno != 0 || fd_val < 3 || fd_val > INT_MAX) {
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "invalid KEEL_RT_PROFILE fd: %s (expected fd:N with N >= 3)",
                         out_path);
            }
            return NULL;
        }
        int dup_fd = dup((int)fd_val);
        if (dup_fd < 0) {
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "cannot duplicate profile fd %ld: %s",
                         fd_val, strerror(errno));
            }
            return NULL;
        }
        fp = fdopen(dup_fd, "wb");
        if (!fp) {
            int saved = errno;
            close(dup_fd);
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "cannot open profile fd %ld: %s",
                         fd_val, strerror(saved));
            }
            return NULL;
        }
        owns = true;
#endif
    } else {
        fp = fopen(out_path, "wb");
        if (!fp) {
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "cannot open profile output '%s': %s",
                         out_path, strerror(errno));
            }
            return NULL;
        }
        owns = true;
    }

    KeelProfiler *p = (KeelProfiler *)calloc(1, sizeof(KeelProfiler));
    if (!p) abort();
    p->mod = mod;
    p->out_file = fp;
    p->owns_file = owns;
    p->fmt = fmt;
    p->metric = metric;
    p->max_events = max_events;
    p->start_ns = keel_prof_now_ns();
    p->fn_count = mod->fn_count > 0 ? mod->fn_count : 0;
    if (p->fn_count > 0) {
        p->fn_stats = (ProfFnStats *)calloc((size_t)p->fn_count, sizeof(ProfFnStats));
        if (!p->fn_stats) abort();
    }
    p->stack_cap = 256;
    p->stacks = (ProfStackSlot *)calloc(p->stack_cap, sizeof(ProfStackSlot));
    if (!p->stacks) abort();
    return p;
}

void keel_prof_destroy(KeelProfiler *p) {
    if (!p) return;
    if (p->owns_file && p->out_file) {
        fclose(p->out_file);
        p->out_file = NULL;
    }
    if (p->stacks) {
        for (size_t i = 0; i < p->stack_cap; i++) {
            free(p->stacks[i].fn_ids);
        }
        free(p->stacks);
    }
    free(p->events);
    free(p->fn_stats);
    free(p);
}

static KeelFrame *find_innermost_llvm(KeelFrame *f) {
    while (f && f->kind != KEEL_FRAME_LLVM) {
        f = f->parent;
    }
    return f;
}

static void prof_pause_active_at(KeelProfiler *p, uint64_t now) {
    KeelFrame *af = p->active_frame;
    if (!af) return;
    if (now >= af->prof_active_start) {
        af->prof_self_ns += (now - af->prof_active_start);
    }
    p->active_frame = NULL;
}

static void prof_record_event(KeelProfiler *p, ProfEvent ev) {
    if (p->fmt != KEEL_PROF_FMT_CHROME) return;
    if (p->event_count >= p->max_events) {
        p->events_dropped++;
        return;
    }
    if (p->event_count == p->event_cap) {
        uint64_t new_cap = p->event_cap ? p->event_cap * 2 : 256;
        if (new_cap > p->max_events) new_cap = p->max_events;
        ProfEvent *ne = (ProfEvent *)realloc(p->events, (size_t)new_cap * sizeof(ProfEvent));
        if (!ne) abort();
        p->events = ne;
        p->event_cap = new_cap;
    }
    p->events[p->event_count++] = ev;
}

static uint64_t hash_fn_stack(const int32_t *ids, uint32_t len) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint32_t i = 0; i < len; i++) {
        uint32_t v = (uint32_t)ids[i];
        h ^= (uint64_t)v;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static void prof_stacks_grow(KeelProfiler *p) {
    size_t new_cap = p->stack_cap * 2;
    ProfStackSlot *ns = (ProfStackSlot *)calloc(new_cap, sizeof(ProfStackSlot));
    if (!ns) abort();
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < p->stack_cap; i++) {
        if (p->stacks[i].fn_ids) {
            size_t idx = (size_t)p->stacks[i].hash & mask;
            while (ns[idx].fn_ids) idx = (idx + 1) & mask;
            ns[idx] = p->stacks[i];
        }
    }
    free(p->stacks);
    p->stacks = ns;
    p->stack_cap = new_cap;
}

static void prof_record_folded_stack(KeelProfiler *p, KeelFrame *leaf,
                                     uint64_t self_ns, uint64_t alloc_bytes, uint64_t alloc_objs) {
    if (p->fmt != KEEL_PROF_FMT_FOLDED) return;
    if (self_ns == 0 && alloc_bytes == 0 && alloc_objs == 0) return;

    int32_t rev[KEEL_PROF_MAX_STACK_DEPTH];
    uint32_t n = 0;
    bool deep = (leaf->prof_stack_depth > KEEL_PROF_MAX_STACK_DEPTH);
    uint32_t walk_limit = deep ? KEEL_PROF_DEEP_TAIL : KEEL_PROF_MAX_STACK_DEPTH;

    for (KeelFrame *cur = leaf; cur != NULL && n < walk_limit; cur = cur->parent) {
        if (cur->kind == KEEL_FRAME_LLVM && cur->fn_id >= 0 && cur->fn_id < p->fn_count) {
            rev[n++] = cur->fn_id;
        }
    }
    if (n == 0) return;

    int32_t key[KEEL_PROF_MAX_STACK_DEPTH + 1];
    uint32_t klen = 0;
    if (deep) {
        key[klen++] = KEEL_PROF_SENTINEL_DEEP;
    }
    for (uint32_t i = 0; i < n; i++) {
        key[klen++] = rev[n - 1 - i];
    }

    uint64_t h = hash_fn_stack(key, klen);
    if ((p->stack_count + 1) * 2 >= p->stack_cap) {
        prof_stacks_grow(p);
    }
    size_t mask = p->stack_cap - 1;
    size_t idx = (size_t)h & mask;
    while (p->stacks[idx].fn_ids) {
        if (p->stacks[idx].hash == h && p->stacks[idx].len == klen &&
            memcmp(p->stacks[idx].fn_ids, key, (size_t)klen * sizeof(int32_t)) == 0) {
            p->stacks[idx].self_ns += self_ns;
            p->stacks[idx].alloc_bytes += alloc_bytes;
            p->stacks[idx].alloc_objs += alloc_objs;
            return;
        }
        idx = (idx + 1) & mask;
    }

    size_t key_bytes = (size_t)klen * sizeof(int32_t);
    if (p->stack_count >= KEEL_PROF_MAX_STACKS ||
        p->stack_key_bytes + key_bytes > KEEL_PROF_MAX_KEY_BYTES) {
        p->has_trunc = true;
        p->trunc_self_ns += self_ns;
        p->trunc_alloc_bytes += alloc_bytes;
        p->trunc_alloc_objs += alloc_objs;
        return;
    }

    int32_t *copy = (int32_t *)malloc(key_bytes);
    if (!copy) abort();
    memcpy(copy, key, key_bytes);
    p->stacks[idx].fn_ids = copy;
    p->stacks[idx].len = klen;
    p->stacks[idx].hash = h;
    p->stacks[idx].self_ns = self_ns;
    p->stacks[idx].alloc_bytes = alloc_bytes;
    p->stacks[idx].alloc_objs = alloc_objs;
    p->stack_count++;
    p->stack_key_bytes += key_bytes;
}

static void prof_start_frame_at(KeelProfiler *p, KeelObjTask *task, KeelFrame *f, uint64_t now) {
    if (!f || f->kind != KEEL_FRAME_LLVM || f->fn_id < 0 || f->fn_id >= p->fn_count) return;
    if (f->prof_started) return;
    f->prof_started = 1;
    f->prof_finalized = 0;
    f->prof_enter_ns = now;
    f->prof_self_ns = 0;
    f->prof_alloc_objs = 0;
    f->prof_alloc_bytes = 0;
    p->fn_stats[f->fn_id].calls++;
    depth_map_inc(task, f->fn_id);
}

void keel_prof_task_resume(KeelRt *rt, KeelObjTask *task) {
    if (!rt || !rt->prof || !task) return;
    KeelProfiler *p = rt->prof;
    uint64_t now = keel_prof_now_ns();
    prof_pause_active_at(p, now);
    KeelFrame *f = find_innermost_llvm(task->top_frame);
    if (!f) return;
    if (!f->prof_started) {
        prof_start_frame_at(p, task, f, now);
    }
    f->prof_active_start = now;
    p->active_frame = f;
}

void keel_prof_task_pause(KeelRt *rt) {
    if (!rt || !rt->prof) return;
    uint64_t now = keel_prof_now_ns();
    prof_pause_active_at(rt->prof, now);
}

void keel_prof_frame_enter(KeelRt *rt, KeelObjTask *task, KeelFrame *callee) {
    if (!rt || !rt->prof || !task || !callee || callee->kind != KEEL_FRAME_LLVM) return;
    KeelProfiler *p = rt->prof;
    uint64_t now = keel_prof_now_ns();
    prof_pause_active_at(p, now);
    prof_start_frame_at(p, task, callee, now);
    callee->prof_active_start = now;
    p->active_frame = callee;
}

void keel_prof_frame_exit(KeelRt *rt, KeelObjTask *task, KeelFrame *frame) {
    if (!rt || !rt->prof || !frame || frame->kind != KEEL_FRAME_LLVM) return;
    KeelProfiler *p = rt->prof;
    uint64_t now = keel_prof_now_ns();
    if (p->active_frame == frame) {
        prof_pause_active_at(p, now);
    }
    if (frame->prof_started && !frame->prof_finalized &&
        frame->fn_id >= 0 && frame->fn_id < p->fn_count) {
        frame->prof_finalized = 1;
        uint64_t dur_ns = (now >= frame->prof_enter_ns) ? (now - frame->prof_enter_ns) : 0;
        ProfFnStats *st = &p->fn_stats[frame->fn_id];
        st->self_ns += frame->prof_self_ns;
        st->alloc_objs += frame->prof_alloc_objs;
        st->alloc_bytes += frame->prof_alloc_bytes;
        if (depth_map_dec(task, frame->fn_id) == 0) {
            st->total_ns += dur_ns;
        }
        prof_record_folded_stack(p, frame, frame->prof_self_ns,
                                 frame->prof_alloc_bytes, frame->prof_alloc_objs);
        ProfEvent ev;
        ev.kind = PROF_EV_FN;
        ev.fn_id = frame->fn_id;
        ev.tid = task ? task->task_id : 0;
        ev.start_ns = (frame->prof_enter_ns >= p->start_ns) ? (frame->prof_enter_ns - p->start_ns) : 0;
        ev.dur_ns = dur_ns;
        ev.arg0 = frame->prof_alloc_bytes;
        ev.arg1 = frame->prof_alloc_objs;
        prof_record_event(p, ev);
    }
    /* Resume caller frame if this exit is on the currently running task */
    if (task && rt->current_task == task && !rt->has_fatal) {
        KeelFrame *parent_llvm = find_innermost_llvm(frame->parent);
        if (parent_llvm && parent_llvm->prof_started && !parent_llvm->prof_finalized) {
            parent_llvm->prof_active_start = now;
            p->active_frame = parent_llvm;
        }
    }
}

void keel_prof_detach_frame(KeelRt *rt, KeelFrame *frame) {
    if (!rt || !rt->prof || !frame) return;
    if (rt->prof->active_frame == frame) {
        prof_pause_active_at(rt->prof, keel_prof_now_ns());
    }
}

static void finalize_task_frames(KeelRt *rt, KeelObjTask *t) {
    if (!t) return;
    for (KeelFrame *f = t->top_frame; f != NULL; f = f->parent) {
        if (f->kind == KEEL_FRAME_LLVM && f->prof_started && !f->prof_finalized) {
            keel_prof_frame_exit(rt, t, f);
        }
    }
}

void keel_prof_finalize_all(KeelRt *rt) {
    if (!rt || !rt->prof) return;
    keel_prof_task_pause(rt);
    bool saw_root = false;
    for (KeelObjTask *t = rt->active_tasks_head; t != NULL; t = t->active_next) {
        if (t == rt->root_task) saw_root = true;
        finalize_task_frames(rt, t);
    }
    if (rt->root_task && !saw_root) {
        finalize_task_frames(rt, rt->root_task);
    }
    rt->prof->active_frame = NULL;
}

uint64_t keel_prof_gc_begin(KeelRt *rt, KeelFrame **saved_active) {
    *saved_active = NULL;
    if (!rt || !rt->prof) return 0;
    KeelProfiler *p = rt->prof;
    uint64_t now = keel_prof_now_ns();
    *saved_active = p->active_frame;
    prof_pause_active_at(p, now);
    return now;
}

void keel_prof_gc_end(KeelRt *rt, KeelFrame *saved_active, bool is_major, uint64_t start_ns,
                      uint64_t metric_objs, uint64_t metric_bytes) {
    if (!rt || !rt->prof) return;
    KeelProfiler *p = rt->prof;
    uint64_t now = keel_prof_now_ns();
    uint64_t dur_ns = (now >= start_ns) ? (now - start_ns) : 0;
    if (is_major) p->major_gc_ns += dur_ns;
    else p->minor_gc_ns += dur_ns;

    ProfEvent ev;
    ev.kind = is_major ? PROF_EV_GC_MAJOR : PROF_EV_GC_MINOR;
    ev.fn_id = -1;
    ev.tid = 0;
    ev.start_ns = (start_ns >= p->start_ns) ? (start_ns - p->start_ns) : 0;
    ev.dur_ns = dur_ns;
    ev.arg0 = metric_objs;
    ev.arg1 = metric_bytes;
    prof_record_event(p, ev);

    if (saved_active && !saved_active->prof_finalized) {
        saved_active->prof_active_start = now;
        p->active_frame = saved_active;
    }
}

void keel_prof_record_alloc(KeelRt *rt, size_t bytes) {
    if (!rt || !rt->prof) return;
    KeelFrame *af = rt->prof->active_frame;
    if (!af) return;
    af->prof_alloc_objs++;
    af->prof_alloc_bytes += (uint64_t)bytes;
}

/* ============================================================================
 * Output Writers: Chrome Trace, Folded Stacks, Summary JSON
 * ============================================================================ */

static void append_profile_summary_json(const KeelRt *rt, const KeelProfiler *p,
                                        uint64_t total_ns, KeelStrBuf *sb) {
    char num[1024];
    keel_sb_append_str(sb, "{\"schema\":\"keel.profile.v1\"");
    snprintf(num, sizeof(num),
             ",\"total_ns\":%" PRIu64 ",\"minor_gc_ns\":%" PRIu64 ",\"major_gc_ns\":%" PRIu64
             ",\"events_recorded\":%" PRIu64 ",\"events_dropped\":%" PRIu64,
             total_ns, p->minor_gc_ns, p->major_gc_ns, p->event_count, p->events_dropped);
    keel_sb_append_str(sb, num);

    snprintf(num, sizeof(num),
             ",\"gc\":{\"minor_gcs\":%" PRIu64 ",\"major_gcs\":%" PRIu64
             ",\"young_allocs\":%" PRIu64 ",\"young_bytes\":%" PRIu64
             ",\"old_direct_allocs\":%" PRIu64 ",\"promoted_objs\":%" PRIu64
             ",\"promoted_bytes\":%" PRIu64 ",\"old_live_objs\":%zu,\"old_live_bytes\":%zu"
             ",\"peak_old_bytes\":%" PRIu64 ",\"peak_nursery_bytes\":%" PRIu64
             ",\"major_swept_objs\":%" PRIu64 ",\"major_swept_bytes\":%" PRIu64
             ",\"write_barriers\":%" PRIu64 "}",
             rt->gc_stats.minor_gcs, rt->gc_stats.major_gcs,
             rt->gc_stats.young_allocs, rt->gc_stats.young_bytes,
             rt->gc_stats.old_direct_allocs, rt->gc_stats.promoted_objs,
             rt->gc_stats.promoted_bytes, rt->old_count, rt->old_bytes,
             rt->gc_stats.peak_old_bytes, rt->gc_stats.peak_nursery_bytes,
             rt->gc_stats.major_swept_objs, rt->gc_stats.major_swept_bytes,
             rt->gc_stats.write_barriers);
    keel_sb_append_str(sb, num);

    keel_sb_append_str(sb, ",\"functions\":[");
    bool first = true;
    for (int32_t i = 0; i < p->fn_count; i++) {
        const ProfFnStats *fs = &p->fn_stats[i];
        if (fs->calls == 0) continue;
        if (!first) keel_sb_append_char(sb, ',');
        first = false;
        KeelStrBuf name_sb;
        keel_sb_init(&name_sb);
        keel_format_symbol_name(p->mod->fns[i].name, &name_sb);
        keel_sb_append_str(sb, "{\"name\":");
        keel_sb_append_json_str(sb, name_sb.data ? name_sb.data : "", name_sb.len);
        keel_sb_free(&name_sb);
        snprintf(num, sizeof(num),
                 ",\"fn_id\":%" PRId32 ",\"calls\":%" PRIu64
                 ",\"self_ns\":%" PRIu64 ",\"total_ns\":%" PRIu64
                 ",\"alloc_objs\":%" PRIu64 ",\"alloc_bytes\":%" PRIu64 "}",
                 i, fs->calls, fs->self_ns, fs->total_ns, fs->alloc_objs, fs->alloc_bytes);
        keel_sb_append_str(sb, num);
    }
    keel_sb_append_str(sb, "]}");
}

static void emit_chrome_trace(const KeelRt *rt, const KeelProfiler *p,
                              uint64_t total_ns, KeelStrBuf *sb) {
    char num[512];
    keel_sb_append_str(sb, "{\"traceEvents\":[");
    for (uint64_t i = 0; i < p->event_count; i++) {
        if (i > 0) keel_sb_append_char(sb, ',');
        const ProfEvent *ev = &p->events[i];
        uint64_t ts_us = ev->start_ns / 1000ULL;
        uint64_t dur_us = ev->dur_ns / 1000ULL;
        keel_sb_append_str(sb, "{\"name\":");
        if (ev->kind == PROF_EV_FN && ev->fn_id >= 0 && ev->fn_id < p->fn_count) {
            KeelStrBuf name_sb;
            keel_sb_init(&name_sb);
            keel_format_symbol_name(p->mod->fns[ev->fn_id].name, &name_sb);
            keel_sb_append_json_str(sb, name_sb.data ? name_sb.data : "", name_sb.len);
            keel_sb_free(&name_sb);
            snprintf(num, sizeof(num),
                     ",\"cat\":\"fn\",\"ph\":\"X\",\"ts\":%" PRIu64 ",\"dur\":%" PRIu64
                     ",\"pid\":1,\"tid\":%" PRIu32
                     ",\"args\":{\"fn_id\":%" PRId32 ",\"dur_ns\":%" PRIu64
                     ",\"alloc_bytes\":%" PRIu64 ",\"alloc_objs\":%" PRIu64 "}}",
                     ts_us, dur_us, ev->tid, ev->fn_id, ev->dur_ns, ev->arg0, ev->arg1);
        } else if (ev->kind == PROF_EV_GC_MINOR) {
            keel_sb_append_str(sb, "\"gc.minor\"");
            snprintf(num, sizeof(num),
                     ",\"cat\":\"gc\",\"ph\":\"X\",\"ts\":%" PRIu64 ",\"dur\":%" PRIu64
                     ",\"pid\":1,\"tid\":0,\"args\":{\"dur_ns\":%" PRIu64
                     ",\"promoted_objs\":%" PRIu64 ",\"promoted_bytes\":%" PRIu64 "}}",
                     ts_us, dur_us, ev->dur_ns, ev->arg0, ev->arg1);
        } else {
            keel_sb_append_str(sb, "\"gc.major\"");
            snprintf(num, sizeof(num),
                     ",\"cat\":\"gc\",\"ph\":\"X\",\"ts\":%" PRIu64 ",\"dur\":%" PRIu64
                     ",\"pid\":1,\"tid\":0,\"args\":{\"dur_ns\":%" PRIu64
                     ",\"swept_objs\":%" PRIu64 ",\"swept_bytes\":%" PRIu64 "}}",
                     ts_us, dur_us, ev->dur_ns, ev->arg0, ev->arg1);
        }
        keel_sb_append_str(sb, num);
    }
    keel_sb_append_str(sb, "],\"keelProfile\":");
    append_profile_summary_json(rt, p, total_ns, sb);
    keel_sb_append_str(sb, "}\n");
}

static void sb_append_folded_frame_name(KeelStrBuf *sb, const char *raw) {
    KeelStrBuf tmp;
    keel_sb_init(&tmp);
    keel_format_symbol_name(raw, &tmp);
    for (size_t i = 0; i < tmp.len; i++) {
        char c = tmp.data[i];
        if (c == ';') keel_sb_append_char(sb, ':');
        else if (c == ' ' || c == '\t' || c == '\n' || c == '\r') keel_sb_append_char(sb, '_');
        else keel_sb_append_char(sb, c);
    }
    keel_sb_free(&tmp);
}

typedef struct FoldedLine {
    char *stack;
    uint64_t weight;
} FoldedLine;

static int cmp_folded_line(const void *a, const void *b) {
    const FoldedLine *fa = (const FoldedLine *)a;
    const FoldedLine *fb = (const FoldedLine *)b;
    return strcmp(fa->stack, fb->stack);
}

static uint64_t select_metric(KeelProfMetric metric, uint64_t self_ns,
                              uint64_t alloc_bytes, uint64_t alloc_objs) {
    switch (metric) {
    case KEEL_PROF_METRIC_ALLOC_BYTES: return alloc_bytes;
    case KEEL_PROF_METRIC_ALLOC_OBJS:  return alloc_objs;
    case KEEL_PROF_METRIC_TIME:
    default:                           return self_ns;
    }
}

static char *prof_dup_cstr(const char *s) {
    size_t n = strlen(s);
    char *copy = (char *)malloc(n + 1);
    if (!copy) abort();
    memcpy(copy, s, n + 1);
    return copy;
}

static void emit_folded_stacks(const KeelProfiler *p, KeelStrBuf *sb) {
    size_t max_lines = p->stack_count + 4;
    FoldedLine *lines = (FoldedLine *)calloc(max_lines, sizeof(FoldedLine));
    if (!lines) abort();
    size_t n = 0;

    for (size_t i = 0; i < p->stack_cap; i++) {
        if (!p->stacks[i].fn_ids) continue;
        uint64_t w = select_metric(p->metric, p->stacks[i].self_ns,
                                   p->stacks[i].alloc_bytes, p->stacks[i].alloc_objs);
        if (w == 0) continue;
        KeelStrBuf sbuf;
        keel_sb_init(&sbuf);
        for (uint32_t j = 0; j < p->stacks[i].len; j++) {
            if (j > 0) keel_sb_append_char(&sbuf, ';');
            int32_t fid = p->stacks[i].fn_ids[j];
            if (fid == KEEL_PROF_SENTINEL_DEEP) {
                keel_sb_append_str(&sbuf, "<deep>");
            } else if (fid >= 0 && fid < p->fn_count) {
                sb_append_folded_frame_name(&sbuf, p->mod->fns[fid].name);
            } else {
                keel_sb_append_str(&sbuf, "<unknown>");
            }
        }
        lines[n].stack = sbuf.data ? sbuf.data : prof_dup_cstr("<unknown>");
        lines[n].weight = w;
        n++;
    }

    if (p->has_trunc) {
        uint64_t w = select_metric(p->metric, p->trunc_self_ns,
                                   p->trunc_alloc_bytes, p->trunc_alloc_objs);
        if (w > 0) {
            lines[n].stack = prof_dup_cstr("<truncated>");
            lines[n].weight = w;
            n++;
        }
    }
    if (p->metric == KEEL_PROF_METRIC_TIME) {
        if (p->minor_gc_ns > 0) {
            lines[n].stack = prof_dup_cstr("[gc.minor]");
            lines[n].weight = p->minor_gc_ns;
            n++;
        }
        if (p->major_gc_ns > 0) {
            lines[n].stack = prof_dup_cstr("[gc.major]");
            lines[n].weight = p->major_gc_ns;
            n++;
        }
    }

    if (n > 1) {
        qsort(lines, n, sizeof(FoldedLine), cmp_folded_line);
    }

    char num[64];
    for (size_t i = 0; i < n; i++) {
        keel_sb_append_str(sb, lines[i].stack);
        snprintf(num, sizeof(num), " %" PRIu64 "\n", lines[i].weight);
        keel_sb_append_str(sb, num);
        free(lines[i].stack);
    }
    free(lines);
}

void keel_prof_stop(KeelRt *rt) {
    if (!rt || !rt->prof || rt->prof->stopped) return;
    keel_prof_finalize_all(rt);
    rt->prof->stop_ns = keel_prof_now_ns();
    rt->prof->stopped = true;
}

bool keel_prof_finish(KeelRt *rt, char *err_buf, size_t err_cap) {
    if (!rt || !rt->prof) return true;
    KeelProfiler *p = rt->prof;
    if (!p->stopped) {
        keel_prof_stop(rt);
    }

    uint64_t end_ns = p->stop_ns;
    uint64_t total_ns = (end_ns >= p->start_ns) ? (end_ns - p->start_ns) : 0;

    KeelStrBuf sb;
    keel_sb_init(&sb);
    if (p->fmt == KEEL_PROF_FMT_CHROME) {
        emit_chrome_trace(rt, p, total_ns, &sb);
    } else if (p->fmt == KEEL_PROF_FMT_FOLDED) {
        emit_folded_stacks(p, &sb);
    } else {
        append_profile_summary_json(rt, p, total_ns, &sb);
        keel_sb_append_char(&sb, '\n');
    }

    bool ok = true;
    FILE *fp = p->out_file;
    if (fp && sb.len > 0) {
        if (fwrite(sb.data, 1, sb.len, fp) != sb.len) {
            ok = false;
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "failed writing profile output: %s", strerror(errno));
            }
        }
    }
    if (ok && fp && fflush(fp) != 0) {
        ok = false;
        if (err_buf && err_cap > 0) {
            snprintf(err_buf, err_cap, "failed flushing profile output: %s", strerror(errno));
        }
    }
    if (p->owns_file && fp) {
        int close_rc = fclose(fp);
        p->out_file = NULL;
        if (ok && close_rc != 0) {
            ok = false;
            if (err_buf && err_cap > 0) {
                snprintf(err_buf, err_cap, "failed closing profile output: %s", strerror(errno));
            }
        }
    }
    keel_sb_free(&sb);
    return ok;
}
