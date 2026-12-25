#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"
#include <errno.h>
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(__wasi__)
#include <pthread.h>
#include <signal.h>
#include <time.h>
#include <unistd.h>
#endif

/* ============================================================================
 * Panic & Fatal Error Helpers
 * ============================================================================ */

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

#define KEEL_BT_HEAD       64u
#define KEEL_BT_TAIL       16u
#define KEEL_BT_MAX        (KEEL_BT_HEAD + KEEL_BT_TAIL)
#define KEEL_BT_WALK_LIMIT 1024u

static const KeelFrame *bt_next_frame(const KeelRt *rt, const KeelFrame *cur, bool *used_parent_chain) {
    if (cur->parent != NULL) return cur->parent;
    if (!*used_parent_chain && rt->bt_parent_frame != NULL) {
        *used_parent_chain = true;
        return rt->bt_parent_frame;
    }
    return NULL;
}

void keel_capture_backtrace_from(KeelRt *rt, size_t fail_root, const KeelFrame *top_frame, KeelSpan top_span) {
    if (!rt || !rt->mod || !top_frame || !rt->backtrace_enabled) return;
    bool used_chain = false;
    const KeelFrame *first_llvm = top_frame;
    while (first_llvm && (first_llvm->kind != KEEL_FRAME_LLVM ||
                          first_llvm->fn_id < 0 || first_llvm->fn_id >= rt->mod->fn_count)) {
        first_llvm = bt_next_frame(rt, first_llvm, &used_chain);
    }
    if (!first_llvm) return;
    size_t total = (size_t)first_llvm->prof_stack_depth;
    if (total == 0) {
        bool count_chain = used_chain;
        for (const KeelFrame *cur = first_llvm; cur != NULL && total < KEEL_BT_WALK_LIMIT;
             cur = bt_next_frame(rt, cur, &count_chain)) {
            if (cur->kind == KEEL_FRAME_LLVM && cur->fn_id >= 0 && cur->fn_id < rt->mod->fn_count) {
                total++;
            }
        }
    }
    if (total == 0) return;

    bool include_tail = (total <= KEEL_BT_WALK_LIMIT);
    uint32_t keep = (total <= KEEL_BT_MAX)
                        ? (uint32_t)total
                        : (include_tail ? KEEL_BT_MAX : KEEL_BT_HEAD);
    uint32_t omitted = (total <= KEEL_BT_MAX) ? 0u : (uint32_t)(total - keep);
    KeelObjRawBuf *buf = keel_alloc_raw_buf(rt, (size_t)keep * sizeof(KeelBtFrame));

    /* Reload failure after GC-triggering RawBuf allocation */
    KeelObjFailure *f = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[fail_root]);
    if (!f) return;

    KeelBtFrame *out = (KeelBtFrame *)(void *)buf->data;
    size_t idx = 0;
    uint32_t pos = 0;
    size_t tail_start = (omitted > 0 && include_tail) ? (total - KEEL_BT_TAIL) : total;
    bool walk_chain = used_chain;
    for (const KeelFrame *cur = first_llvm; cur != NULL && pos < keep;
         cur = bt_next_frame(rt, cur, &walk_chain)) {
        if (cur->kind != KEEL_FRAME_LLVM || cur->fn_id < 0 || cur->fn_id >= rt->mod->fn_count) {
            continue;
        }
        bool keep_this = (omitted == 0) || (idx < KEEL_BT_HEAD) || (include_tail && idx >= tail_start);
        if (keep_this) {
            out[pos].fn_name = rt->mod->fns[cur->fn_id].name;
            if (idx == 0 && top_span.source && top_span.source[0] != '\0') {
                out[pos].at = top_span;
            } else {
                out[pos].at = keel_get_span(rt, cur->last_span);
            }
            pos++;
        }
        idx++;
        if (!include_tail && idx >= KEEL_BT_HEAD) break;
    }

    f->bt_frames = buf;
    f->bt_len = pos;
    f->bt_omitted = omitted;
    keel_gc_write_barrier_obj(rt, &f->hdr, &buf->hdr);
}

int32_t keel_raise_panic_span(KeelRt *rt, const char *msg, KeelSpan at) {
    size_t mark = rt->temp_root_count;
    KeelObjFailure *f = keel_alloc_failure(rt, msg, strlen(msg), at);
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

int32_t keel_raise_panic(KeelRt *rt, KeelFrame *frame, const char *msg, int32_t span_id) {
    int32_t sid = (span_id >= 0) ? span_id : (frame ? frame->last_span : -1);
    return keel_raise_panic_span(rt, msg, keel_get_span(rt, sid));
}

int32_t keel_raise_fatal(KeelRt *rt, const char *msg, KeelSpan at) {
    size_t mark = rt->temp_root_count;
    KeelObjFailure *f = keel_alloc_failure(rt, msg, strlen(msg), at);
    size_t r_f = keel_gc_root_push(rt, keel_val_obj(&f->hdr));
    const KeelFrame *bt_top = (rt->current_task && rt->current_task->top_frame)
                                  ? rt->current_task->top_frame
                                  : rt->bt_parent_frame;
    if (bt_top) {
        keel_capture_backtrace_from(rt, r_f, bt_top, at);
    }
    f = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_f]);
    rt->has_fatal = true;
    rt->fatal_failure = f;
    keel_gc_root_pop(rt, mark);
    return KEEL_STEP_PANICKED;
}

int32_t keel_raise_fatal_span_id(KeelRt *rt, const char *msg, int32_t span_id) {
    return keel_raise_fatal(rt, msg, keel_get_span(rt, span_id));
}

static int32_t raise_fatal_fmt2(KeelRt *rt, const char *prefix, const char *name, KeelSpan at) {
    size_t p_len = strlen(prefix);
    size_t n_len = strlen(name);
    if (p_len > SIZE_MAX - n_len - 1) abort();
    char stack_buf[256];
    char *buf = (p_len + n_len + 1 <= sizeof(stack_buf))
                    ? stack_buf
                    : (char *)malloc(p_len + n_len + 1);
    if (!buf) abort();
    memcpy(buf, prefix, p_len);
    memcpy(buf + p_len, name, n_len + 1);
    int32_t st = keel_raise_fatal(rt, buf, at);
    if (buf != stack_buf) free(buf);
    return st;
}

static char *format_owner_method(const char *owner, const char *method,
                                 char *stack_buf, size_t stack_cap) {
    size_t olen = strlen(owner);
    size_t mlen = strlen(method);
    if (olen > SIZE_MAX - mlen - 2) abort();
    size_t need = olen + 1 + mlen + 1;
    char *buf = (need <= stack_cap) ? stack_buf : (char *)malloc(need);
    if (!buf) abort();
    memcpy(buf, owner, olen);
    buf[olen] = '.';
    memcpy(buf + olen + 1, method, mlen + 1);
    return buf;
}

/* ============================================================================
 * Frame & Guard Stack Management
 * ============================================================================ */

static inline int32_t frame_pool_bucket_for(int32_t slot_count, size_t *cap_slots_out) {
    size_t sc = (slot_count > 0) ? (size_t)slot_count : 0;
    if (sc <= 32) {
        if (sc <= 8)  { *cap_slots_out = 8;  return 0; }
        if (sc <= 16) { *cap_slots_out = 16; return 1; }
        *cap_slots_out = 32;
        return 2;
    }
    if (sc <= 64)  { *cap_slots_out = 64;  return 3; }
    if (sc <= 128) { *cap_slots_out = 128; return 4; }
    if (sc <= 256) { *cap_slots_out = 256; return 5; }
    *cap_slots_out = sc;
    return -1;
}

KeelFrame *keel_frame_alloc(KeelFrameKind kind, int32_t slot_count, int32_t depth, int32_t last_span) {
    size_t sc = (slot_count > 0) ? (size_t)slot_count : 0;
    size_t hdr_bytes = (sizeof(KeelFrame) + 15u) & ~(size_t)15u;
    size_t total = hdr_bytes + sc * sizeof(KeelVal);
    KeelFrame *f = (KeelFrame *)calloc(1, total);
    if (!f) abort();
    f->hdr.slot_count = (int32_t)sc;
    f->hdr.slots = sc > 0 ? (KeelVal *)((uint8_t *)f + hdr_bytes) : NULL;
    f->hdr.result = keel_val_unit();
    f->kind = kind;
    f->fn_id = -1;
    f->depth = depth;
    f->last_span = last_span;
    f->resume_dst = -1;
    f->pool_bucket = -1;
    return f;
}

static inline void frame_free_guards(KeelFrame *f) {
    if (f->guards && f->guards != f->inline_guards) {
        free(f->guards);
    }
    f->guards = NULL;
    f->guard_cap = 0;
}

void keel_frame_free(KeelFrame *f) {
    if (!f) return;
    frame_free_guards(f);
    free(f);
}

KeelFrame *keel_frame_alloc_rt(KeelRt *rt, KeelFrameKind kind, int32_t slot_count, int32_t depth, int32_t last_span) {
    size_t sc = (slot_count > 0) ? (size_t)slot_count : 0;
    size_t cap_slots = sc;
    int32_t b = rt ? frame_pool_bucket_for(slot_count, &cap_slots) : -1;
    size_t hdr_bytes = (sizeof(KeelFrame) + 15u) & ~(size_t)15u;
    if (cap_slots > (SIZE_MAX - hdr_bytes) / sizeof(KeelVal)) abort();
    KeelFrame *f = NULL;
    if (b >= 0 && rt->frame_pool[b]) {
        f = rt->frame_pool[b];
        rt->frame_pool[b] = f->parent;
        rt->frame_pool_count[b]--;
    } else {
        size_t total = hdr_bytes + cap_slots * sizeof(KeelVal);
        f = (KeelFrame *)malloc(total);
        if (!f) abort();
    }
    if (kind == KEEL_FRAME_LLVM && (!rt || !rt->prof)) {
        /* Slim init for non-profiled LLVM frames: skip zeroing cont_* (never read
         * on KEEL_FRAME_LLVM) and prof_{enter,active,self,alloc}_* (only read when
         * rt->prof != NULL && prof_started). Always zero slots[0..sc) so
         * visit_frame_chain and stack-arena compaction never see stale/garbage vals. */
        f->hdr.pc = 0;
        f->step_fn = NULL;
        f->parent = NULL;
        f->guards = NULL;
        f->guard_count = 0;
        f->guard_cap = 0;
        f->unwinding_failure = NULL;
        f->prof_started = 0;
        f->prof_finalized = 0;
        f->prof_stack_depth = 0;
        if (sc > 0) memset((uint8_t *)f + hdr_bytes, 0, sc * sizeof(KeelVal));
    } else {
        memset(f, 0, hdr_bytes + sc * sizeof(KeelVal));
    }
    f->hdr.slot_count = (int32_t)sc;
    f->hdr.slots = sc > 0 ? (KeelVal *)((uint8_t *)f + hdr_bytes) : NULL;
    f->hdr.result = keel_val_unit();
    f->kind = kind;
    f->fn_id = -1;
    f->depth = depth;
    f->last_span = last_span;
    f->resume_dst = -1;
    f->pool_bucket = b;
    if (rt) {
        keel_stack_arena_mark_frame(rt, f, rt->stack_arena_used);
    } else {
        f->arena_mark = 0;
        f->arena_epoch = 0;
    }
    return f;
}

void keel_frame_free_rt(KeelRt *rt, KeelFrame *f) {
    if (!f) return;
    /* INV-062: a frame pop releases every scoped object allocated since its push
     * in the same task run (epoch-checked, so a foreign or pre-suspension frame
     * never rewinds below a live handle). */
    if (rt && f->arena_mark < rt->stack_arena_used) {
        keel_stack_arena_rewind(rt, f->arena_mark, f->arena_epoch);
    }
    frame_free_guards(f);
    int32_t b = f->pool_bucket;
    if (rt && b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
        f->parent = rt->frame_pool[b];
        rt->frame_pool[b] = f;
        rt->frame_pool_count[b]++;
        return;
    }
    free(f);
}

void keel_wait_pool_destroy(KeelRt *rt) {
    if (!rt) return;
    KeelWaitToken *tk = rt->wait_token_pool;
    while (tk) {
        KeelWaitToken *next = tk->pool_next;
        free(tk);
        tk = next;
    }
    rt->wait_token_pool = NULL;
    rt->wait_token_pool_count = 0;
    KeelWaitNode *wn = rt->wait_node_pool;
    while (wn) {
        KeelWaitNode *next = wn->next;
        free(wn);
        wn = next;
    }
    rt->wait_node_pool = NULL;
    rt->wait_node_pool_count = 0;
}

void keel_frame_pool_destroy(KeelRt *rt) {
    if (!rt) return;
    for (int32_t b = 0; b < 6; b++) {
        KeelFrame *cur = rt->frame_pool[b];
        while (cur) {
            KeelFrame *next = cur->parent;
            free(cur);
            cur = next;
        }
        rt->frame_pool[b] = NULL;
        rt->frame_pool_count[b] = 0;
    }
    if (rt->fast_ii_i_owned && rt->fast_ii_i_tbl) {
        free(rt->fast_ii_i_tbl);
    }
    rt->fast_ii_i_tbl = NULL;
    rt->fast_ii_i_owned = false;
}

int32_t keel_fast_closure_make_ii_i(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                    int32_t fn_id, void *fast_fn) {
    if (rt && rt->worker_id == 0 && rt->mod && fast_fn != NULL &&
        fn_id >= 0 && fn_id < rt->mod->fn_count) {
        if (!rt->fast_ii_i_tbl) {
            size_t n = (size_t)rt->mod->fn_count;
            size_t sz = keel_flex_alloc_size(sizeof(KeelFastFnTable),
                                             offsetof(KeelFastFnTable, fns),
                                             n, sizeof(void *), 0);
            KeelFastFnTable *tbl = (KeelFastFnTable *)calloc(1, sz);
            if (!tbl) abort();
            tbl->count = rt->mod->fn_count;
            rt->fast_ii_i_tbl = tbl;
            rt->fast_ii_i_owned = true;
        }
        if (rt->fast_ii_i_owned && fn_id < rt->fast_ii_i_tbl->count) {
            rt->fast_ii_i_tbl->fns[fn_id] = fast_fn;
        }
    }
    return keel_rt_closure_make(rt, frame, dst, fn_id, NULL, 0);
}

const void *keel_fast_ii_i_table(const KeelRt *rt, const KeelFrame *frame) {
    if (!rt || !frame || !rt->fast_ii_i_tbl) return NULL;
    if (rt->prof != NULL || rt->ticks_needed != 0 || rt->has_fatal) return NULL;
    if (frame->depth > rt->max_call_depth - KEEL_FAST_II_I_MAX_DEPTH) return NULL;
    return rt->fast_ii_i_tbl;
}

int32_t keel_fast_call_ok(const KeelRt *rt, const KeelFrame *frame, int32_t max_dag_depth) {
    if (!rt || !frame) return 0;
    if (rt->prof != NULL || rt->ctfe_budget != NULL) return 0;
    if (max_dag_depth < 0 || frame->depth > rt->max_call_depth - max_dag_depth) return 0;
    return 1;
}

int32_t keel_fast_minor_gc_retry(KeelRt *rt) {
    if (!rt || rt->worker_id != 0 || rt->gc_stress_enabled || rt->gc_stats_enabled ||
        rt->prof != NULL || rt->ctfe_budget != NULL || !rt->nursery_base) {
        return 0;
    }
    size_t used_before = keel_rt_nursery_used(rt);
    if (used_before == 0) return 0;
    keel_gc_minor(rt);
    size_t used_after = keel_rt_nursery_used(rt);
    return (used_after < used_before && rt->hdr.nursery_limit > rt->hdr.nursery_cur) ? 1 : 0;
}

KeelFrame *keel_fast_enter_sync(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                                int32_t slot_count, int32_t entry_pc,
                                KeelStepFn step_fn, int32_t span_id,
                                int32_t max_fast_depth) {
    if (!rt || !caller || rt->prof != NULL || rt->ctfe_budget != NULL || rt->has_fatal) return NULL;
    KeelObjTask *task = rt->current_task;
    if (!task || task->pending_panic || task->pending_cancel || caller->kind != KEEL_FRAME_LLVM) return NULL;
    int32_t call_depth = caller->depth + 1;
    uint32_t sd = rt->sync_call_depth;
    if (max_fast_depth < 0 || call_depth > rt->max_call_depth - max_fast_depth || sd >= 48u || rt->sync_stack_base == 0) return NULL;
    if ((sd & 7u) == 0u) {
        volatile uint8_t stack_probe = 0;
        uintptr_t sp = (uintptr_t)&stack_probe;
        uintptr_t stack_used = (sp > rt->sync_stack_base) ? (sp - rt->sync_stack_base) : (rt->sync_stack_base - sp);
        if (stack_used >= (192u * 1024u)) return NULL;
    }
    size_t sc = (slot_count > 0) ? (size_t)slot_count : 0;
    size_t cap_slots = sc;
    int32_t b = frame_pool_bucket_for(slot_count, &cap_slots);
    size_t hdr_bytes = (sizeof(KeelFrame) + 15u) & ~(size_t)15u;
    KeelFrame *f = NULL;
    if (b >= 0 && rt->frame_pool[b] != NULL) {
        f = rt->frame_pool[b];
        rt->frame_pool[b] = f->parent;
        rt->frame_pool_count[b]--;
    } else {
        if (cap_slots > (SIZE_MAX - hdr_bytes) / sizeof(KeelVal)) abort();
        f = (KeelFrame *)malloc(hdr_bytes + cap_slots * sizeof(KeelVal));
        if (!f) abort();
    }
    KeelVal *slots = sc > 0 ? (KeelVal *)((uint8_t *)f + hdr_bytes) : NULL;
    if (sc > 0) memset(slots, 0, sc * sizeof(KeelVal));
    f->hdr.pc = entry_pc;
    f->hdr.slot_count = (int32_t)sc;
    f->hdr.slots = slots;
    f->hdr.result = keel_val_unit();
    f->kind = KEEL_FRAME_LLVM;
    f->fn_id = fn_id;
    f->depth = call_depth;
    f->last_span = span_id;
    f->resume_dst = -1;
    f->step_fn = step_fn;
    f->parent = task->top_frame;
    f->guards = NULL;
    f->guard_count = 0;
    f->guard_cap = 0;
    f->unwinding_failure = NULL;
    f->prof_started = 0;
    f->prof_finalized = 0;
    f->prof_stack_depth = 0;
    f->pool_bucket = b;
    f->arena_mark = rt->stack_arena_used;
    f->arena_epoch = rt->stack_arena_epoch;
    if (span_id >= 0) caller->last_span = span_id;
    task->top_frame = f;
    rt->sync_call_depth = sd + 1u;
    if (rt->gc_stress_enabled && keel_rt_nursery_used(rt) > 0) {
        keel_gc_minor(rt);
    }
    return f;
}

int32_t keel_fast_exit_sync(KeelRt *rt, KeelFrame *caller, KeelFrame *callee,
                            int32_t st, int32_t resume_dst, int32_t next_pc) {
    rt->sync_call_depth--;
    if (rt->has_fatal) return KEEL_STEP_PANICKED;
    KeelObjTask *task = rt->current_task;
    if (st == KEEL_STEP_DONE && task && task->top_frame == callee &&
        !task->pending_panic && !task->pending_cancel) {
        task->top_frame = callee->parent;
        if (callee->arena_mark < rt->stack_arena_used) {
            keel_stack_arena_rewind(rt, callee->arena_mark, callee->arena_epoch);
        }
        frame_free_guards(callee);
        int32_t b = callee->pool_bucket;
        if (b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
            callee->parent = rt->frame_pool[b];
            rt->frame_pool[b] = callee;
            rt->frame_pool_count[b]++;
        } else {
            free(callee);
        }
        return KEEL_OK;
    }
    if (caller) {
        if (next_pc >= 0) caller->hdr.pc = next_pc;
        caller->resume_dst = resume_dst;
    }
    return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
}

void keel_task_push_frame(KeelObjTask *task, KeelFrame *f) {
    f->parent = task->top_frame;
    task->top_frame = f;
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

int32_t keel_push_llvm_call(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                            const KeelVal *arg_vals, int32_t argc,
                            int32_t call_depth, int32_t span_id,
                            int32_t resume_dst, int32_t next_pc) {
    if (!rt->mod || fn_id < 0 || fn_id >= rt->mod->fn_count) {
        return keel_raise_fatal_span_id(rt, "unknown function", span_id);
    }
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    int32_t limit = rt->ctfe_budget ? 64 : rt->max_call_depth;
    if (call_depth > limit) {
        if (rt->ctfe_budget) {
            return keel_raise_fatal_span_id(rt, "constant evaluation call depth budget exceeded", span_id);
        }
        return keel_raise_panic(rt, caller, "stack overflow", span_id);
    }
    if (argc != desc->param_count) {
        return raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
    }
    KeelFrame *callee = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, call_depth, span_id);
    callee->fn_id = fn_id;
    callee->step_fn = desc->step;
    callee->hdr.pc = desc->entry_pc;
    for (int32_t i = 0; i < argc; i++) {
        callee->hdr.slots[desc->param_slots[i]] = arg_vals[i];
    }
    if (caller) {
        if (span_id >= 0) caller->last_span = span_id;
        if (next_pc >= 0) caller->hdr.pc = next_pc;
        caller->resume_dst = resume_dst;
    }
    if (rt->prof) {
        bool depth_used_chain = false;
        const KeelFrame *parent_llvm = rt->current_task->top_frame;
        if (!parent_llvm && rt->bt_parent_frame) {
            depth_used_chain = true;
            parent_llvm = rt->bt_parent_frame;
        }
        while (parent_llvm && parent_llvm->kind != KEEL_FRAME_LLVM) {
            parent_llvm = bt_next_frame(rt, parent_llvm, &depth_used_chain);
        }
        callee->prof_stack_depth = parent_llvm ? (parent_llvm->prof_stack_depth + 1u) : 1u;
    }
    keel_task_push_frame(rt->current_task, callee);
    if (rt->prof) {
        keel_prof_frame_enter(rt, rt->current_task, callee);
    }
    /* Bounded synchronous direct-call fast-path: avoids scheduler round-trip & pc switch
     * while keeping callee linked on current_task->top_frame for exact GC roots & backtraces.
     * Guarded by both depth (<=48) and C stack byte budget (<192 KiB) plus no pending cancel. */
    volatile uint8_t stack_probe = 0;
    uintptr_t sp = (uintptr_t)&stack_probe;
    uintptr_t stack_used = (rt->sync_stack_base != 0)
        ? ((sp > rt->sync_stack_base) ? (sp - rt->sync_stack_base) : (rt->sync_stack_base - sp))
        : (192u * 1024u);
    if (caller != NULL && caller->kind == KEEL_FRAME_LLVM && next_pc >= 0 &&
        rt->sync_call_depth < 48u && stack_used < (192u * 1024u) &&
        !rt->has_fatal && !rt->current_task->pending_panic && !rt->current_task->pending_cancel) {
        rt->sync_call_depth++;
        int32_t st = callee->step_fn(rt, callee);
        rt->sync_call_depth--;
        if (rt->has_fatal) return KEEL_STEP_PANICKED; /* fatal aborts scheduler; callee stays linked for backtrace & rt destroy */
        KeelObjTask *task = rt->current_task;
        if (st == KEEL_STEP_DONE && task && task->top_frame == callee && !task->pending_panic && !task->pending_cancel) {
            KeelVal res = callee->hdr.result;
            if (rt->prof) {
                keel_prof_frame_exit(rt, task, callee);
                keel_prof_detach_frame(rt, callee);
            }
            task->top_frame = callee->parent;
            keel_frame_free_rt(rt, callee);
            if (resume_dst >= 0) {
                caller->hdr.slots[resume_dst] = res;
                caller->resume_dst = -1;
            }
            return KEEL_OK;
        }
        return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
    }
    return KEEL_STEP_SUSPENDED;
}

static int32_t push_closure_call(KeelRt *rt, KeelFrame *caller, KeelObjClosure *cl,
                                 const KeelVal *extra_args, int32_t extra_argc,
                                 int32_t call_depth, int32_t span_id,
                                 int32_t resume_dst, int32_t next_pc) {
    int32_t cap_n = (int32_t)cl->len;
    int32_t total = cap_n + extra_argc;
    KeelVal stack_args[32];
    KeelVal *combined = (total <= 32) ? stack_args : (KeelVal *)malloc((size_t)total * sizeof(KeelVal));
    if (!combined) abort();
    for (int32_t i = 0; i < cap_n; i++) combined[i] = cl->captures[i];
    for (int32_t i = 0; i < extra_argc; i++) combined[cap_n + i] = extra_args[i];
    int32_t st = keel_push_llvm_call(rt, caller, cl->fn_id, combined, total, call_depth, span_id, resume_dst, next_pc);
    if (combined != stack_args) free(combined);
    return st;
}

static int32_t run_cleanup_guard(KeelRt *rt, KeelFrame *frame, KeelGuard g,
                                 int32_t span_id, int32_t next_pc) {
    if (g.handler_slot == KEEL_CLEANUP_ATOMIC_FETCH_ADD) {
        if (!rt->prof && !rt->ticks_needed && !rt->has_fatal &&
            g.cleanup.tag == KEEL_VAL_OBJ && g.cleanup.payload != 0) {
            KeelObjAtomic *a = (KeelObjAtomic *)(uintptr_t)g.cleanup.payload;
            if (a->hdr.kind == KEEL_OBJ_ATOMIC && a->val.tag == KEEL_VAL_INT) {
                int64_t sum = 0;
                if (keel_int_checked_add(a->val.payload, g.fast_imm, &sum)) {
                    a->val.payload = sum;
                    return KEEL_OK;
                }
            }
        }
        return keel_push_llvm_call(rt, frame, g.handler_pc, &g.cleanup, 1,
                                   frame->depth, span_id, -1, next_pc);
    }
    if (g.handler_slot == KEEL_CLEANUP_DIRECT_0) {
        return keel_push_llvm_call(rt, frame, g.handler_pc, NULL, 0,
                                   frame->depth, span_id, -1, next_pc);
    }
    if (g.handler_slot == KEEL_CLEANUP_DIRECT_1) {
        return keel_push_llvm_call(rt, frame, g.handler_pc, &g.cleanup, 1,
                                   frame->depth, span_id, -1, next_pc);
    }
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(g.cleanup);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: expected cleanup closure", span_id);
    }
    /* Cleanup runs at SAME frame depth! */
    return push_closure_call(rt, frame, cl, NULL, 0, frame->depth, span_id, -1, next_pc);
}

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

static void task_active_add(KeelRt *rt, KeelObjTask *t) {
    if (t->in_active_list) return;
    t->active_prev = rt->active_tasks_tail;
    t->active_next = NULL;
    if (rt->active_tasks_tail) rt->active_tasks_tail->active_next = t;
    else rt->active_tasks_head = t;
    rt->active_tasks_tail = t;
    t->in_active_list = 1;
}

static void task_active_remove(KeelRt *rt, KeelObjTask *t) {
    if (!t->in_active_list) return;
    if (t->active_prev) t->active_prev->active_next = t->active_next;
    else rt->active_tasks_head = t->active_next;
    if (t->active_next) t->active_next->active_prev = t->active_prev;
    else rt->active_tasks_tail = t->active_prev;
    t->active_prev = NULL;
    t->active_next = NULL;
    t->in_active_list = 0;
}

static KeelObjScope *alloc_scope(KeelRt *rt) {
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

static KeelObjTask *task_create_rooted(KeelRt *rt, size_t scope_root) {
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
    t->task_id = rt->next_task_id++;
    t->scope = sc;
    if (sc) keel_gc_write_barrier_obj(rt, &t->hdr, &sc->hdr);
    task_active_add(rt, t);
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
    task_active_remove(rt, task);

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

static void task_schedule_launch(KeelRt *rt, KeelObjTask *task) {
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
 * Continuation Starters
 * ============================================================================ */

int32_t keel_start_cont_hash(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                             int32_t span_id, size_t val_root, int64_t init_h,
                             size_t out_hs_root, bool has_out_hs) {
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_HASH, 6, caller->depth, span_id);
    /* The HashState this continuation may allocate is released when it pops. */
    keel_stack_arena_mark_frame(rt, cf, rt->stack_arena_used);
    cf->hdr.slots[0] = rt->temp_roots[val_root];
    cf->hdr.slots[1] = keel_val_int(init_h);
    cf->hdr.slots[5] = has_out_hs ? rt->temp_roots[out_hs_root] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = 0;
    cf->cont_aux1 = has_out_hs ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_equal(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                              int32_t span_id, bool key_mode, bool negate,
                              size_t a_root, size_t b_root) {
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_EQUAL, 6, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[a_root];
    cf->hdr.slots[1] = rt->temp_roots[b_root];
    cf->hdr.slots[3] = keel_val_bool(true);
    cf->cont_state = 0;
    cf->cont_aux0 = key_mode ? 1 : 0;
    cf->cont_aux1 = negate ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_table_op(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                 int32_t span_id, const char *op,
                                 size_t recv_root, size_t key_root, size_t val_root, bool has_val) {
    /* slots: [0]=recv, [1]=key, [2]=val, [3]=hash_val, [4]=cur_entry, [5]=eq_res */
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_TABLE_OP, 6, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[recv_root];
    cf->hdr.slots[1] = rt->temp_roots[key_root];
    cf->hdr.slots[2] = has_val ? rt->temp_roots[val_root] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = has_val ? 1 : 0;
    cf->cont_op = op;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_list_iter(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                  int32_t span_id, bool collect_map,
                                  size_t recv_root, size_t cb_root) {
    /* slots: [0]=recv, [1]=cb, [2]=mapped_list, [3]=cb_result */
    size_t mark = rt->temp_root_count;
    size_t r_mapped = 0;
    if (collect_map) {
        bool frozen = false;
        KeelObjList *l = (KeelObjList *)keel_val_as_obj(keel_unwrap_contents(rt->temp_roots[recv_root], &frozen));
        KeelObjList *ml = keel_alloc_list(rt, l ? l->len : 0);
        r_mapped = keel_gc_root_push(rt, keel_val_obj(&ml->hdr));
    }
    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_LIST_ITER, 4, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[recv_root];
    cf->hdr.slots[1] = rt->temp_roots[cb_root];
    cf->hdr.slots[2] = collect_map ? rt->temp_roots[r_mapped] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = collect_map ? 1 : 0;
    cf->cont_aux1 = 0; /* current index */
    cf->cont_i64 = 0;  /* saved version */
    keel_gc_root_pop(rt, mark);
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

static int32_t push_par_reduce_node(KeelRt *rt, KeelFrame *caller, int32_t resume_dst, int32_t next_pc,
                                    int32_t span_id, size_t list_root, size_t cb_root,
                                    int32_t start, int32_t count, bool wrap_some) {
    /* slots: [0]=list, [1]=cb, [2]=left_val, [3]=right_val, [4]=combined_val */
    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_PAR_REDUCE, 5, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[list_root];
    cf->hdr.slots[1] = rt->temp_roots[cb_root];
    cf->cont_state = 0;
    cf->cont_aux0 = start;
    cf->cont_aux1 = count;
    cf->cont_i64 = wrap_some ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = resume_dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_par_reduce(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                   int32_t span_id, size_t list_root, size_t cb_root) {
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    if (!l || l->hdr.kind != KEEL_OBJ_LIST) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Par_reduce", span_id);
    }
    if (l->len == 0) {
        caller->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        return KEEL_OK;
    }
    if (l->len == 1) {
        size_t mark = rt->temp_root_count;
        size_t r_el = keel_gc_root_push(rt, keel_list_get(l, 0));
        KeelObjVariant *sv = keel_alloc_variant1(rt, "Option", "Some", r_el);
        caller->hdr.slots[dst] = keel_val_obj(&sv->hdr);
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }
    return push_par_reduce_node(rt, caller, dst, next_pc, span_id, list_root, cb_root,
                                0, (int32_t)l->len, true);
}

/* ============================================================================
 * Continuation Step Implementations
 * ============================================================================ */

static int32_t cont_finish_hash(KeelFrame *f, int64_t h) {
    if (f->cont_aux1) {
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(f->hdr.slots[5]);
        if (hs) hs->state = h;
        f->hdr.result = keel_val_unit();
    } else {
        f->hdr.result = keel_val_int(h);
    }
    return KEEL_STEP_DONE;
}

static int32_t step_cont_hash(KeelRt *rt, KeelFrame *f) {
    for (;;) {
        if (f->cont_state == 0) {
            KeelVal v = f->hdr.slots[0];
            int64_t h = f->hdr.slots[1].payload;
            int64_t sync_h = 0;
            if (keel_try_hash_sync(h, v, &sync_h, 0)) {
                return cont_finish_hash(f, sync_h);
            }
            KeelObjHdr *o = keel_val_as_obj(v);
            if (!o) return keel_raise_fatal_span_id(rt, "invalid verified IR: value has no inherent Hashable", f->last_span);

            if (o->kind == KEEL_OBJ_TUPLE || o->kind == KEEL_OBJ_LIST) {
                size_t len = (o->kind == KEEL_OBJ_TUPLE) ? ((KeelObjTuple *)o)->len : ((KeelObjList *)o)->len;
                uint8_t tag = (o->kind == KEEL_OBJ_TUPLE) ? 0x18 : 0x14;
                f->hdr.slots[1] = keel_val_int(keel_fnv_word(keel_fnv_byte(h, tag), (int64_t)len));
                f->hdr.slots[2] = keel_val_int(0);
                f->cont_state = 1;
                continue;
            }
            if (o->kind == KEEL_OBJ_VARIANT) {
                KeelObjVariant *va = (KeelObjVariant *)o;
                if (strcmp(va->owner, "Option") == 0) {
                    if (strcmp(va->tag, "None") == 0) return cont_finish_hash(f, keel_fnv_byte(h, 0x10));
                    f->hdr.slots[0] = va->items[0];
                    f->hdr.slots[1] = keel_val_int(keel_fnv_byte(h, 0x11));
                    continue;
                }
                if (strcmp(va->owner, "Result") == 0) {
                    uint8_t tb = strcmp(va->tag, "Ok") == 0 ? 0x12 : 0x13;
                    f->hdr.slots[0] = va->items[0];
                    f->hdr.slots[1] = keel_val_int(keel_fnv_byte(h, tb));
                    continue;
                }
            }
            if (o->kind == KEEL_OBJ_RECORD || o->kind == KEEL_OBJ_VARIANT) {
                const char *owner = (o->kind == KEEL_OBJ_RECORD)
                                        ? rt->mod->schemas[((KeelObjRecord *)o)->schema_id].name
                                        : ((KeelObjVariant *)o)->owner;
                char fn_stack[256];
                char *fn_name = format_owner_method(owner, "hash", fn_stack, sizeof(fn_stack));
                int32_t fn_id = keel_find_fn_by_name(rt, fn_name);
                if (fn_id < 0) {
                    int32_t st = raise_fatal_fmt2(rt, "unknown function ", fn_name, keel_get_span(rt, f->last_span));
                    if (fn_name != fn_stack) free(fn_name);
                    return st;
                }
                if (fn_name != fn_stack) free(fn_name);
                KeelObjHashState *hs = (KeelObjHashState *)keel_gc_alloc_scoped(
                    rt, KEEL_OBJ_HASH_STATE, sizeof(KeelObjHashState));
                hs->state = h;
                f->hdr.slots[4] = keel_val_obj(&hs->hdr);
                f->cont_state = 3;
                KeelVal call_args[2];
                call_args[0] = f->hdr.slots[0];
                call_args[1] = f->hdr.slots[4];
                return keel_push_llvm_call(rt, f, fn_id, call_args, 2, f->depth + 1, f->last_span, -1, -1);
            }
            if (o->kind == KEEL_OBJ_TABLE) {
                KeelObjTable *t = (KeelObjTable *)o;
                if (!t->is_map) {
                    uint64_t sum = 0;
                    for (KeelObjTableEntry *e = t->ord_head; e != NULL; e = e->ord_next) {
                        sum += (uint64_t)e->hash;
                    }
                    int64_t acc = keel_fnv_word(keel_fnv_byte(h, 0x15), (int64_t)t->len);
                    return cont_finish_hash(f, keel_fnv_word(acc, (int64_t)sum));
                }
                f->hdr.slots[2] = t->ord_head ? keel_val_obj(&t->ord_head->hdr) : keel_val_unit();
                f->hdr.slots[3] = keel_val_int(0);
                f->cont_aux0 = 0;
                f->cont_state = 2;
                continue;
            }
            return keel_raise_fatal_span_id(rt, "invalid verified IR: value has no inherent Hashable", f->last_span);
        }

        if (f->cont_state == 1) {
            KeelObjHdr *o = keel_val_as_obj(f->hdr.slots[0]);
            size_t len = (o->kind == KEEL_OBJ_TUPLE) ? ((KeelObjTuple *)o)->len : ((KeelObjList *)o)->len;
            size_t idx = (size_t)f->hdr.slots[2].payload;
            if (idx >= len) {
                return cont_finish_hash(f, f->hdr.slots[1].payload);
            }
            KeelVal elem = (o->kind == KEEL_OBJ_TUPLE)
                               ? ((KeelObjTuple *)o)->items[idx]
                               : keel_list_get((KeelObjList *)o, idx);
            f->hdr.slots[2] = keel_val_int((int64_t)(idx + 1));
            int64_t h = f->hdr.slots[1].payload;
            int64_t next_h = 0;
            if (keel_try_hash_sync(h, elem, &next_h, 0)) {
                f->hdr.slots[1] = keel_val_int(next_h);
                continue;
            }
            size_t mark = rt->temp_root_count;
            size_t r_el = keel_gc_root_push(rt, elem);
            int32_t st = keel_start_cont_hash(rt, f, 1, -1, f->last_span, r_el, h, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 2) {
            if (f->cont_aux0 == 1) {
                uint64_t sum = (uint64_t)f->hdr.slots[3].payload + (uint64_t)f->hdr.slots[4].payload;
                f->hdr.slots[3] = keel_val_int((int64_t)sum);
                f->cont_aux0 = 0;
            }
            KeelObjTableEntry *e = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[2]);
            if (!e) {
                KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
                int64_t acc = keel_fnv_word(keel_fnv_byte(f->hdr.slots[1].payload, 0x16), (int64_t)t->len);
                return cont_finish_hash(f, keel_fnv_word(acc, f->hdr.slots[3].payload));
            }
            f->hdr.slots[2] = e->ord_next ? keel_val_obj(&e->ord_next->hdr) : keel_val_unit();
            int64_t e0 = keel_fnv_word(KEEL_FNV_OFFSET, e->hash);
            int64_t eh = 0;
            if (keel_try_hash_sync(e0, e->item, &eh, 0)) {
                uint64_t sum = (uint64_t)f->hdr.slots[3].payload + (uint64_t)eh;
                f->hdr.slots[3] = keel_val_int((int64_t)sum);
                continue;
            }
            f->cont_aux0 = 1;
            size_t mark = rt->temp_root_count;
            size_t r_it = keel_gc_root_push(rt, e->item);
            int32_t st = keel_start_cont_hash(rt, f, 4, -1, f->last_span, r_it, e0, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 3) {
            KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(f->hdr.slots[4]);
            return cont_finish_hash(f, hs ? hs->state : 0);
        }
        break;
    }
    return KEEL_STEP_DONE;
}

static int32_t cont_finish_eq(KeelFrame *f, bool eq) {
    bool res = f->cont_aux1 ? !eq : eq;
    f->hdr.result = keel_val_bool(res);
    return KEEL_STEP_DONE;
}

static int32_t step_cont_equal(KeelRt *rt, KeelFrame *f) {
    bool key_mode = (f->cont_aux0 != 0);
    for (;;) {
        if (f->cont_state == 0) {
            KeelVal a = f->hdr.slots[0];
            KeelVal b = f->hdr.slots[1];
            int sync = keel_try_equal_sync(rt, key_mode, a, b, 0);
            if (sync >= 0) return cont_finish_eq(f, sync != 0);

            KeelObjHdr *oa = keel_val_as_obj(a);
            KeelObjHdr *ob = keel_val_as_obj(b);
            if (!oa || !ob || oa->kind != ob->kind) return cont_finish_eq(f, false);

            if ((oa->kind == KEEL_OBJ_RECORD || oa->kind == KEEL_OBJ_VARIANT) && key_mode) {
                const char *na = (oa->kind == KEEL_OBJ_RECORD)
                                     ? rt->mod->schemas[((KeelObjRecord *)oa)->schema_id].name
                                     : ((KeelObjVariant *)oa)->owner;
                const char *nb = (ob->kind == KEEL_OBJ_RECORD)
                                     ? rt->mod->schemas[((KeelObjRecord *)ob)->schema_id].name
                                     : ((KeelObjVariant *)ob)->owner;
                if (strcmp(na, nb) != 0) return cont_finish_eq(f, false);
                if (strcmp(na, "Option") != 0 && strcmp(na, "Result") != 0) {
                    char fn_stack[256];
                    char *fn_name = format_owner_method(na, "eq", fn_stack, sizeof(fn_stack));
                    int32_t fn_id = keel_find_fn_by_name(rt, fn_name);
                    if (fn_id < 0) {
                        int32_t st = raise_fatal_fmt2(rt, "unknown function ", fn_name, keel_get_span(rt, f->last_span));
                        if (fn_name != fn_stack) free(fn_name);
                        return st;
                    }
                    if (fn_name != fn_stack) free(fn_name);
                    f->cont_state = 4;
                    KeelVal call_args[2] = { a, b };
                    return keel_push_llvm_call(rt, f, fn_id, call_args, 2, f->depth + 1, f->last_span, 3, -1);
                }
            }

            if (oa->kind == KEEL_OBJ_TUPLE || oa->kind == KEEL_OBJ_LIST ||
                oa->kind == KEEL_OBJ_RECORD || oa->kind == KEEL_OBJ_VARIANT) {
                size_t la = 0, lb = 0;
                if (oa->kind == KEEL_OBJ_TUPLE) { la = ((KeelObjTuple *)oa)->len; lb = ((KeelObjTuple *)ob)->len; }
                else if (oa->kind == KEEL_OBJ_LIST) { la = ((KeelObjList *)oa)->len; lb = ((KeelObjList *)ob)->len; }
                else if (oa->kind == KEEL_OBJ_RECORD) {
                    KeelObjRecord *ra = (KeelObjRecord *)oa, *rb = (KeelObjRecord *)ob;
                    if (strcmp(rt->mod->schemas[ra->schema_id].name, rt->mod->schemas[rb->schema_id].name) != 0)
                        return cont_finish_eq(f, false);
                    la = ra->len; lb = rb->len;
                } else {
                    KeelObjVariant *va = (KeelObjVariant *)oa, *vb = (KeelObjVariant *)ob;
                    if (strcmp(va->owner, vb->owner) != 0 || strcmp(va->tag, vb->tag) != 0)
                        return cont_finish_eq(f, false);
                    la = va->len; lb = vb->len;
                }
                if (la != lb) return cont_finish_eq(f, false);
                f->hdr.slots[2] = keel_val_int(0);
                f->hdr.slots[3] = keel_val_bool(true);
                f->cont_state = 1;
                continue;
            }

            if (oa->kind == KEEL_OBJ_TABLE) {
                KeelObjTable *ta = (KeelObjTable *)oa;
                KeelObjTable *tb = (KeelObjTable *)ob;
                if (ta->is_map != tb->is_map || ta->len != tb->len) return cont_finish_eq(f, false);
                f->hdr.slots[2] = ta->ord_head ? keel_val_obj(&ta->ord_head->hdr) : keel_val_unit();
                f->cont_state = 2;
                continue;
            }
            return cont_finish_eq(f, false);
        }

        if (f->cont_state == 1) {
            if (f->hdr.slots[3].payload == 0) return cont_finish_eq(f, false);
            KeelObjHdr *oa = keel_val_as_obj(f->hdr.slots[0]);
            KeelObjHdr *ob = keel_val_as_obj(f->hdr.slots[1]);
            size_t len = 0;
            if (oa->kind == KEEL_OBJ_TUPLE) len = ((KeelObjTuple *)oa)->len;
            else if (oa->kind == KEEL_OBJ_LIST) len = ((KeelObjList *)oa)->len;
            else if (oa->kind == KEEL_OBJ_RECORD) len = ((KeelObjRecord *)oa)->len;
            else len = ((KeelObjVariant *)oa)->len;

            size_t idx = (size_t)f->hdr.slots[2].payload;
            if (idx >= len) return cont_finish_eq(f, true);
            KeelVal ea, eb;
            if (oa->kind == KEEL_OBJ_TUPLE) { ea = ((KeelObjTuple *)oa)->items[idx]; eb = ((KeelObjTuple *)ob)->items[idx]; }
            else if (oa->kind == KEEL_OBJ_LIST) { ea = keel_list_get((KeelObjList *)oa, idx); eb = keel_list_get((KeelObjList *)ob, idx); }
            else if (oa->kind == KEEL_OBJ_RECORD) { ea = ((KeelObjRecord *)oa)->fields[idx]; eb = ((KeelObjRecord *)ob)->fields[idx]; }
            else { ea = ((KeelObjVariant *)oa)->items[idx]; eb = ((KeelObjVariant *)ob)->items[idx]; }

            f->hdr.slots[2] = keel_val_int((int64_t)(idx + 1));
            int r = keel_try_equal_sync(rt, key_mode, ea, eb, 0);
            if (r == 0) return cont_finish_eq(f, false);
            if (r > 0) continue;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, ea);
            size_t rb = keel_gc_root_push(rt, eb);
            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, key_mode, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 2) {
            KeelObjTableEntry *ea = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[2]);
            if (!ea) return cont_finish_eq(f, true);
            KeelObjTable *tb = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[1]);
            KeelObjTableEntry *bkt = keel_table_bucket_head(tb, ea->hash);
            if (!bkt) return cont_finish_eq(f, false);
            f->hdr.slots[4] = keel_val_obj(&bkt->hdr);
            f->cont_state = 3;
            continue;
        }

        if (f->cont_state == 3) {
            KeelObjTableEntry *be = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[4]);
            if (!be) return cont_finish_eq(f, false);
            KeelObjTableEntry *ea = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[2]);
            if (be->hash != ea->hash) {
                f->hdr.slots[4] = be->bkt_next ? keel_val_obj(&be->bkt_next->hdr) : keel_val_unit();
                continue;
            }
            int kr = keel_try_equal_sync(rt, true, be->key, ea->key, 0);
            if (kr == 0) {
                f->hdr.slots[4] = be->bkt_next ? keel_val_obj(&be->bkt_next->hdr) : keel_val_unit();
                continue;
            }
            if (kr > 0) {
                f->hdr.slots[3] = keel_val_bool(true);
                f->cont_state = 5;
                continue;
            }
            f->cont_state = 5;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, be->key);
            size_t rb = keel_gc_root_push(rt, ea->key);
            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, true, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 5) {
            KeelObjTableEntry *be = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[4]);
            KeelObjTableEntry *ea = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[2]);
            if (f->hdr.slots[3].payload == 0) {
                f->hdr.slots[4] = be->bkt_next ? keel_val_obj(&be->bkt_next->hdr) : keel_val_unit();
                f->cont_state = 3;
                continue;
            }
            KeelObjTable *ta = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            if (!ta->is_map) {
                f->hdr.slots[2] = ea->ord_next ? keel_val_obj(&ea->ord_next->hdr) : keel_val_unit();
                f->cont_state = 2;
                continue;
            }
            int vr = keel_try_equal_sync(rt, key_mode, ea->item, be->item, 0);
            if (vr == 0) return cont_finish_eq(f, false);
            if (vr > 0) {
                f->hdr.slots[2] = ea->ord_next ? keel_val_obj(&ea->ord_next->hdr) : keel_val_unit();
                f->cont_state = 2;
                continue;
            }
            f->cont_state = 6;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, ea->item);
            size_t rb = keel_gc_root_push(rt, be->item);
            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, key_mode, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 6) {
            if (f->hdr.slots[3].payload == 0) return cont_finish_eq(f, false);
            KeelObjTableEntry *ea = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[2]);
            f->hdr.slots[2] = ea->ord_next ? keel_val_obj(&ea->ord_next->hdr) : keel_val_unit();
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 4) {
            if (f->hdr.slots[3].tag != KEEL_VAL_BOOL) {
                return keel_raise_fatal_span_id(rt, "invalid verified IR: Eq result", f->last_span);
            }
            return cont_finish_eq(f, f->hdr.slots[3].payload != 0);
        }
        break;
    }
    return KEEL_STEP_DONE;
}

static int32_t step_cont_table_op(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=recv, [1]=key, [2]=val, [3]=hash_int, [4]=cur_entry, [5]=eq_res */
    for (;;) {
        if (f->cont_state == 0) {
            int64_t h = 0;
            if (keel_try_hash_sync(KEEL_FNV_OFFSET, f->hdr.slots[1], &h, 0)) {
                f->hdr.slots[3] = keel_val_int(h);
                f->cont_state = 1;
                continue;
            }
            f->cont_state = 1;
            size_t mark = rt->temp_root_count;
            size_t rk = keel_gc_root_push(rt, f->hdr.slots[1]);
            int32_t st = keel_start_cont_hash(rt, f, 3, -1, f->last_span, rk, KEEL_FNV_OFFSET, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 1) {
            bool frozen = false;
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(f->hdr.slots[0], &frozen));
            int64_t h = f->hdr.slots[3].payload;
            KeelObjTableEntry *head = keel_table_bucket_head(t, h);
            f->hdr.slots[4] = head ? keel_val_obj(&head->hdr) : keel_val_unit();
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 2) {
            KeelObjTableEntry *cur = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[4]);
            if (!cur) {
                f->cont_state = 4; /* Not found */
                continue;
            }
            if (cur->hash != f->hdr.slots[3].payload) {
                f->hdr.slots[4] = cur->bkt_next ? keel_val_obj(&cur->bkt_next->hdr) : keel_val_unit();
                continue;
            }
            int eq = keel_try_equal_sync(rt, true, cur->key, f->hdr.slots[1], 0);
            if (eq == 0) {
                f->hdr.slots[4] = cur->bkt_next ? keel_val_obj(&cur->bkt_next->hdr) : keel_val_unit();
                continue;
            }
            if (eq > 0) {
                f->cont_state = 4; /* Found in slot[4] */
                continue;
            }
            f->cont_state = 3;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, cur->key);
            size_t rb = keel_gc_root_push(rt, f->hdr.slots[1]);
            int32_t st = keel_start_cont_equal(rt, f, 5, -1, f->last_span, true, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 3) {
            if (f->hdr.slots[5].payload != 0) {
                f->cont_state = 4; /* Found in slot[4] */
                continue;
            }
            KeelObjTableEntry *cur = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[4]);
            f->hdr.slots[4] = cur->bkt_next ? keel_val_obj(&cur->bkt_next->hdr) : keel_val_unit();
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 4) {
            bool frozen = false;
            KeelVal recv = f->hdr.slots[0];
            KeelVal u = keel_unwrap_contents(recv, &frozen);
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(u);
            KeelObjTableEntry *found = (KeelObjTableEntry *)keel_val_as_obj(f->hdr.slots[4]);
            int64_t h = f->hdr.slots[3].payload;
            const char *op = f->cont_op;
            bool mutated = false;

            if (t->shared && ((strcmp(op, "insert") == 0 && (t->is_map || !found)) ||
                              (strcmp(op, "remove") == 0 && found))) {
                t = keel_ops_table_detach(rt, t, &found);
                u = keel_val_obj(&t->hdr);
                f->hdr.slots[4] = found ? keel_val_obj(&found->hdr) : keel_val_unit();
            }
            if (strcmp(op, "contains") == 0) {
                f->hdr.result = keel_val_bool(found != NULL);
            } else if (strcmp(op, "get") == 0) {
                if (!found) {
                    f->hdr.result = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                } else {
                    size_t mark = rt->temp_root_count;
                    size_t r_it = keel_gc_root_push(rt, found->item);
                    f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_it)->hdr);
                    keel_gc_root_pop(rt, mark);
                }
            } else if (strcmp(op, "insert") == 0) {
                if (!t->is_map) {
                    bool fresh = (found == NULL);
                    if (fresh) {
                        size_t mark = rt->temp_root_count;
                        size_t r_t = keel_gc_root_push(rt, u);
                        size_t r_k = keel_gc_root_push(rt, f->hdr.slots[1]);
                        size_t r_u = keel_gc_root_push(rt, keel_val_unit());
                        keel_table_add_entry_rooted(rt, r_t, h, r_k, r_u);
                        keel_gc_root_pop(rt, mark);
                        mutated = true;
                    }
                    f->hdr.result = keel_val_bool(fresh);
                } else {
                    size_t mark = rt->temp_root_count;
                    if (found) {
                        size_t r_old = keel_gc_root_push(rt, found->item);
                        KeelVal nv = f->hdr.slots[2];
                        found->item = nv;
                        keel_gc_write_barrier(rt, &found->hdr, nv);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_old)->hdr);
                    } else {
                        size_t r_t = keel_gc_root_push(rt, u);
                        size_t r_k = keel_gc_root_push(rt, f->hdr.slots[1]);
                        size_t r_v = keel_gc_root_push(rt, f->hdr.slots[2]);
                        keel_table_add_entry_rooted(rt, r_t, h, r_k, r_v);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                    }
                    keel_gc_root_pop(rt, mark);
                    mutated = true;
                }
            } else if (strcmp(op, "remove") == 0) {
                bool is_map = (t->is_map != 0);
                if (!found) {
                    f->hdr.result = is_map
                        ? keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr)
                        : keel_val_bool(false);
                } else {
                    KeelVal old_it = found->item;
                    keel_table_remove_entry(rt, t, found);
                    mutated = true;
                    if (!is_map) {
                        f->hdr.result = keel_val_bool(true);
                    } else {
                        size_t mark = rt->temp_root_count;
                        size_t r_it = keel_gc_root_push(rt, old_it);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_it)->hdr);
                        keel_gc_root_pop(rt, mark);
                    }
                }
            }
            if (mutated) {
                KeelObjHdr *ro = keel_val_as_obj(f->hdr.slots[0]);
                if (ro && ro->kind == KEEL_OBJ_MUTABLE) ((KeelObjMutable *)ro)->version++;
            }
            return KEEL_STEP_DONE;
        }
        break;
    }
    return KEEL_STEP_DONE;
}

static int32_t step_cont_list_iter(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=recv, [1]=cb, [2]=mapped_list, [3]=cb_result */
    bool collect_map = (f->cont_aux0 != 0);
    if (f->cont_state == 1) {
        KeelObjHdr *ro = keel_val_as_obj(f->hdr.slots[0]);
        if (ro && ro->kind == KEEL_OBJ_MUTABLE && ((KeelObjMutable *)ro)->version != f->cont_i64) {
            return keel_raise_panic(rt, f, "collection modified during iteration", f->last_span);
        }
        if (collect_map) {
            size_t mark = rt->temp_root_count;
            size_t r_ml = keel_gc_root_push(rt, f->hdr.slots[2]);
            size_t r_v = keel_gc_root_push(rt, f->hdr.slots[3]);
            keel_list_push_rooted(rt, r_ml, r_v);
            keel_gc_root_pop(rt, mark);
        }
        f->cont_aux1++;
    }

    bool frozen = false;
    KeelVal recv = f->hdr.slots[0];
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(keel_unwrap_contents(recv, &frozen));
    if (frozen || !l || l->hdr.kind != KEEL_OBJ_LIST) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: list iter", f->last_span);
    }
    size_t idx = (size_t)f->cont_aux1;
    if (idx >= l->len) {
        f->hdr.result = collect_map ? f->hdr.slots[2] : keel_val_unit();
        return KEEL_STEP_DONE;
    }

    KeelObjHdr *ro = keel_val_as_obj(recv);
    f->cont_i64 = (ro && ro->kind == KEEL_OBJ_MUTABLE) ? ((KeelObjMutable *)ro)->version : 0;
    f->cont_state = 1;
    KeelVal item = keel_list_get(l, idx);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(f->hdr.slots[1]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: expected closure", f->last_span);
    }
    return push_closure_call(rt, f, cl, &item, 1, f->depth + 1, f->last_span, 3, -1);
}

static int32_t step_cont_par_reduce(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=list, [1]=cb, [2]=left, [3]=right, [4]=combined */
    int32_t start = f->cont_aux0;
    int32_t count = f->cont_aux1;
    bool wrap_some = (f->cont_i64 != 0);

    if (f->cont_state == 0) {
        KeelObjList *l = (KeelObjList *)keel_val_as_obj(f->hdr.slots[0]);
        if (count == 1) {
            KeelVal res = keel_list_get(l, (size_t)start);
            if (wrap_some) {
                size_t mark = rt->temp_root_count;
                size_t r = keel_gc_root_push(rt, res);
                f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r)->hdr);
                keel_gc_root_pop(rt, mark);
            } else {
                f->hdr.result = res;
            }
            return KEEL_STEP_DONE;
        }
        int32_t half = count / 2;
        f->cont_state = 1;
        size_t mark = rt->temp_root_count;
        size_t rl = keel_gc_root_push(rt, f->hdr.slots[0]);
        size_t rc = keel_gc_root_push(rt, f->hdr.slots[1]);
        int32_t st = push_par_reduce_node(rt, f, 2, -1, f->last_span, rl, rc, start, half, false);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (f->cont_state == 1) {
        int32_t half = count / 2;
        f->cont_state = 2;
        size_t mark = rt->temp_root_count;
        size_t rl = keel_gc_root_push(rt, f->hdr.slots[0]);
        size_t rc = keel_gc_root_push(rt, f->hdr.slots[1]);
        int32_t st = push_par_reduce_node(rt, f, 3, -1, f->last_span, rl, rc, start + half, count - half, false);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (f->cont_state == 2) {
        f->cont_state = 3;
        KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(f->hdr.slots[1]);
        KeelVal args[2] = { f->hdr.slots[2], f->hdr.slots[3] };
        return push_closure_call(rt, f, cl, args, 2, f->depth + 1, f->last_span, 4, -1);
    }

    /* state 3: combined result in slot[4] */
    if (wrap_some) {
        size_t mark = rt->temp_root_count;
        size_t r = keel_gc_root_push(rt, f->hdr.slots[4]);
        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r)->hdr);
        keel_gc_root_pop(rt, mark);
    } else {
        f->hdr.result = f->hdr.slots[4];
    }
    return KEEL_STEP_DONE;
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

static int32_t cont_step(KeelRt *rt, KeelFrame *f) {
    switch (f->kind) {
    case KEEL_FRAME_CONT_HASH:       return step_cont_hash(rt, f);
    case KEEL_FRAME_CONT_EQUAL:      return step_cont_equal(rt, f);
    case KEEL_FRAME_CONT_TABLE_OP:   return step_cont_table_op(rt, f);
    case KEEL_FRAME_CONT_LIST_ITER:  return step_cont_list_iter(rt, f);
    case KEEL_FRAME_CONT_PAR_REDUCE: return step_cont_par_reduce(rt, f);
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
static bool cont_on_panic(KeelRt *rt, KeelObjTask *task, KeelFrame *f, size_t r_cur_fail) {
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

static void drive_task(KeelRt *rt, KeelObjTask *task, bool has_resume,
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
                cont_on_panic(rt, task, f, r_cur_fail);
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
            int32_t st = run_cleanup_guard(rt, f, g, f->last_span, -1);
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
        int32_t st = (f->kind == KEEL_FRAME_LLVM) ? f->step_fn(rt, f) : cont_step(rt, f);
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

static void run_scheduler_until_done(KeelRt *rt) {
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
                drive_task(rt, act.task, resume, act.resume_val, NULL);
            }
        } else if (act.kind == KEEL_ACT_INTERRUPT) {
            if (!act.task->done) {
                drive_task(rt, act.task, false, keel_val_unit(), act.cancel_err);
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
        return raise_fatal_fmt2(rt, "missing constant ", cname, keel_get_span(rt, span_id));
    }
    if (rt->const_states[const_idx] == KEEL_CONST_ACTIVE) {
        return raise_fatal_fmt2(rt, "cyclic constant ", cname, keel_get_span(rt, span_id));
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
    int32_t st = push_closure_call(rt, frame, cl, extra, extra_n, frame->depth + 1, span_id, dst, next_pc);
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
    char *target = format_owner_method(ev->owner, method_name, target_stack, sizeof(target_stack));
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
    return run_cleanup_guard(rt, frame, g, span_id, next_pc);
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
        uint32_t guard_epoch = rt->stack_arena_epoch;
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
                        frame_free_guards(callee);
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
                        frame_free_guards(callee);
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
            : push_closure_call(rt, cf, cl, &gv, 1, frame->depth + 1, span_id, 1, -1);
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
    KeelObjTask *child = task_create_rooted(rt, r_sc);
    /* Reload closure after potential GC */
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    if ((int32_t)cl->len != desc->param_count) {
        keel_gc_root_pop(rt, mark);
        return raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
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
    task_schedule_launch(rt, child);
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
    KeelObjScope *new_sc = alloc_scope(rt);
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
    int32_t st = push_closure_call(rt, sf, cl, extra_n ? &sc_arg : NULL, extra_n,
                                   frame->depth + 1, span_id, 2, -1);
    keel_gc_root_pop(rt, mark);
    if (st == KEEL_STEP_PANICKED) {
        /* If pushing the body call itself failed (e.g. stack overflow), let drive_task deliver panic to sf */
        return KEEL_STEP_PANICKED;
    }
    return st;
}

/* ============================================================================
 * Disentangled Multi-Core Fork-Join Engine (par.map / par.reduce)
 * ============================================================================ */

#if !defined(__wasi__)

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
        char *end = NULL;
        unsigned long parsed = strtoul(env, &end, 10);
        if (end && *end == '\0' && parsed >= 1ul) {
            if (parsed > KEEL_MAX_PAR_WORKERS) return KEEL_MAX_PAR_WORKERS;
            return (uint32_t)parsed;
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
        task_active_add(wrt, t);
        *cached_task = t;
    }
    KeelObjTask *t = *cached_task;
    t->done = 0;
    t->has_failure = 0;
    t->joined = 0;
    t->launched = 1;
    t->scope = NULL;
    t->outcome_val = keel_val_unit();
    t->outcome_failure = NULL;
    t->pending_cancel = NULL;
    t->resume_val = keel_val_unit();
    t->pending_panic = NULL;
    t->top_frame = NULL;
    task_active_add(wrt, t);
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
        task_active_remove(wrt, w_task);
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
            int32_t st = push_closure_call(wrt, NULL, ctx->closure, &item, 1,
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

            drive_task(wrt, t, false, keel_val_unit(), NULL);
            if (!t->done && !wrt->has_fatal) {
                run_scheduler_until_done(wrt);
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

        drive_task(wrt, t, false, keel_val_unit(), NULL);
        if (!t->done && !wrt->has_fatal) {
            run_scheduler_until_done(wrt);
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
                cont_on_panic(rt, task, f, r_cur_fail);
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
                f->hdr.pc = g.handler_pc;
                f->hdr.slots[g.handler_slot] = keel_val_obj(&f->unwinding_failure->hdr);
                f->unwinding_failure = NULL;
                continue;
            }
            int32_t gst = run_cleanup_guard(rt, f, g, f->last_span, -1);
            if (gst == KEEL_STEP_PANICKED) {
                if (rt->has_fatal) break;
                rt->temp_roots[r_cur_fail] = task->pending_panic
                    ? keel_val_obj(&task->pending_panic->hdr) : keel_val_unit();
                task->pending_panic = NULL;
            }
            continue;
        }

        rt->step_yielded = false;
        int32_t st = (f->kind == KEEL_FRAME_LLVM) ? f->step_fn(rt, f) : cont_step(rt, f);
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
        } else if (st == KEEL_STEP_PANICKED) {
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
            while (t->top_frame != NULL && t->top_frame != &wf) {
                KeelFrame *pushed = t->top_frame;
                t->top_frame = pushed->parent;
                keel_frame_free_rt(wrt, pushed);
            }
            t->top_frame = NULL;
            t->pending_panic = NULL;
            wrt->has_fatal = false;
            wrt->fatal_failure = NULL;
            memset(wslots, 0, (size_t)ctx->slot_count * sizeof(KeelVal));

            t = par_worker_ensure_task(wrt, &w_task);
            wrt->current_task = t;
            KeelVal item;
            item.tag = ctx->in_tag;
            item.payload = (int64_t)ctx->in_items[idx];
            int32_t sst = push_closure_call(wrt, NULL, ctx->closure, &item, 1,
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

            drive_task(wrt, t, false, keel_val_unit(), NULL);
            if (!t->done && !wrt->has_fatal) {
                run_scheduler_until_done(wrt);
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

    if (w_task != NULL) {
        while (w_task->top_frame != NULL && w_task->top_frame != &wf) {
            KeelFrame *pushed = w_task->top_frame;
            w_task->top_frame = pushed->parent;
            keel_frame_free_rt(wrt, pushed);
        }
        w_task->top_frame = NULL;
    }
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
                while (t0->top_frame != NULL && t0->top_frame != &pf) {
                    KeelFrame *pushed = t0->top_frame;
                    t0->top_frame = pushed->parent;
                    keel_frame_free_rt(wrt0, pushed);
                }
                t0->top_frame = NULL;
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

/* ============================================================================
 * Program Execution & CLI Main Entrypoint
 * ============================================================================ */

static bool run_single_fn_with_args(KeelRt *rt, int32_t fn_id, bool wrap_root_scope,
                                    bool allow_args, int user_argc, char **user_argv,
                                    KeelVal *out_val, KeelObjFailure **out_fail) {
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    bool pass_args = (wrap_root_scope && allow_args && desc->param_count == 1);
    if (desc->param_count != 0 && !pass_args) {
        raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_no_span());
        *out_fail = rt->fatal_failure;
        return false;
    }

    size_t mark = rt->temp_root_count;
    size_t r_args = 0;
    if (pass_args) {
        KeelObjList *arg_list = keel_alloc_list(rt, user_argc > 0 ? (size_t)user_argc : 0);
        r_args = keel_gc_root_push(rt, keel_val_obj(&arg_list->hdr));
        for (int i = 0; i < user_argc; i++) {
            const char *s = user_argv[i] ? user_argv[i] : "";
            KeelObjString *str = keel_alloc_string(rt, s, strlen(s));
            size_t r_s = keel_gc_root_push(rt, keel_val_obj(&str->hdr));
            keel_list_push_rooted(rt, r_args, r_s);
            keel_gc_root_pop(rt, r_s);
        }
    }

    KeelObjScope *root_sc = alloc_scope(rt);
    size_t r_sc = keel_gc_root_push(rt, keel_val_obj(&root_sc->hdr));
    KeelObjTask *root = task_create_rooted(rt, r_sc);
    rt->root_task = root;

    if (wrap_root_scope) {
        KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, 0, -1);
        sf->hdr.slots[0] = keel_val_unit();
        sf->hdr.slots[1] = rt->temp_roots[r_sc];
        sf->cont_state = 0;
        sf->resume_dst = 2;
        keel_task_push_frame(root, sf);
    }

    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, -1);
    entry_f->fn_id = fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    if (pass_args) {
        entry_f->hdr.slots[desc->param_slots[0]] = rt->temp_roots[r_args];
    }
    keel_task_push_frame(root, entry_f);

    task_schedule_launch(rt, root);
    keel_gc_root_pop(rt, mark);

    run_scheduler_until_done(rt);

    if (rt->has_fatal) {
        *out_fail = rt->fatal_failure;
        rt->root_task = NULL;
        return false;
    }
    if (root->has_failure) {
        *out_fail = root->outcome_failure;
        rt->root_task = NULL;
        return false;
    }
    *out_val = root->outcome_val;
    rt->root_task = NULL;
    return true;
}

static bool run_single_fn(KeelRt *rt, int32_t fn_id, bool wrap_root_scope,
                          KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_single_fn_with_args(rt, fn_id, wrap_root_scope, false, 0, NULL, out_val, out_fail);
}

bool keel_sched_init_consts(KeelRt *rt, KeelObjFailure **out_fail) {
    /* 1. CTFE constant initialization in declaration order */
    for (int32_t i = 0; i < rt->const_count; i++) {
        if (rt->const_states[i] == KEEL_CONST_DONE) continue;
        int32_t budget = 10000;
        rt->ctfe_budget = &budget;
        keel_rt_sync_ticks_needed(rt);
        rt->const_states[i] = KEEL_CONST_ACTIVE;

        KeelVal cval = keel_val_unit();
        KeelObjFailure *cfail = NULL;
        bool ok = run_single_fn(rt, rt->mod->consts[i].fn_id, false, &cval, &cfail);
        rt->ctfe_budget = NULL;
        keel_rt_sync_ticks_needed(rt);

        if (!ok) {
            rt->const_states[i] = KEEL_CONST_UNINIT;
            if (rt->has_fatal) {
                *out_fail = rt->fatal_failure;
            } else {
                /* Wrap normal CTFE panic as E_CTFE: "constant <name> panicked: <primary>" */
                const char *cname = rt->mod->consts[i].name;
                KeelSpan at = cfail ? cfail->at : keel_no_span();
                size_t mark = rt->temp_root_count;
                size_t r_cf = keel_gc_root_push(rt, cfail ? keel_val_obj(&cfail->hdr) : keel_val_unit());
                KeelStrBuf sb;
                keel_sb_init(&sb);
                keel_sb_append_str(&sb, "constant ");
                keel_sb_append_str(&sb, cname);
                keel_sb_append_str(&sb, " panicked: ");
                cfail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cf]);
                if (cfail && cfail->primary) {
                    keel_sb_append_mem(&sb, cfail->primary->data, cfail->primary->len);
                }
                KeelObjFailure *wrapped = keel_alloc_failure(rt, sb.data, sb.len, at);
                keel_sb_free(&sb);
                /* Reload cfail after keel_alloc_failure may have triggered minor GC */
                cfail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cf]);
                if (cfail && cfail->bt_frames && cfail->bt_len > 0) {
                    wrapped->bt_frames = cfail->bt_frames;
                    wrapped->bt_len = cfail->bt_len;
                    wrapped->bt_omitted = cfail->bt_omitted;
                    keel_gc_write_barrier_obj(rt, &wrapped->hdr, &wrapped->bt_frames->hdr);
                }
                keel_gc_root_pop(rt, mark);
                rt->has_fatal = true;
                rt->fatal_failure = wrapped;
                *out_fail = wrapped;
            }
            return false;
        }
        rt->consts[i] = cval;
        rt->const_states[i] = KEEL_CONST_DONE;
    }
    return true;
}

bool keel_sched_call_fn_vals(KeelRt *rt, int32_t fn_id, size_t arg_root_base, int32_t argc,
                             KeelVal *out_val, KeelObjFailure **out_fail) {
    if (!rt || !rt->mod || fn_id < 0 || fn_id >= rt->mod->fn_count) {
        if (out_fail) *out_fail = NULL;
        return false;
    }
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    if (argc < 0 || argc != desc->param_count) {
        raise_fatal_fmt2(rt, "arity mismatch calling ", desc->name ? desc->name : "<fn>",
                         keel_no_span());
        if (out_fail) *out_fail = rt->fatal_failure;
        return false;
    }
    if ((size_t)argc > rt->temp_root_count || arg_root_base > rt->temp_root_count - (size_t)argc) {
        raise_fatal_fmt2(rt, "invalid argument root slice for ", desc->name ? desc->name : "<fn>",
                         keel_no_span());
        if (out_fail) *out_fail = rt->fatal_failure;
        return false;
    }

    size_t mark = rt->temp_root_count;
    KeelObjScope *root_sc = alloc_scope(rt);
    size_t r_sc = keel_gc_root_push(rt, keel_val_obj(&root_sc->hdr));
    KeelObjTask *root = task_create_rooted(rt, r_sc);
    rt->root_task = root;

    KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, 0, -1);
    sf->hdr.slots[0] = keel_val_unit();
    sf->hdr.slots[1] = rt->temp_roots[r_sc];
    sf->cont_state = 0;
    sf->resume_dst = 2;
    keel_task_push_frame(root, sf);

    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, -1);
    entry_f->fn_id = fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    /* Read arguments via rt->temp_roots[arg_root_base + i] AFTER all allocations/pushes
     * so temp_roots reallocation and minor GCs cannot invalidate argument pointers. */
    for (int32_t i = 0; i < argc; i++) {
        entry_f->hdr.slots[desc->param_slots[i]] = rt->temp_roots[arg_root_base + (size_t)i];
    }
    keel_task_push_frame(root, entry_f);

    task_schedule_launch(rt, root);
    keel_gc_root_pop(rt, mark);

    run_scheduler_until_done(rt);

    if (rt->has_fatal) {
        if (out_fail) *out_fail = rt->fatal_failure;
        rt->root_task = NULL;
        return false;
    }
    if (root->has_failure) {
        if (out_fail) *out_fail = root->outcome_failure;
        rt->root_task = NULL;
        return false;
    }
    if (out_val) *out_val = root->outcome_val;
    rt->root_task = NULL;
    return true;
}

void keel_sched_reset_call_state(KeelRt *rt) {
    if (!rt) return;
    if (rt->ready_buf && rt->ready_len > 0) {
        for (size_t i = 0; i < rt->ready_len; i++) {
            size_t idx = (rt->ready_head + i) % rt->ready_cap;
            if (rt->ready_buf[idx].token) {
                keel_token_unlink_waiter(rt->ready_buf[idx].token);
                keel_token_release(rt->ready_buf[idx].token);
                rt->ready_buf[idx].token = NULL;
            }
        }
    }
    rt->ready_head = 0;
    rt->ready_len = 0;

    KeelObjTask *t = rt->active_tasks_head;
    while (t) {
        KeelObjTask *next = t->active_next;
        t->active_prev = NULL;
        t->active_next = NULL;
        t->in_active_list = 0;
        while (t->top_frame) {
            KeelFrame *tf = t->top_frame;
            if (tf->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
                keel_mutex_unlock_abandoned((KeelObjMutex *)keel_val_as_obj(tf->hdr.slots[0]));
            }
            t->top_frame = tf->parent;
            keel_frame_free_rt(rt, tf);
        }
        keel_gc_free_task_aux(t);
        t = next;
    }
    rt->active_tasks_head = NULL;
    rt->active_tasks_tail = NULL;
    keel_reactor_reset_call_state(rt);
    rt->root_task = NULL;
    rt->current_task = NULL;
    rt->sync_call_depth = 0;
    rt->sync_stack_base = 0;
    rt->step_yielded = false;
    rt->held_mutex_count = 0;
    rt->bt_parent_frame = NULL;
    rt->has_fatal = false;
    rt->fatal_failure = NULL;
    rt->ctfe_budget = NULL;
    keel_rt_sync_ticks_needed(rt);
    rt->trace_count = 0;
    rt->temp_root_count = 0;
    keel_stack_arena_release(rt, 0);
    rt->stack_arena_epoch++;
    for (size_t i = 0; i < rt->output_count; i++) {
        free(rt->outputs[i].data);
    }
    rt->output_count = 0;
}

void keel_sched_format_failure(const KeelRt *rt, const KeelObjFailure *fail, KeelStrBuf *out) {
    char num[128];
    keel_sb_append_str(out, "E_PANIC: ");
    if (fail && fail->primary && fail->primary->len > 0) {
        keel_sb_append_mem(out, fail->primary->data, fail->primary->len);
    } else if (!fail || !fail->primary) {
        keel_sb_append_str(out, "panic");
    }
    if (fail && fail->at.source && fail->at.source[0] != '\0') {
        keel_sb_append_str(out, "\n  at ");
        keel_sb_append_str(out, fail->at.source);
        snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32, fail->at.line, fail->at.col);
        keel_sb_append_str(out, num);
    }
    if (fail && fail->bt_frames && fail->bt_len > 0 && (!rt || rt->backtrace_enabled)) {
        const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
        keel_sb_append_str(out, "\nstack backtrace:");
        for (uint32_t i = 0; i < fail->bt_len; i++) {
            uint32_t display_idx = i;
            if (fail->bt_omitted > 0 && i == KEEL_BT_HEAD) {
                snprintf(num, sizeof(num), "\n  ... (%" PRIu32 " frames omitted) ...", fail->bt_omitted);
                keel_sb_append_str(out, num);
            }
            if (fail->bt_omitted > 0 && i >= KEEL_BT_HEAD) {
                display_idx = i + fail->bt_omitted;
            }
            snprintf(num, sizeof(num), "\n  #%" PRIu32 " ", display_idx);
            keel_sb_append_str(out, num);
            keel_format_symbol_name(frames[i].fn_name, out);
            if (frames[i].at.source && frames[i].at.source[0] != '\0') {
                keel_sb_append_str(out, " (");
                keel_sb_append_str(out, frames[i].at.source);
                snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32 ")", frames[i].at.line, frames[i].at.col);
                keel_sb_append_str(out, num);
            }
        }
        if (fail->bt_omitted > 0 && fail->bt_len == KEEL_BT_HEAD) {
            snprintf(num, sizeof(num), "\n  ... (%" PRIu32 " frames omitted) ...", fail->bt_omitted);
            keel_sb_append_str(out, num);
        }
    }
    if (fail && fail->sup_len > 0) {
        const KeelSpan *spans = fail->sup_spans
            ? (const KeelSpan *)(const void *)fail->sup_spans->data
            : NULL;
        for (size_t i = 0; i < fail->sup_len; i++) {
            KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
            keel_sb_append_str(out, "\nsuppressed: ");
            if (sm && sm->len > 0) {
                keel_sb_append_mem(out, sm->data, sm->len);
            }
            if (spans && spans[i].source && spans[i].source[0] != '\0') {
                keel_sb_append_str(out, "\n  at ");
                keel_sb_append_str(out, spans[i].source);
                snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32, spans[i].line, spans[i].col);
                keel_sb_append_str(out, num);
            }
        }
    }
}

static bool run_entry_internal(KeelRt *rt, const char *entry_name, bool allow_args,
                               int user_argc, char **user_argv,
                               KeelVal *out_val, KeelObjFailure **out_fail) {
    if (!keel_sched_init_consts(rt, out_fail)) {
        return false;
    }

    /* 2. Entry function lookup & execution */
    int32_t entry_id = keel_find_fn_by_name(rt, entry_name);
    if (entry_id < 0) {
        raise_fatal_fmt2(rt, "unknown function ", entry_name, keel_no_span());
        *out_fail = rt->fatal_failure;
        return false;
    }
    return run_single_fn_with_args(rt, entry_id, true, allow_args, user_argc, user_argv, out_val, out_fail);
}

bool keel_rt_run_entry_args(KeelRt *rt, const char *entry_name, int user_argc, char **user_argv,
                            KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_entry_internal(rt, entry_name, true, user_argc, user_argv, out_val, out_fail);
}

bool keel_rt_run_entry(KeelRt *rt, const char *entry_name, KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_entry_internal(rt, entry_name, false, 0, NULL, out_val, out_fail);
}

static void sb_append_span_json(KeelStrBuf *sb, KeelSpan sp) {
    char num[96];
    keel_sb_append_str(sb, "{\"source\":");
    const char *src = sp.source ? sp.source : "";
    keel_sb_append_json_str(sb, src, strlen(src));
    snprintf(num, sizeof(num), ",\"start\":%" PRId32 ",\"stop\":%" PRId32
                               ",\"line\":%" PRId32 ",\"col\":%" PRId32 "}",
             sp.start, sp.stop, sp.line, sp.col);
    keel_sb_append_str(sb, num);
}

static void emit_json_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail) {
    KeelStrBuf sb;
    keel_sb_init(&sb);
    bool json_backtrace = rt->json_backtrace;

    if (ok) {
        KeelStrBuf val_sb;
        keel_sb_init(&val_sb);
        keel_sb_show_value(rt, &val_sb, val);
        keel_sb_append_str(&sb, "{\"status\":\"ok\",\"value\":");
        keel_sb_append_json_str(&sb, val_sb.data ? val_sb.data : "", val_sb.len);
        keel_sb_free(&val_sb);
    } else {
        keel_sb_append_str(&sb, "{\"status\":\"panic\",\"failure\":{\"primary\":");
        if (fail && fail->primary) {
            keel_sb_append_json_str(&sb, fail->primary->data, fail->primary->len);
        } else {
            keel_sb_append_str(&sb, "\"panic\"");
        }
        keel_sb_append_str(&sb, ",\"at\":");
        sb_append_span_json(&sb, fail ? fail->at : keel_no_span());
        keel_sb_append_str(&sb, ",\"suppressed\":[");
        if (fail && fail->sup_len > 0) {
            const KeelSpan *spans = (const KeelSpan *)(const void *)fail->sup_spans->data;
            for (size_t i = 0; i < fail->sup_len; i++) {
                if (i > 0) keel_sb_append_char(&sb, ',');
                KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
                keel_sb_append_char(&sb, '[');
                keel_sb_append_json_str(&sb, sm->data, sm->len);
                keel_sb_append_char(&sb, ',');
                sb_append_span_json(&sb, spans[i]);
                keel_sb_append_char(&sb, ']');
            }
        }
        keel_sb_append_char(&sb, ']');
        if (json_backtrace && fail && fail->bt_frames && fail->bt_len > 0) {
            const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
            char num[96];
            keel_sb_append_str(&sb, ",\"backtrace\":[");
            for (uint32_t i = 0; i < fail->bt_len; i++) {
                if (i > 0) keel_sb_append_char(&sb, ',');
                KeelStrBuf fn_sb;
                keel_sb_init(&fn_sb);
                keel_format_symbol_name(frames[i].fn_name, &fn_sb);
                const char *source = frames[i].at.source ? frames[i].at.source : "";
                keel_sb_append_str(&sb, "{\"fn\":");
                keel_sb_append_json_str(&sb, fn_sb.data ? fn_sb.data : "", fn_sb.len);
                keel_sb_free(&fn_sb);
                keel_sb_append_str(&sb, ",\"source\":");
                keel_sb_append_json_str(&sb, source, strlen(source));
                snprintf(num, sizeof(num), ",\"line\":%" PRId32 ",\"col\":%" PRId32 "}",
                         frames[i].at.line, frames[i].at.col);
                keel_sb_append_str(&sb, num);
            }
            keel_sb_append_str(&sb, "],\"bt_omitted\":");
            snprintf(num, sizeof(num), "%" PRIu32, fail->bt_omitted);
            keel_sb_append_str(&sb, num);
        }
        keel_sb_append_char(&sb, '}');
    }

    keel_sb_append_str(&sb, ",\"trace\":[");
    for (size_t i = 0; i < rt->trace_count; i++) {
        if (i > 0) keel_sb_append_char(&sb, ',');
        KeelObjString *ts = (KeelObjString *)keel_val_as_obj(rt->traces[i]);
        keel_sb_append_json_str(&sb, ts->data, ts->len);
    }
    keel_sb_append_str(&sb, "],\"output\":[");
    for (size_t i = 0; i < rt->output_count; i++) {
        if (i > 0) keel_sb_append_char(&sb, ',');
        keel_sb_append_str(&sb, rt->outputs[i].is_stderr ? "[\"stderr\"," : "[\"stdout\",");
        if (rt->outputs[i].is_binary) {
            keel_sb_append_json_latin1(&sb, rt->outputs[i].data, rt->outputs[i].len);
        } else {
            keel_sb_append_json_str(&sb, rt->outputs[i].data, rt->outputs[i].len);
        }
        keel_sb_append_char(&sb, ']');
    }
    keel_sb_append_str(&sb, "],\"dbg\":[]}\n");

    fwrite(sb.data, 1, sb.len, stdout);
    fflush(stdout);
    keel_sb_free(&sb);
}

void keel_emit_text_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail,
                           FILE *out, FILE *err) {
    if (ok) {
        KeelStrBuf val_sb, tr_sb;
        keel_sb_init(&val_sb);
        keel_sb_init(&tr_sb);
        keel_sb_show_value(rt, &val_sb, val);
        for (size_t i = 0; i < rt->trace_count; i++) {
            if (i > 0) keel_sb_append_str(&tr_sb, ", ");
            KeelObjString *ts = (KeelObjString *)keel_val_as_obj(rt->traces[i]);
            keel_sb_append_ocaml_escaped(&tr_sb, (const uint8_t *)ts->data, ts->len);
        }
        fputs("value: ", out);
        if (val_sb.data && val_sb.len > 0) fwrite(val_sb.data, 1, val_sb.len, out);
        fputs("\ntrace: [", out);
        if (tr_sb.data && tr_sb.len > 0) fwrite(tr_sb.data, 1, tr_sb.len, out);
        fputs("]\n", out);
        fflush(out);
        keel_sb_free(&val_sb);
        keel_sb_free(&tr_sb);
    } else {
        fputs("E_PANIC: ", err);
        if (fail && fail->primary) {
            if (fail->primary->len > 0) {
                fwrite(fail->primary->data, 1, fail->primary->len, err);
            }
        } else {
            fputs("panic", err);
        }
        fputc('\n', err);
        if (fail && fail->at.source && fail->at.source[0] != '\0') {
            fprintf(err, "  at %s:%" PRId32 ":%" PRId32 "\n",
                    fail->at.source, fail->at.line, fail->at.col);
        }
        if (fail && fail->bt_frames && fail->bt_len > 0 && (!rt || rt->backtrace_enabled)) {
            const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
            fputs("stack backtrace:\n", err);
            for (uint32_t i = 0; i < fail->bt_len; i++) {
                uint32_t display_idx = i;
                if (fail->bt_omitted > 0 && i == KEEL_BT_HEAD) {
                    fprintf(err, "  ... (%" PRIu32 " frames omitted) ...\n", fail->bt_omitted);
                }
                if (fail->bt_omitted > 0 && i >= KEEL_BT_HEAD) {
                    display_idx = i + fail->bt_omitted;
                }
                KeelStrBuf fn_sb;
                keel_sb_init(&fn_sb);
                keel_format_symbol_name(frames[i].fn_name, &fn_sb);
                fprintf(err, "  #%" PRIu32 " ", display_idx);
                if (fn_sb.data && fn_sb.len > 0) fwrite(fn_sb.data, 1, fn_sb.len, err);
                keel_sb_free(&fn_sb);
                if (frames[i].at.source && frames[i].at.source[0] != '\0') {
                    fprintf(err, " (%s:%" PRId32 ":%" PRId32 ")\n",
                            frames[i].at.source, frames[i].at.line, frames[i].at.col);
                } else {
                    fputc('\n', err);
                }
            }
            if (fail->bt_omitted > 0 && fail->bt_len == KEEL_BT_HEAD) {
                fprintf(err, "  ... (%" PRIu32 " frames omitted) ...\n", fail->bt_omitted);
            }
        }
        if (fail && fail->sup_len > 0) {
            const KeelSpan *spans = fail->sup_spans
                ? (const KeelSpan *)(const void *)fail->sup_spans->data
                : NULL;
            for (size_t i = 0; i < fail->sup_len; i++) {
                KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
                fputs("suppressed: ", err);
                if (sm && sm->len > 0) {
                    fwrite(sm->data, 1, sm->len, err);
                }
                fputc('\n', err);
                if (spans && spans[i].source && spans[i].source[0] != '\0') {
                    fprintf(err, "  at %s:%" PRId32 ":%" PRId32 "\n",
                            spans[i].source, spans[i].line, spans[i].col);
                }
            }
        }
        fflush(err);
    }
}

static void emit_text_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail) {
    keel_emit_text_output(rt, ok, val, fail, stdout, stderr);
}

static bool parse_env_bool(const char *name, bool *out) {
    const char *v = getenv(name);
    if (!v || v[0] == '\0' || strcmp(v, "0") == 0) {
        *out = false;
        return true;
    }
    if (strcmp(v, "1") == 0) {
        *out = true;
        return true;
    }
    fprintf(stderr, "invalid %s: %s (expected 0 or 1)\n", name, v);
    return false;
}

static bool parse_env_bool_default(const char *name, bool default_val, bool *out) {
    const char *v = getenv(name);
    if (!v || v[0] == '\0') {
        *out = default_val;
        return true;
    }
    if (strcmp(v, "0") == 0) {
        *out = false;
        return true;
    }
    if (strcmp(v, "1") == 0) {
        *out = true;
        return true;
    }
    fprintf(stderr, "invalid %s: %s (expected 0 or 1)\n", name, v);
    return false;
}

static bool has_suffix_cstr(const char *s, const char *suf) {
    size_t sl = strlen(s);
    size_t fl = strlen(suf);
    return sl >= fl && memcmp(s + (sl - fl), suf, fl) == 0;
}

int keel_rt_main_cli(const KeelModule *mod, const char *default_entry, int32_t cli_ret_kind,
                     int argc, char **argv) {
#if !defined(_WIN32) && !defined(__wasi__)
    signal(SIGPIPE, SIG_IGN);
#endif
    if (!mod || mod->abi_version != KEEL_NATIVE_ABI_VERSION) {
        fprintf(stderr, "keel native runtime: incompatible ABI version\n");
        return 2;
    }

    bool json_mode = false;
    bool gc_stats = false;
    bool backtrace_enabled = true;
    bool json_backtrace = false;
    if (!parse_env_bool("KEEL_RT_JSON", &json_mode)) return 2;
    if (!parse_env_bool("KEEL_RT_GC_STATS", &gc_stats)) return 2;
    if (!parse_env_bool_default("KEEL_RT_BACKTRACE", true, &backtrace_enabled)) return 2;
    if (!parse_env_bool_default("KEEL_RT_JSON_BACKTRACE", false, &json_backtrace)) return 2;

    const char *profile_path = getenv("KEEL_RT_PROFILE");
    bool profile_enabled = (profile_path != NULL && profile_path[0] != '\0');
    KeelProfFormat profile_fmt = KEEL_PROF_FMT_CHROME;
    KeelProfMetric profile_metric = KEEL_PROF_METRIC_TIME;
    uint64_t profile_max_events = 100000ULL;

    if (profile_enabled) {
        if (strcmp(profile_path, "-") == 0) {
            if (gc_stats) {
                fprintf(stderr, "cannot combine KEEL_RT_PROFILE=- with KEEL_RT_GC_STATS=1 on stderr\n");
                return 2;
            }
            if (!json_mode) {
                fprintf(stderr, "KEEL_RT_PROFILE=- requires KEEL_RT_JSON=1 (use a file path or fd:N to isolate profile output from stderr diagnostics)\n");
                return 2;
            }
        }
        const char *env_fmt = getenv("KEEL_RT_PROFILE_FORMAT");
        if (!env_fmt || env_fmt[0] == '\0') {
            if (has_suffix_cstr(profile_path, ".folded")) {
                profile_fmt = KEEL_PROF_FMT_FOLDED;
            } else if (has_suffix_cstr(profile_path, ".summary.json")) {
                profile_fmt = KEEL_PROF_FMT_SUMMARY;
            } else {
                profile_fmt = KEEL_PROF_FMT_CHROME;
            }
        } else if (strcmp(env_fmt, "chrome") == 0) {
            profile_fmt = KEEL_PROF_FMT_CHROME;
        } else if (strcmp(env_fmt, "folded") == 0) {
            profile_fmt = KEEL_PROF_FMT_FOLDED;
        } else if (strcmp(env_fmt, "summary") == 0) {
            profile_fmt = KEEL_PROF_FMT_SUMMARY;
        } else {
            fprintf(stderr, "invalid KEEL_RT_PROFILE_FORMAT: %s (expected chrome, folded, or summary)\n",
                    env_fmt);
            return 2;
        }

        const char *env_metric = getenv("KEEL_RT_PROFILE_METRIC");
        if (!env_metric || env_metric[0] == '\0' || strcmp(env_metric, "time") == 0) {
            profile_metric = KEEL_PROF_METRIC_TIME;
        } else if (strcmp(env_metric, "alloc_bytes") == 0) {
            profile_metric = KEEL_PROF_METRIC_ALLOC_BYTES;
        } else if (strcmp(env_metric, "alloc_objs") == 0) {
            profile_metric = KEEL_PROF_METRIC_ALLOC_OBJS;
        } else {
            fprintf(stderr, "invalid KEEL_RT_PROFILE_METRIC: %s (expected time, alloc_bytes, or alloc_objs)\n",
                    env_metric);
            return 2;
        }

        const char *env_max = getenv("KEEL_RT_PROFILE_MAX_EVENTS");
        if (env_max && env_max[0] != '\0') {
            errno = 0;
            char *end = NULL;
            unsigned long long parsed = strtoull(env_max, &end, 10);
            if (env_max[0] < '0' || env_max[0] > '9' || !end || *end != '\0' ||
                errno != 0 || parsed > 10000000ULL) {
                fprintf(stderr, "invalid KEEL_RT_PROFILE_MAX_EVENTS: %s\n", env_max);
                return 2;
            }
            profile_max_events = (uint64_t)parsed;
        }
    }

    int32_t ret_kind = cli_ret_kind & KEEL_CLI_RET_MASK;
    bool accepts_args = (cli_ret_kind & KEEL_CLI_FLAG_ACCEPTS_ARGS) != 0;

    const char *base_entry = (default_entry && default_entry[0] != '\0') ? default_entry : "main";
    const char *entry = base_entry;
    const char *env_entry = getenv("KEEL_RT_ENTRY");
    bool entry_overridden = false;
    if (env_entry && env_entry[0] != '\0') {
        entry_overridden = (strcmp(env_entry, base_entry) != 0);
        entry = env_entry;
    }

    if (!json_mode && ret_kind != KEEL_CLI_RET_EVAL && entry_overridden) {
        fprintf(stderr, "cannot override CLI entry function '%s' with '%s'\n", base_entry, entry);
        return 2;
    }

    int32_t max_call_depth = 512;
    const char *env_depth = getenv("KEEL_RT_MAX_CALL_DEPTH");
    if (env_depth && env_depth[0] != '\0') {
        errno = 0;
        char *end = NULL;
        long long parsed = strtoll(env_depth, &end, 10);
        if (env_depth[0] < '0' || env_depth[0] > '9' || !end || *end != '\0' ||
            errno != 0 || parsed <= 0 || parsed > INT32_MAX) {
            fprintf(stderr, "invalid KEEL_RT_MAX_CALL_DEPTH: %s\n", env_depth);
            return 2;
        }
        max_call_depth = (int32_t)parsed;
    }

    int user_argc = (argc > 1 && argv != NULL) ? (argc - 1) : 0;
    char **user_argv = (user_argc > 0) ? (argv + 1) : NULL;
    bool allow_args = accepts_args && !entry_overridden;

    if (allow_args) {
        for (int32_t i = 0; i < mod->fn_count; i++) {
            if (strcmp(mod->fns[i].name, entry) == 0) {
                if (mod->fns[i].param_count == 1) {
                    for (int a = 0; a < user_argc; a++) {
                        const char *s = user_argv[a] ? user_argv[a] : "";
                        if (!keel_utf8_is_valid((const uint8_t *)s, strlen(s))) {
                            fprintf(stderr, "invalid UTF-8 in CLI argument %d\n", a + 1);
                            return 2;
                        }
                    }
                }
                break;
            }
        }
    }

    KeelRt *rt = keel_rt_create(mod, max_call_depth, gc_stats);
    rt->backtrace_enabled = backtrace_enabled;
    rt->json_backtrace = json_backtrace;
    rt->capture_output = json_mode;
    if (profile_enabled) {
        char prof_err[256];
        prof_err[0] = '\0';
        rt->prof = keel_prof_create(mod, profile_path, profile_fmt, profile_metric,
                                    profile_max_events, prof_err, sizeof(prof_err));
        if (!rt->prof) {
            fprintf(stderr, "%s\n", prof_err[0] ? prof_err : "failed to initialize profiler");
            keel_rt_destroy(rt);
            return 2;
        }
        keel_rt_sync_nursery_limit(rt);
    }
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = run_entry_internal(rt, entry, allow_args, user_argc, user_argv, &val, &fail);
    if (rt->prof) {
        /* Stop & finalize timing BEFORE any stdout/stderr diagnostic I/O. */
        keel_prof_stop(rt);
    }

    int exit_code = 0;
    if (json_mode) {
        emit_json_output(rt, ok, val, fail);
        exit_code = 0;
    } else if (ret_kind == KEEL_CLI_RET_EVAL) {
        emit_text_output(rt, ok, val, fail);
        exit_code = ok ? 0 : 1;
    } else if (!ok) {
        emit_text_output(rt, false, val, fail);
        exit_code = 1;
    } else {
        switch (ret_kind) {
        case KEEL_CLI_RET_UNIT:
            exit_code = 0;
            break;
        case KEEL_CLI_RET_INT: {
            int64_t code = (val.tag == KEEL_VAL_INT) ? val.payload : 1;
            if (code == 0) {
                exit_code = 0;
            } else {
                int b = (int)(code & 0xFF);
                exit_code = (b == 0) ? 1 : b;
            }
            break;
        }
        case KEEL_CLI_RET_RESULT: {
            if (val.tag == KEEL_VAL_OBJ && val.payload != 0) {
                KeelObjHdr *h = keel_val_as_obj(val);
                if (h->kind == KEEL_OBJ_VARIANT) {
                    KeelObjVariant *v = (KeelObjVariant *)h;
                    if (strcmp(v->tag, "Ok") == 0) {
                        exit_code = 0;
                        break;
                    }
                    if (strcmp(v->tag, "Err") == 0 && v->len >= 1) {
                        KeelVal msgv = v->items[0];
                        if (msgv.tag == KEEL_VAL_OBJ && msgv.payload != 0) {
                            KeelObjHdr *mh = keel_val_as_obj(msgv);
                            if (mh->kind == KEEL_OBJ_STRING) {
                                KeelObjString *ms = (KeelObjString *)mh;
                                if (ms->len > 0) fwrite(ms->data, 1, ms->len, stderr);
                                fputc('\n', stderr);
                                fflush(stderr);
                            }
                        }
                        exit_code = 1;
                        break;
                    }
                }
            }
            fprintf(stderr, "CLI entry returned invalid Result[Unit, String] value\n");
            exit_code = 1;
            break;
        }
        default:
            exit_code = 1;
            break;
        }
    }

    if (rt->prof) {
        char prof_err[256];
        prof_err[0] = '\0';
        if (!keel_prof_finish(rt, prof_err, sizeof(prof_err))) {
            fprintf(stderr, "%s\n", prof_err[0] ? prof_err : "failed writing profile output");
            exit_code = 2;
        }
    }

    if (gc_stats) {
        keel_gc_print_stats(rt, stderr);
    }

    keel_rt_destroy(rt);
    return exit_code;
}

int keel_rt_main(const KeelModule *mod, int argc, char **argv) {
    return keel_rt_main_cli(mod, "main", KEEL_CLI_RET_EVAL, argc, argv);
}
