#include "keel_rt_internal.h"

/* ============================================================================
 * Panic & Fatal Error Helpers
 * ============================================================================ */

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

int32_t keel_raise_fatal_fmt2(KeelRt *rt, const char *prefix, const char *name, KeelSpan at) {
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

char *keel_format_owner_method(const char *owner, const char *method,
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

void keel_frame_free(KeelFrame *f) {
    if (!f) return;
    keel_frame_free_guards(f);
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
    keel_frame_free_guards(f);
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
    if (rt->gc_policy_arena && keel_gc_arena_grow(rt, 0)) {
        return (rt->hdr.nursery_limit > rt->hdr.nursery_cur) ? 1 : 0;
    }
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
        keel_frame_free_guards(callee);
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
    if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
        /* Signal caller to spill unboxed state before drive_task unwinds callee;
         * callee may catch the panic via `recover` and resume caller at `next_pc`. */
        return KEEL_STEP_SUSPENDED;
    }
    return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
}

void keel_task_push_frame(KeelObjTask *task, KeelFrame *f) {
    f->parent = task->top_frame;
    task->top_frame = f;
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
        return keel_raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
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
        if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
            return KEEL_STEP_SUSPENDED;
        }
        return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
    }
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_push_closure_call(KeelRt *rt, KeelFrame *caller, KeelObjClosure *cl,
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

int32_t keel_run_cleanup_guard(KeelRt *rt, KeelFrame *frame, KeelGuard g,
                               int32_t span_id, int32_t next_pc) {
    if (g.handler_slot == KEEL_CLEANUP_ATOMIC_FETCH_ADD) {
        if (!rt->prof && !rt->ticks_needed && !rt->has_fatal &&
            g.cleanup.tag == KEEL_VAL_OBJ && g.cleanup.payload != 0) {
            KeelObjAtomic *a = (KeelObjAtomic *)(uintptr_t)g.cleanup.payload;
            if (a->hdr.kind == KEEL_OBJ_ATOMIC && a->shared &&
                a->shared->val_kind == (uint8_t)KEEL_VAL_INT) {
                KeelSharedAtomic *sa = a->shared;
                int64_t old = keel_atomic_load_i64(&sa->payload);
                for (;;) {
                    int64_t sum = 0;
                    if (!keel_int_checked_add(old, g.fast_imm, &sum)) {
                        break;
                    }
                    if (keel_atomic_cas_i64(&sa->payload, &old, sum)) {
                        return KEEL_OK;
                    }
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
    return keel_push_closure_call(rt, frame, cl, NULL, 0, frame->depth, span_id, -1, next_pc);
}
