#include "keel_test_smoke.h"

/* ============================================================================
 * 16. Gamma Phase 2: KeelShared*, Sendable Codec, MPSC Inbox, Const Clone
 * ============================================================================ */

static int32_t fn_gamma_const_init(KeelRt *rt, KeelFrame *f) {
    KeelObjList *l = keel_alloc_list(rt, 2);
    size_t mark = rt->temp_root_count;
    size_t r_l = keel_gc_root_push(rt, keel_val_obj(&l->hdr));
    KeelObjString *s = keel_alloc_string(rt, "const-data", 10);
    size_t r_s = keel_gc_root_push(rt, keel_val_obj(&s->hdr));
    keel_list_push_rooted(rt, r_l, r_s);
    KeelObjByteBuf *b = keel_alloc_byte_buf(rt, 12);
    memcpy(b->data, "xyz123456789", 12);
    size_t r_b = keel_gc_root_push(rt, keel_val_obj(&b->hdr));
    KeelObjBytes *sl = keel_alloc_bytes_view(rt, r_b, 3, 4);
    size_t r_sl = keel_gc_root_push(rt, keel_val_obj(&sl->hdr));
    keel_list_push_rooted(rt, r_l, r_sl);
    f->hdr.result = rt->temp_roots[r_l];
    keel_gc_root_pop(rt, mark);
    return KEEL_STEP_DONE;
}

static int32_t fn_gamma_noop(KeelRt *rt, KeelFrame *f) {
    (void)rt;
    f->hdr.result = keel_val_int(42);
    return KEEL_STEP_DONE;
}

static int32_t fn_gamma_mtx_inc(KeelRt *rt, KeelFrame *f) {
    int32_t gargs[1] = { 0 };
    CHECK(keel_rt_mutex_op(rt, f, 1, "get", gargs, 1, 0, 0) == KEEL_OK, "gamma mtx get");
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(f->hdr.slots[1]);
    CHECK(l && l->hdr.kind == KEEL_OBJ_LIST && l->elem_kind == KEEL_LIST_ELEM_I64, "gamma mtx list");
    int64_t cur = keel_list_get(l, 0).payload;
    KeelObjList *nl = keel_alloc_list_typed(rt, 1, KEEL_LIST_ELEM_I64);
    nl->len = 1;
    ((KeelObjI64Array *)nl->arr)->items[0] = cur + 1;
    f->hdr.slots[2] = keel_val_obj(&nl->hdr);
    int32_t sargs[2] = { 0, 2 };
    CHECK(keel_rt_mutex_op(rt, f, 3, "set", sargs, 2, 0, 0) == KEEL_OK, "gamma mtx set");
    f->hdr.result = keel_val_int(cur + 1);
    return KEEL_STEP_DONE;
}

static int32_t fn_gamma_mtx_driver(KeelRt *rt, KeelFrame *f) {
    int32_t wargs[2] = { 0, 1 };
    if (f->hdr.pc == 0) {
        CHECK(keel_rt_closure_make(rt, f, 1, 2, NULL, 0) == KEEL_OK, "gamma mtx cb");
        int32_t st = keel_rt_mutex_op(rt, f, 2, "with_lock", wargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
    }
    f->hdr.result = f->hdr.slots[2];
    return KEEL_STEP_DONE;
}

static int32_t fn_gamma_bad_cell(KeelRt *rt, KeelFrame *f) {
    KeelObjCell *c = (KeelObjCell *)keel_gc_alloc_young(rt, KEEL_OBJ_CELL, sizeof(KeelObjCell));
    c->val = keel_val_unit();
    f->hdr.result = keel_val_obj(&c->hdr);
    return KEEL_STEP_DONE;
}

#if !defined(__wasi__)
typedef struct GammaShardBarrier {
    void *lock;
    void *cv;
    int arrived;
    int total;
} GammaShardBarrier;

static void gamma_shard_barrier_wait(GammaShardBarrier *b) {
    if (!b) return;
    keel_os_lock_acquire(b->lock);
    b->arrived++;
    if (b->arrived >= b->total) {
        keel_os_cv_broadcast(b->cv);
    } else {
        while (b->arrived < b->total) {
            keel_os_cv_wait(b->cv, b->lock);
        }
    }
    keel_os_lock_release(b->lock);
}

typedef struct GammaShardCtx {
    KeelExecState *exec;
    KeelRt *boot_rt;
    KeelSendBlob *shared_blob;
    GammaShardBarrier *barrier;
    int iters;
    int shard_idx;
    int64_t sent_sum;
    uint32_t ok;
    uintptr_t const_addr;
} GammaShardCtx;

static void gamma_shard_worker_run(GammaShardCtx *ctx) {
    char ebuf[128];
    ebuf[0] = '\0';
    KeelRt *srt = keel_shard_rt_create(ctx->exec, ctx->boot_rt, ebuf, sizeof(ebuf));
    if (!srt) {
        fprintf(stderr, "keel_shard_rt_create failed: %s\n", ebuf);
        gamma_shard_barrier_wait(ctx->barrier);
        ctx->ok = 0u;
        return;
    }
    /* Disable stack arena on alternate shards to verify per-shard nursery KeelObjGuard. */
    if ((ctx->shard_idx & 1) != 0) {
        free(srt->stack_arena_base);
        srt->stack_arena_base = NULL;
        srt->stack_arena_cap = 0;
        srt->stack_arena_used = 0;
    }

    volatile uint8_t stack_anchor = 0;
    srt->sync_stack_base = (uintptr_t)&stack_anchor;
    ctx->const_addr = (uintptr_t)keel_val_as_obj(srt->consts[0]);
    /* Keep all shards alive together so malloc cannot reuse a freed const heap address. */
    gamma_shard_barrier_wait(ctx->barrier);
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(srt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    t->task_id = srt->next_task_id++;
    t->shared = keel_shared_task_new(srt->exec, srt, t->task_id, t);
    keel_sched_task_active_add(srt, t);
    srt->root_task = t;
    srt->current_task = t;

    KeelVal decoded = keel_send_decode_val(srt, ctx->shared_blob);
    KeelObjTuple *tup = (KeelObjTuple *)keel_val_as_obj(decoded);
    size_t r_atom = keel_gc_root_push(srt, tup->items[0]);
    size_t r_mtx  = keel_gc_root_push(srt, tup->items[1]);
    size_t r_ch   = keel_gc_root_push(srt, tup->items[2]);
    size_t r_tmp  = keel_gc_root_push(srt, keel_val_unit());
    KeelFrame *f = keel_frame_alloc_rt(srt, KEEL_FRAME_LLVM, 8, 1, 0);
    t->top_frame = f;

    int32_t fa_args[2] = { 0, 3 };
    int32_t sargs[2] = { 2, 3 };
    for (int i = 0; i < ctx->iters; i++) {
        f->hdr.slots[0] = srt->temp_roots[r_atom];
        f->hdr.slots[3] = keel_val_int(1);
        CHECK(keel_rt_atomic_op(srt, f, 5, "fetch_add", fa_args, 2, 0) == KEEL_OK, "shard atomic fetch_add");

        t->top_frame = NULL;
        KeelVal mval = keel_val_unit();
        KeelObjFailure *mfail = NULL;
        bool mok = keel_sched_call_fn_vals(srt, 3, r_mtx, 1, &mval, &mfail);
        CHECK(mok, "shard mtx with_lock");
        srt->current_task = t;
        srt->root_task = t;
        t->top_frame = f;

        f->hdr.slots[2] = srt->temp_roots[r_ch];
        f->hdr.slots[3] = keel_val_int(ctx->shard_idx * 10000 + i);
        ctx->sent_sum += f->hdr.slots[3].payload;
        CHECK(keel_rt_channel_op(srt, f, 5, "send", sargs, 2, 0, 1) == KEEL_OK, "shard ch send");

        if ((i & 7) == 0) {
            keel_gc_minor(srt);
            keel_gc_major(srt);
        }
    }
    (void)r_tmp;
    t->top_frame = NULL;

    KeelObjList *cl = (KeelObjList *)keel_val_as_obj(srt->consts[0]);
    CHECK(cl && cl->len == 2, "shard const list len");
    KeelObjString *cs = (KeelObjString *)keel_val_as_obj(keel_list_get(cl, 0));
    KeelObjBytes *cb = (KeelObjBytes *)keel_val_as_obj(keel_list_get(cl, 1));
    CHECK(cs && cs->len == 10 && memcmp(cs->data, "const-data", 10) == 0, "shard const str intact");
    CHECK(cb && cb->start == 0 && cb->len == 4 && cb->buf && cb->buf->cap == 4 &&
          memcmp(cb->buf->data, "1234", 4) == 0, "shard const trimmed bytes intact");

    keel_frame_free_rt(srt, f);
    keel_sched_task_active_remove(srt, t);
    srt->current_task = NULL;
    srt->root_task = NULL;
    keel_rt_destroy(srt);
    ctx->ok = 1u;
}

#if defined(_WIN32)
static DWORD WINAPI gamma_shard_thread_entry(LPVOID arg) {
    gamma_shard_worker_run((GammaShardCtx *)arg);
    return 0;
}
#else
static void *gamma_shard_thread_entry(void *arg) {
    gamma_shard_worker_run((GammaShardCtx *)arg);
    return NULL;
}
#endif

typedef struct GammaWakeCtx {
    KeelRt *target_rt;
    KeelWaitToken *tok;
    KeelSharedChannel *sc;
    uint32_t won_count;
    int mode;
} GammaWakeCtx;

static void gamma_wake_worker_run(GammaWakeCtx *ctx) {
    for (int i = 0; i < 1000; i++) {
        KeelMpscMsg *m = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
        if (!m) abort();
        m->kind = KEEL_MPSC_CHAN_MSG;
        m->expected_gen = ctx->tok->gen + (uint64_t)((i & 1) ? 999u : 0u);
        keel_token_retain(ctx->tok);
        m->tok = ctx->tok;
        m->is_blob = 0u;
        m->scalar_val = keel_val_int(i);
        (void)keel_mpsc_push_msg(ctx->target_rt->inbox, m);
    }
    if (ctx->mode == 0) {
        if (keel_token_try_claim(ctx->tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
            (void)keel_atomic_fetch_add_u32(&ctx->won_count, 1u);
        }
    } else {
        if (keel_token_try_claim(ctx->tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED)) {
            (void)keel_atomic_fetch_add_u32(&ctx->won_count, 1u);
        }
    }
}

#if defined(_WIN32)
static DWORD WINAPI gamma_wake_thread_entry(LPVOID arg) {
    gamma_wake_worker_run((GammaWakeCtx *)arg);
    return 0;
}
#else
static void *gamma_wake_thread_entry(void *arg) {
    gamma_wake_worker_run((GammaWakeCtx *)arg);
    return NULL;
}
#endif
#endif /* !__wasi__ */

void test_gamma_phase2(void) {
    static const int32_t p1[1] = { 0 };
    static const char *const rec_fields[] = { "a", "b" };
    static const KeelSchema schemas[] = {
        { "Pair", KEEL_SCHEMA_RECORD, 2, rec_fields },
        { "Box",  KEEL_SCHEMA_CLASS,  1, rec_fields }
    };
    static const KeelConstInit consts[] = {
        { "G_CONST", 0 }
    };
    static const KeelFnDesc fns[] = {
        { "const_init", fn_gamma_const_init, 0, NULL, 6, 0 },
        { "noop",       fn_gamma_noop,       0, NULL, 2, 0 },
        { "mtx_inc",    fn_gamma_mtx_inc,    1, p1,   4, 0 },
        { "mtx_driver", fn_gamma_mtx_driver, 1, p1,   4, 0 },
        { "bad_cell",   fn_gamma_bad_cell,   0, NULL, 2, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 2, schemas, 1, consts, 5, fns
    };

    KeelRt *boot_rt = keel_rt_create(&mod, 64, false);
    KeelObjFailure *fail = NULL;
    CHECK(keel_sched_init_consts(boot_rt, &fail), "gamma boot consts init ok");
    keel_sched_reset_call_state(boot_rt);

    KeelObjTask *root = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    root->task_id = boot_rt->next_task_id++;
    root->shared = keel_shared_task_new(boot_rt->exec, boot_rt, root->task_id, root);
    keel_sched_task_active_add(boot_rt, root);
    boot_rt->root_task = root;
    boot_rt->current_task = root;
    KeelFrame *f = keel_frame_alloc_rt(boot_rt, KEEL_FRAME_LLVM, 16, 1, 0);
    root->top_frame = f;

    /* 1. Full Sendable codec round-trip: sliced Bytes, Range, Simd, Tuple, Variant, Record,
     *    List (Val/I64/F64), Table (Map w/ Closure + Set), Closure, Evidence, Failure w/ bt, DAG. */
    char ebuf[128];
    ebuf[0] = '\0';
    size_t rmark = boot_rt->temp_root_count;

    KeelObjString *shared_str = keel_alloc_string(boot_rt, "shared-dag", 10);
    size_t r_sstr = keel_gc_root_push(boot_rt, keel_val_obj(&shared_str->hdr));

    KeelObjByteBuf *big = keel_alloc_byte_buf(boot_rt, 1024);
    memcpy(big->data + 500, "SLICE!", 6);
    size_t r_big = keel_gc_root_push(boot_rt, keel_val_obj(&big->hdr));
    KeelObjBytes *sliced = keel_alloc_bytes_view(boot_rt, r_big, 500, 6);
    size_t r_sliced = keel_gc_root_push(boot_rt, keel_val_obj(&sliced->hdr));

    KeelObjRange *rg = (KeelObjRange *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_RANGE, sizeof(KeelObjRange));
    rg->start = 10; rg->stop = 20; rg->inclusive = 1;
    size_t r_rg = keel_gc_root_push(boot_rt, keel_val_obj(&rg->hdr));

    KeelObjSimd *sm = keel_simd_alloc(boot_rt, KEEL_SIMD_I64X2, 0x11223344ULL, 0x55667788ULL);
    size_t r_sm = keel_gc_root_push(boot_rt, keel_val_obj(&sm->hdr));

    KeelObjList *li = keel_alloc_list_typed(boot_rt, 2, KEEL_LIST_ELEM_I64);
    li->len = 2;
    ((KeelObjI64Array *)li->arr)->items[0] = -7;
    ((KeelObjI64Array *)li->arr)->items[1] = 99;
    size_t r_li = keel_gc_root_push(boot_rt, keel_val_obj(&li->hdr));

    KeelObjList *lf = keel_alloc_list_typed(boot_rt, 1, KEEL_LIST_ELEM_F64);
    lf->len = 1;
    ((KeelObjF64Array *)lf->arr)->items[0] = (uint64_t)keel_val_float(3.25).payload;
    size_t r_lf = keel_gc_root_push(boot_rt, keel_val_obj(&lf->hdr));

    f->hdr.slots[0] = boot_rt->temp_roots[r_sstr];
    int32_t c1[1] = { 0 };
    CHECK(keel_rt_closure_make(boot_rt, f, 1, 1, c1, 1) == KEEL_OK, "gamma codec closure");
    size_t r_cl = keel_gc_root_push(boot_rt, f->hdr.slots[1]);

    f->hdr.slots[2] = f->hdr.slots[1];
    int32_t e1[1] = { 2 };
    CHECK(keel_rt_evidence_make(boot_rt, f, 3, "Show", e1, 1) == KEEL_OK, "gamma codec evidence");
    size_t r_ev = keel_gc_root_push(boot_rt, f->hdr.slots[3]);

    KeelObjTable *mp = keel_alloc_table(boot_rt, true);
    size_t r_mp = keel_gc_root_push(boot_rt, keel_val_obj(&mp->hdr));
    int64_t kh = 0;
    CHECK(keel_try_hash_sync(KEEL_FNV_OFFSET, boot_rt->temp_roots[r_sstr], &kh, 0), "hash key");
    keel_table_insert_new_rooted(boot_rt, r_mp, kh, r_sstr, r_cl, UINT32_MAX);

    KeelObjFailure *bf = keel_alloc_failure(boot_rt, "err-main", 8, k_sched_spans[1]);
    size_t r_bf = keel_gc_root_push(boot_rt, keel_val_obj(&bf->hdr));
    KeelObjRawBuf *bt = keel_alloc_raw_buf(boot_rt, sizeof(KeelBtFrame));
    KeelBtFrame *btf = (KeelBtFrame *)(void *)bt->data;
    btf[0].fn_name = "noop";
    btf[0].at = k_sched_spans[0];
    bf = (KeelObjFailure *)keel_val_as_obj(boot_rt->temp_roots[r_bf]);
    bf->bt_frames = bt;
    bf->bt_len = 1u;
    bf->bt_omitted = 5u;
    keel_gc_write_barrier_obj(boot_rt, &bf->hdr, &bt->hdr);

    size_t tsz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                      11, sizeof(KeelVal), 0);
    KeelObjTuple *tup = (KeelObjTuple *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_TUPLE, tsz);
    tup->len = 11;
    tup->items[0] = boot_rt->temp_roots[r_sstr];
    tup->items[1] = boot_rt->temp_roots[r_sstr];
    tup->items[2] = boot_rt->temp_roots[r_sliced];
    tup->items[3] = boot_rt->temp_roots[r_rg];
    tup->items[4] = boot_rt->temp_roots[r_sm];
    tup->items[5] = boot_rt->temp_roots[r_li];
    tup->items[6] = boot_rt->temp_roots[r_lf];
    tup->items[7] = boot_rt->temp_roots[r_mp];
    tup->items[8] = boot_rt->temp_roots[r_cl];
    tup->items[9] = boot_rt->temp_roots[r_ev];
    tup->items[10] = boot_rt->temp_roots[r_bf];
    for (size_t i = 0; i < 11; i++) keel_gc_write_barrier(boot_rt, &tup->hdr, tup->items[i]);
    size_t r_tup = keel_gc_root_push(boot_rt, keel_val_obj(&tup->hdr));

    KeelSendBlob *bad_data = keel_send_encode_val(boot_rt, boot_rt->temp_roots[r_tup], false, ebuf, sizeof(ebuf));
    CHECK(bad_data == NULL && ebuf[0] != '\0', "Data-only const codec rejects non-Data");

    KeelSendBlob *blob = keel_send_encode_val(boot_rt, boot_rt->temp_roots[r_tup], true, ebuf, sizeof(ebuf));
    CHECK(blob != NULL, "Sendable codec encodes full graph");

    KeelRt *dst_rt = keel_shard_rt_create(boot_rt->exec, boot_rt, ebuf, sizeof(ebuf));
    CHECK(dst_rt != NULL, "keel_shard_rt_create ok");
    CHECK(keel_val_as_obj(dst_rt->consts[0]) != keel_val_as_obj(boot_rt->consts[0]),
          "per-shard boot-copied const lives in disjoint heap");
    keel_gc_minor(dst_rt);
    KeelVal dec_v = keel_send_decode_val(dst_rt, blob);
    keel_send_blob_free(blob);

    KeelObjTuple *dt = (KeelObjTuple *)keel_val_as_obj(dec_v);
    CHECK(dt && dt->len == 11, "decoded tuple len");
    CHECK(keel_val_as_obj(dt->items[0]) == keel_val_as_obj(dt->items[1]),
          "codec preserves per-message DAG sharing");
    CHECK(keel_val_as_obj(dt->items[0]) != keel_val_as_obj(boot_rt->temp_roots[r_sstr]),
          "decoded string is disjoint copy");
    KeelObjBytes *dby = (KeelObjBytes *)keel_val_as_obj(dt->items[2]);
    CHECK(dby && dby->start == 0 && dby->len == 6 && dby->buf && dby->buf->cap == 6 &&
          memcmp(dby->buf->data, "SLICE!", 6) == 0, "codec trims sliced Bytes");
    KeelObjRange *drg = (KeelObjRange *)keel_val_as_obj(dt->items[3]);
    CHECK(drg && drg->start == 10 && drg->stop == 20 && drg->inclusive == 1, "codec Range");
    KeelObjSimd *dsm = (KeelObjSimd *)keel_val_as_obj(dt->items[4]);
    CHECK(dsm && dsm->simd_kind == KEEL_SIMD_I64X2 && dsm->lo == 0x11223344ULL && dsm->hi == 0x55667788ULL, "codec Simd");
    KeelObjList *dli = (KeelObjList *)keel_val_as_obj(dt->items[5]);
    CHECK(dli && dli->len == 2 && keel_list_get(dli, 0).payload == -7 && keel_list_get(dli, 1).payload == 99, "codec List[Int]");
    KeelObjList *dlf = (KeelObjList *)keel_val_as_obj(dt->items[6]);
    CHECK(dlf && dlf->len == 1 && keel_val_as_float(keel_list_get(dlf, 0)) == 3.25, "codec List[Float]");
    KeelObjTable *dmp = (KeelObjTable *)keel_val_as_obj(dt->items[7]);
    CHECK(dmp && dmp->is_map == 1 && dmp->len == 1, "codec Map[String, Closure]");
    uint32_t obidx = 0, oslot = 0;
    CHECK(keel_table_find_sync(dst_rt, dmp, kh, dt->items[0], &obidx, &oslot, NULL) == 1, "decoded Map lookup ok");
    KeelObjClosure *dcl = (KeelObjClosure *)keel_val_as_obj(dt->items[8]);
    CHECK(dcl && dcl->fn_id == 1 && dcl->len == 1 &&
          keel_val_as_obj(dcl->captures[0]) == keel_val_as_obj(dt->items[0]),
          "decoded Closure preserves fn_id & DAG capture");
    KeelObjEvidence *dev = (KeelObjEvidence *)keel_val_as_obj(dt->items[9]);
    CHECK(dev && dev->len == 1 && strcmp(dev->owner, "Show") == 0 &&
          keel_val_as_obj(dev->deps[0]) == keel_val_as_obj(dt->items[8]),
          "decoded Evidence preserves owner & DAG dep");
    KeelObjFailure *dbf = (KeelObjFailure *)keel_val_as_obj(dt->items[10]);
    CHECK(dbf && dbf->bt_len == 1u && dbf->bt_omitted == 5u && dbf->bt_frames != NULL &&
          strcmp(((const KeelBtFrame *)(const void *)dbf->bt_frames->data)[0].fn_name, "noop") == 0,
          "decoded Failure preserves backtrace");
    keel_gc_root_pop(boot_rt, rmark);
    keel_rt_destroy(dst_rt);

    /* Fail-closed rejection of non-Sendable & scoped kinds */
    KeelObjClass *cls = (KeelObjClass *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_CLASS,
        keel_flex_alloc_size(sizeof(KeelObjClass), offsetof(KeelObjClass, fields), 0, sizeof(KeelVal), 0));
    cls->schema_id = 1; cls->len = 0;
    CHECK(keel_send_encode_val(boot_rt, keel_val_obj(&cls->hdr), true, ebuf, sizeof(ebuf)) == NULL, "reject Class");
    KeelObjCell *cell = (KeelObjCell *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_CELL, sizeof(KeelObjCell));
    CHECK(keel_send_encode_val(boot_rt, keel_val_obj(&cell->hdr), true, ebuf, sizeof(ebuf)) == NULL, "reject Cell");
    KeelObjMutable *mut = (KeelObjMutable *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_MUTABLE, sizeof(KeelObjMutable));
    CHECK(keel_send_encode_val(boot_rt, keel_val_obj(&mut->hdr), true, ebuf, sizeof(ebuf)) == NULL, "reject Mutable");
    KeelObjGuard *grd = (KeelObjGuard *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_GUARD, sizeof(KeelObjGuard));
    CHECK(keel_send_encode_val(boot_rt, keel_val_obj(&grd->hdr), true, ebuf, sizeof(ebuf)) == NULL, "reject Guard");
    KeelObjSlice *slc = (KeelObjSlice *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_SLICE, sizeof(KeelObjSlice));
    CHECK(keel_send_encode_val(boot_rt, keel_val_obj(&slc->hdr), true, ebuf, sizeof(ebuf)) == NULL, "reject Slice");

    /* 2. Cyclic KeelShared* teardown (Mutex[Mutex] + self-sent Channel[Channel]) */
    {
        KeelRt *cyc_rt = keel_rt_create(&mod, 64, false);
        KeelObjTask *ct = (KeelObjTask *)keel_gc_alloc_old(cyc_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        ct->shared = keel_shared_task_new(cyc_rt->exec, cyc_rt, 1, ct);
        cyc_rt->root_task = ct;
        cyc_rt->current_task = ct;
        KeelFrame *cf = keel_frame_alloc_rt(cyc_rt, KEEL_FRAME_LLVM, 8, 1, 0);

        KeelSharedMutex *cm = keel_shared_mutex_new(cyc_rt->exec);
        KeelObjMutex *cmo = keel_wrap_shared_mutex(cyc_rt, cm);
        keel_shared_release(&cm->hdr);
        cm->blob = keel_send_encode_val(cyc_rt, keel_val_obj(&cmo->hdr), true, ebuf, sizeof(ebuf));
        cm->mode = (uint8_t)KEEL_MTX_VAL_BLOB;
        CHECK(cm->blob != NULL && keel_atomic_load_u32(&cm->hdr.refs) == 2u, "cyclic mutex refs == 2");

        KeelSharedChannel *cc = keel_shared_channel_new(cyc_rt->exec);
        KeelObjChannel *cco = keel_wrap_shared_channel(cyc_rt, cc);
        keel_shared_release(&cc->hdr);
        cf->hdr.slots[0] = keel_val_obj(&cco->hdr);
        int32_t sargs[2] = { 0, 0 };
        CHECK(keel_rt_channel_op(cyc_rt, cf, 1, "send", sargs, 2, 0, 0) == KEEL_OK, "self-sent channel cycle");
        CHECK(keel_atomic_load_u32(&cc->hdr.refs) == 2u, "cyclic channel refs == 2");

        keel_frame_free_rt(cyc_rt, cf);
        cyc_rt->current_task = NULL;
        cyc_rt->root_task = NULL;
        keel_rt_destroy(cyc_rt);
    }

    /* 3. Multi-threaded shared Atomic/Mutex/Channel/consts + MPSC wake/cancel CAS race */
#if !defined(__wasi__)
    {
        f->hdr.slots[0] = keel_val_int(0);
        int32_t anew[1] = { 0 };
        CHECK(keel_rt_atomic_op(boot_rt, f, 1, "new", anew, 1, 0) == KEEL_OK, "gamma atomic");
        KeelObjAtomic *ga = (KeelObjAtomic *)keel_val_as_obj(f->hdr.slots[1]);

        KeelObjList *init_list = keel_alloc_list_typed(boot_rt, 1, KEEL_LIST_ELEM_I64);
        init_list->len = 1;
        ((KeelObjI64Array *)init_list->arr)->items[0] = 0;
        f->hdr.slots[2] = keel_val_obj(&init_list->hdr);
        int32_t mnew[1] = { 2 };
        CHECK(keel_rt_mutex_op(boot_rt, f, 3, "new", mnew, 1, 0, 0) == KEEL_OK, "gamma mutex list");
        KeelObjMutex *gm = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[3]);

        CHECK(keel_rt_channel_op(boot_rt, f, 4, "new", NULL, 0, 0, 0) == KEEL_OK, "gamma channel");
        KeelObjChannel *gc = (KeelObjChannel *)keel_val_as_obj(f->hdr.slots[4]);

        KeelObjTuple *pack = (KeelObjTuple *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_TUPLE,
            keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items), 3, sizeof(KeelVal), 0));
        pack->len = 3;
        pack->items[0] = f->hdr.slots[1];
        pack->items[1] = f->hdr.slots[3];
        pack->items[2] = f->hdr.slots[4];
        for (size_t i = 0; i < 3; i++) keel_gc_write_barrier(boot_rt, &pack->hdr, pack->items[i]);

        KeelSendBlob *shared_blob = keel_send_encode_val(boot_rt, keel_val_obj(&pack->hdr), true, ebuf, sizeof(ebuf));
        CHECK(shared_blob != NULL, "gamma shared pack encoded");

        GammaShardBarrier sbarrier;
        sbarrier.lock = keel_os_lock_alloc();
        sbarrier.cv = keel_os_cv_alloc();
        sbarrier.arrived = 0;
        sbarrier.total = 4;
        GammaShardCtx sctxs[4];
        memset(sctxs, 0, sizeof(sctxs));
        for (int i = 0; i < 4; i++) {
            sctxs[i].exec = boot_rt->exec;
            sctxs[i].boot_rt = boot_rt;
            sctxs[i].shared_blob = shared_blob;
            sctxs[i].barrier = &sbarrier;
            sctxs[i].iters = 200;
            sctxs[i].shard_idx = i + 1;
        }
#if defined(_WIN32)
        HANDLE sths[4];
        for (int i = 0; i < 4; i++) {
            sths[i] = CreateThread(NULL, 0, gamma_shard_thread_entry, &sctxs[i], 0, NULL);
            CHECK(sths[i] != NULL, "gamma shard thread");
        }
        CHECK(WaitForMultipleObjects(4, sths, TRUE, 30000) == WAIT_OBJECT_0, "gamma shard threads done");
        for (int i = 0; i < 4; i++) CloseHandle(sths[i]);
#else
        pthread_t sths[4];
        for (int i = 0; i < 4; i++) {
            CHECK(pthread_create(&sths[i], NULL, gamma_shard_thread_entry, &sctxs[i]) == 0, "gamma shard thread");
        }
        for (int i = 0; i < 4; i++) pthread_join(sths[i], NULL);
#endif
        keel_os_cv_free(sbarrier.cv);
        keel_os_lock_free(sbarrier.lock);
        int64_t expected_sum = 0;
        for (int i = 0; i < 4; i++) {
            CHECK(sctxs[i].ok == 1u, "gamma shard completed ok");
            CHECK(sctxs[i].const_addr != 0u, "shard const heap non-null");
            expected_sum += sctxs[i].sent_sum;
            for (int j = i + 1; j < 4; j++) {
                CHECK(sctxs[i].const_addr != sctxs[j].const_addr, "all shards have disjoint const heaps");
            }
        }
        CHECK(keel_atomic_load_i64(&ga->shared->payload) == 4 * 200, "gamma shared Atomic exact sum");
        KeelVal mres = keel_send_decode_val(boot_rt, gm->shared->blob);
        KeelObjList *ml = (KeelObjList *)keel_val_as_obj(mres);
        CHECK(ml && ml->len == 1 && keel_list_get(ml, 0).payload == 4 * 200,
              "gamma shared Mutex[List[Int]] exact sum with per-shard guards");

        int64_t got_sum = 0;
        int32_t rargs[1] = { 4 };
        for (int i = 0; i < 4 * 200; i++) {
            CHECK(keel_rt_channel_op(boot_rt, f, 5, "recv", rargs, 1, 0, 0) == KEEL_OK, "gamma ch drain");
            keel_rt_payload(boot_rt, f, 6, 5, 0);
            got_sum += f->hdr.slots[6].payload;
        }
        CHECK(got_sum == expected_sum, "gamma shared Channel exact cross-shard sum");
        keel_send_blob_free(shared_blob);

        /* Atomic task.joined check */
        keel_atomic_store_u32(&root->shared->joined, 0u);
        root->done = 1;
        keel_atomic_store_u32(&root->shared->done, 1u);
        f->hdr.slots[7] = keel_val_obj(&root->hdr);
        int32_t jargs[1] = { 7 };
        CHECK(keel_rt_task_op(boot_rt, f, 8, "join", jargs, 1, 0, 0) == KEEL_OK, "gamma task join");
        CHECK(keel_atomic_load_u32(&root->shared->joined) == 1u, "gamma task joined atomic == 1");
        root->done = 0;
        keel_atomic_store_u32(&root->shared->done, 0u);

        /* Concurrent WaitToken CAS + generation-tagged MPSC inbox stress */
        KeelWaitToken *tok = keel_token_alloc(boot_rt);
        keel_atomic_store_u32(&tok->refs, 1u);
        keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
        tok->task = root;
        GammaWakeCtx wctx0 = { boot_rt, tok, gc->shared, 0u, 0 };
        GammaWakeCtx wctx1 = { boot_rt, tok, gc->shared, 0u, 1 };
#if defined(_WIN32)
        HANDLE wths[2];
        wths[0] = CreateThread(NULL, 0, gamma_wake_thread_entry, &wctx0, 0, NULL);
        wths[1] = CreateThread(NULL, 0, gamma_wake_thread_entry, &wctx1, 0, NULL);
        CHECK(wths[0] != NULL && wths[1] != NULL, "gamma wake threads");
        CHECK(WaitForMultipleObjects(2, wths, TRUE, 30000) == WAIT_OBJECT_0, "gamma wake threads done");
        CloseHandle(wths[0]);
        CloseHandle(wths[1]);
#else
        pthread_t wths[2];
        CHECK(pthread_create(&wths[0], NULL, gamma_wake_thread_entry, &wctx0) == 0, "gamma wake thread 0");
        CHECK(pthread_create(&wths[1], NULL, gamma_wake_thread_entry, &wctx1) == 0, "gamma wake thread 1");
        pthread_join(wths[0], NULL);
        pthread_join(wths[1], NULL);
#endif
        CHECK(wctx0.won_count + wctx1.won_count == 1u, "WaitToken CAS allows exactly one winner");
        size_t drained = keel_sched_drain_inbox(boot_rt);
        CHECK(drained == 2000u && boot_rt->inbox->stale_dropped == 2000u,
              "MPSC inbox drops all stale/unmatched generation-tagged wakes cleanly");
        keel_token_release_on(boot_rt, tok);
    }
#endif

    /* 4. Targeted Astra review regression tests (#3, #4, #7, #8, #9, #10) */
    {
        /* #7: Same-runtime Task decode produces proxy yielding Ok(42) and forwarding cancel. */
        KeelObjTask *lt = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        lt->task_id = 100u;
        lt->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 100u, lt);
        lt->done = 1;
        lt->has_failure = 0;
        lt->outcome_val = keel_val_int(42);
        keel_atomic_store_u32(&lt->shared->done, 1u);
        f->hdr.slots[0] = keel_val_obj(&lt->hdr);
        KeelSendBlob *tblob = keel_send_encode_val(boot_rt, f->hdr.slots[0], true, ebuf, sizeof(ebuf));
        CHECK(tblob != NULL, "astra#7 task encode ok");
        KeelVal tdec = keel_send_decode_val(boot_rt, tblob);
        keel_send_blob_free(tblob);
        KeelObjTask *tproxy = (KeelObjTask *)keel_val_as_obj(tdec);
        CHECK(tproxy && tproxy->hdr.kind == KEEL_OBJ_TASK && tproxy->is_remote_proxy == 1u,
              "astra#7 same-rt decoded task is proxy");
        f->hdr.slots[1] = tdec;
        int32_t tjargs[1] = { 1 };
        CHECK(keel_rt_task_op(boot_rt, f, 2, "join", tjargs, 1, 0, 0) == KEEL_OK, "astra#7 proxy join ok");
        KeelObjVariant *tv = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[2]);
        CHECK(tv && strcmp(tv->tag, "Ok") == 0 && tv->len == 1 &&
              tv->items[0].tag == KEEL_VAL_INT && tv->items[0].payload == 42,
              "astra#7 same-rt proxy join yields Ok(42)");

        KeelObjTask *lt2 = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        lt2->task_id = 101u;
        lt2->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 101u, lt2);
        f->hdr.slots[0] = keel_val_obj(&lt2->hdr);
        KeelSendBlob *tblob2 = keel_send_encode_val(boot_rt, f->hdr.slots[0], true, ebuf, sizeof(ebuf));
        CHECK(tblob2 != NULL, "astra#7 running task encode ok");
        KeelVal tdec2 = keel_send_decode_val(boot_rt, tblob2);
        keel_send_blob_free(tblob2);
        KeelObjTask *tproxy2 = (KeelObjTask *)keel_val_as_obj(tdec2);
        CHECK(tproxy2 && tproxy2->is_remote_proxy == 1u, "astra#7 running decoded task is proxy");
        f->hdr.slots[1] = tdec2;
        CHECK(keel_rt_task_op(boot_rt, f, 2, "cancel", tjargs, 1, 0, 0) == KEEL_OK, "astra#7 proxy cancel ok");
        CHECK(lt2->pending_cancel != NULL, "astra#7 cancel reaches canonical local task");

        /* #8: Cyclic completed Task A <-> B outcome encoding terminates without deadlock. */
        KeelObjTask *ta = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        KeelObjTask *tb = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        ta->task_id = 102u;
        tb->task_id = 103u;
        ta->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 102u, ta);
        tb->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 103u, tb);
        ta->done = 1; tb->done = 1;
        keel_atomic_store_u32(&ta->shared->done, 1u);
        keel_atomic_store_u32(&tb->shared->done, 1u);
        f->hdr.slots[3] = keel_val_obj(&ta->hdr);
        f->hdr.slots[4] = keel_val_obj(&tb->hdr);
        size_t t1sz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                           1, sizeof(KeelVal), 0);
        KeelObjTuple *tup_a = (KeelObjTuple *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_TUPLE, t1sz);
        tup_a->len = 1; tup_a->items[0] = f->hdr.slots[4];
        keel_gc_write_barrier(boot_rt, &tup_a->hdr, tup_a->items[0]);
        ta->outcome_val = keel_val_obj(&tup_a->hdr);
        keel_gc_write_barrier(boot_rt, &ta->hdr, ta->outcome_val);

        KeelObjTuple *tup_b = (KeelObjTuple *)keel_gc_alloc_young(boot_rt, KEEL_OBJ_TUPLE, t1sz);
        tup_b->len = 1; tup_b->items[0] = f->hdr.slots[3];
        keel_gc_write_barrier(boot_rt, &tup_b->hdr, tup_b->items[0]);
        tb->outcome_val = keel_val_obj(&tup_b->hdr);
        keel_gc_write_barrier(boot_rt, &tb->hdr, tb->outcome_val);

        KeelSendBlob *cyct = keel_send_encode_val(boot_rt, f->hdr.slots[3], true, ebuf, sizeof(ebuf));
        CHECK(cyct != NULL, "astra#8 cyclic task encode ok");
        CHECK(ta->shared->outcome_encoded == 2u && tb->shared->outcome_encoded == 2u &&
              ta->shared->outcome_blob != NULL && tb->shared->outcome_blob != NULL,
              "astra#8 both cyclic task outcomes encoded");
        keel_send_blob_free(cyct);

        /* #10: Exported task completing with non-Sendable KEEL_OBJ_CELL reports Err, not Ok(Unit). */
        KeelObjTask *nf = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        nf->task_id = 104u;
        nf->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 104u, nf);
        keel_sched_task_active_add(boot_rt, nf);
        keel_atomic_store_u32(&nf->shared->exported, 1u);
        f->hdr.slots[5] = keel_val_obj(&nf->hdr);
        KeelFrame *nff = keel_frame_alloc_rt(boot_rt, KEEL_FRAME_LLVM, 2, 1, 0);
        nff->fn_id = 4;
        nff->step_fn = fn_gamma_bad_cell;
        nff->hdr.pc = 0;
        keel_task_push_frame(nf, nff);
        KeelObjTask *saved_cur = boot_rt->current_task;
        keel_sched_drive_task(boot_rt, nf, false, keel_val_unit(), NULL);
        boot_rt->current_task = saved_cur;
        CHECK(keel_atomic_load_u32(&nf->shared->done) == 1u &&
              keel_atomic_load_u32(&nf->shared->has_failure) == 1u &&
              nf->shared->failure_blob != NULL,
              "astra#10 non-Sendable task result preserves has_failure=1");
        KeelObjTask *nf_proxy = keel_wrap_shared_task(boot_rt, nf->shared);
        f->hdr.slots[6] = keel_val_obj(&nf_proxy->hdr);
        int32_t nfargs[1] = { 6 };
        CHECK(keel_rt_task_op(boot_rt, f, 7, "join", nfargs, 1, 0, 0) == KEEL_OK, "astra#10 proxy join ok");
        KeelObjVariant *nfv = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[7]);
        CHECK(nfv && strcmp(nfv->tag, "Err") == 0, "astra#10 proxy join returns Err");

        /* #9: Deep acyclic Channel chain (depth 5000) releases iteratively without stack overflow. */
        KeelRt *chain_rt = keel_rt_create(&mod, 64, false);
        KeelSharedChannel *c0 = keel_shared_channel_new(chain_rt->exec);
        KeelSharedChannel *cprev = c0;
        for (int i = 1; i < 5000; i++) {
            KeelSharedChannel *cnext = keel_shared_channel_new(chain_rt->exec);
            KeelObjChannel tmp;
            memset(&tmp, 0, sizeof(tmp));
            tmp.hdr.kind = KEEL_OBJ_CHANNEL;
            tmp.shared = cnext;
            KeelSendBlob *cb = keel_send_encode_val(chain_rt, keel_val_obj(&tmp.hdr), true, ebuf, sizeof(ebuf));
            CHECK(cb != NULL, "astra#9 chain encode ok");
            cprev->msgs = (KeelChanMsg *)calloc(1, sizeof(KeelChanMsg));
            if (!cprev->msgs) abort();
            cprev->msg_cap = 1u;
            cprev->msg_len = 1u;
            cprev->msgs[0].is_blob = 1u;
            cprev->msgs[0].u.blob = cb;
            keel_shared_release(&cnext->hdr);
            cprev = cnext;
        }
        CHECK(keel_atomic_load_u32(&cprev->hdr.refs) == 1u, "astra#9 tail channel ref == 1");
        keel_shared_release(&c0->hdr);
        CHECK(chain_rt->exec->shared_head == NULL, "astra#9 iterative release drained entire chain");
        keel_rt_destroy(chain_rt);

        /* #4: Cross-executor encode and decode fail closed. */
        KeelRt *ex_rt = keel_rt_create(&mod, 64, false);
        KeelSharedAtomic *xsa = keel_shared_atomic_new(boot_rt->exec, 0u, 7);
        KeelObjAtomic *xa = keel_wrap_shared_atomic(boot_rt, xsa);
        keel_shared_release(&xsa->hdr);
        f->hdr.slots[8] = keel_val_obj(&xa->hdr);
        KeelSendBlob *xblob = keel_send_encode_val(boot_rt, f->hdr.slots[8], true, ebuf, sizeof(ebuf));
        CHECK(xblob != NULL, "astra#4 same-exec atomic encode ok");
        KeelSendBlob *xbad = keel_send_encode_val(ex_rt, f->hdr.slots[8], true, ebuf, sizeof(ebuf));
        CHECK(xbad == NULL && ebuf[0] != '\0', "astra#4 cross-exec encode rejected");
        KeelVal xdec = keel_send_decode_val(ex_rt, xblob);
        CHECK(ex_rt->has_fatal && xdec.tag == KEEL_VAL_UNIT, "astra#4 cross-exec decode fails closed");
        keel_send_blob_free(xblob);
        keel_rt_destroy(ex_rt);

        /* #3: Unfinished owner task abandonment marks done+failure and retains inbox until release. */
        KeelRt *ab_rt = keel_shard_rt_create(boot_rt->exec, boot_rt, ebuf, sizeof(ebuf));
        CHECK(ab_rt != NULL, "astra#3 shard create ok");
        KeelObjTask *at = (KeelObjTask *)keel_gc_alloc_old(ab_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        at->task_id = 77u;
        at->shared = keel_shared_task_new(ab_rt->exec, ab_rt, 77u, at);
        KeelSharedTask *held = (KeelSharedTask *)keel_shared_retain(&at->shared->hdr);
        keel_rt_destroy(ab_rt);
        CHECK(held->owner_local_task == NULL &&
              keel_atomic_load_u32(&held->done) == 1u &&
              keel_atomic_load_u32(&held->has_failure) == 1u &&
              held->owner_inbox != NULL &&
              held->owner_inbox->closed == 1u &&
              keel_atomic_load_u32(&held->owner_inbox->refs) == 1u,
              "astra#3 task abandon sets terminal state and keeps inbox alive");
        keel_shared_release(&held->hdr);

        /* Re-review #1: GC-collecting a proxy must NOT abandon a live unfinished owner task. */
        KeelObjTask *live_t = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        live_t->task_id = 105u;
        live_t->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 105u, live_t);
        f->hdr.slots[9] = keel_val_obj(&live_t->hdr);
        KeelObjTask *dead_proxy = keel_wrap_shared_task(boot_rt, live_t->shared);
        (void)dead_proxy;
        keel_gc_major(boot_rt);
        CHECK(live_t->shared->owner_local_task == live_t &&
              keel_atomic_load_u32(&live_t->shared->done) == 0u &&
              keel_atomic_load_u32(&live_t->shared->has_failure) == 0u,
              "astra-rereview#1 proxy GC does not abandon live task");

        /* Re-review #2: Deep completed Task outcome chain (depth 2000) exports iteratively. */
        size_t tcm = boot_rt->temp_root_count;
        KeelObjTask *tc_tail = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
        tc_tail->task_id = 2000u;
        tc_tail->shared = keel_shared_task_new(boot_rt->exec, boot_rt, 2000u, tc_tail);
        tc_tail->done = 1;
        tc_tail->outcome_val = keel_val_int(99);
        keel_atomic_store_u32(&tc_tail->shared->done, 1u);
        size_t r_prev = keel_gc_root_push(boot_rt, keel_val_obj(&tc_tail->hdr));
        KeelObjList *tc_roots = keel_alloc_list_typed(boot_rt, 2000u, KEEL_LIST_ELEM_VAL);
        size_t r_tc = keel_gc_root_push(boot_rt, keel_val_obj(&tc_roots->hdr));
        keel_list_push_rooted(boot_rt, r_tc, r_prev);
        KeelObjTask *tc_prev = tc_tail;
        for (int i = 1; i < 2000; i++) {
            KeelObjTask *tn = (KeelObjTask *)keel_gc_alloc_old(boot_rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
            tn->task_id = 2000u + (uint32_t)i;
            tn->shared = keel_shared_task_new(boot_rt->exec, boot_rt, tn->task_id, tn);
            tn->done = 1;
            tn->outcome_val = boot_rt->temp_roots[r_prev];
            keel_atomic_store_u32(&tn->shared->done, 1u);
            keel_gc_write_barrier(boot_rt, &tn->hdr, tn->outcome_val);
            size_t r_tn = keel_gc_root_push(boot_rt, keel_val_obj(&tn->hdr));
            keel_list_push_rooted(boot_rt, r_tc, r_tn);
            boot_rt->temp_roots[r_prev] = boot_rt->temp_roots[r_tn];
            keel_gc_root_pop(boot_rt, r_tn);
            tc_prev = (KeelObjTask *)keel_val_as_obj(boot_rt->temp_roots[r_prev]);
        }
        KeelSendBlob *tcb = keel_send_encode_val(boot_rt, keel_val_obj(&tc_prev->hdr), true, ebuf, sizeof(ebuf));
        CHECK(tcb != NULL && tc_prev->shared->outcome_encoded == 2u && tc_tail->shared->outcome_encoded == 2u,
              "astra-rereview#2 deep completed task chain exports iteratively");
        keel_send_blob_free(tcb);
        keel_gc_root_pop(boot_rt, tcm);
    }

    root->top_frame = NULL;
    keel_frame_free_rt(boot_rt, f);
    keel_sched_task_active_remove(boot_rt, root);
    boot_rt->current_task = NULL;
    boot_rt->root_task = NULL;
    keel_rt_destroy(boot_rt);
}

/* ============================================================================
 * Gamma Phase 3: Multi-Threaded Sharded Executor, Dedicated I/O Reactor,
 * Two-Phase Global Quiescence, async.pool, and Engineering Concurrency Traps
 * ============================================================================ */

#if !defined(__wasi__)

/* Trap 1: delayed remote producer (sleep_ms(25) + send) waking parked root (Astra #6) */
static int32_t fn_p3_delayed_producer(KeelRt *rt, KeelFrame *f) {
    /* slot 0: ch */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[1] = keel_val_int(25);
        int32_t sargs[1] = { 1 };
        st = keel_rt_async_io_op(rt, f, 2, "sleep_ms", sargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        f->hdr.slots[3] = keel_val_int(42);
        int32_t cargs[2] = { 0, 3 };
        st = keel_rt_channel_op(rt, f, 2, "send", cargs, 2, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        int32_t clargs[1] = { 0 };
        st = keel_rt_channel_op(rt, f, 2, "close", clargs, 1, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap1_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        st = keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 1);
        if (st != KEEL_OK) return st;
        int32_t caps[1] = { 0 };
        keel_rt_closure_make(rt, f, 1, 1, caps, 1);
        keel_rt_async_spawn(rt, f, 2, 1, 0);
        int32_t rargs[1] = { 0 };
        st = keel_rt_channel_op(rt, f, 3, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(keel_rt_tag_eq(f, 3, "Some") == 1, "p3 trap1 recv Some(42)");
        keel_rt_payload(rt, f, 4, 3, 0);
        CHECK(f->hdr.slots[4].tag == KEEL_VAL_INT && f->hdr.slots[4].payload == 42,
              "p3 trap1 delayed remote producer woke parked root with 42");
        int32_t jargs[1] = { 2 };
        st = keel_rt_task_op(rt, f, 5, "join", jargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        CHECK(keel_rt_tag_eq(f, 5, "Ok") == 1, "p3 trap1 producer join Ok");
        f->hdr.result = f->hdr.slots[4];
        return KEEL_STEP_DONE;
    }
}

/* Trap 2: Multi-shard ping-pong + Atomic + Mutex + interleaved cancel storm */
static int32_t fn_p3_mutex_inc(KeelRt *rt, KeelFrame *f) {
    /* slot 0: guard */
    int32_t gargs[1] = { 0 };
    keel_rt_mutex_op(rt, f, 1, "get", gargs, 1, 0, 0);
    f->hdr.slots[2] = keel_val_int(1);
    keel_rt_binary(rt, f, 3, "+", 1, 2, 0, 1);
    int32_t sargs[2] = { 0, 3 };
    keel_rt_mutex_op(rt, f, 4, "set", sargs, 2, 0, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_ping_worker(KeelRt *rt, KeelFrame *f) {
    /* slots 0: req_ch, 1: resp_ch, 2: atomic, 3: mutex */
    int32_t st;
    for (;;) {
        switch (f->hdr.pc) {
        case 0: {
            int32_t rargs[1] = { 0 };
            st = keel_rt_channel_op(rt, f, 4, "recv", rargs, 1, 0, 1);
            if (st != KEEL_OK) return st;
            /* fallthrough */
        }
        case 1: {
            if (keel_rt_tag_eq(f, 4, "None") == 1) {
                f->hdr.result = keel_val_unit();
                return KEEL_STEP_DONE;
            }
            keel_rt_payload(rt, f, 5, 4, 0);
            f->hdr.slots[6] = keel_val_int(1);
            int32_t aargs[2] = { 2, 6 };
            keel_rt_atomic_op(rt, f, 7, "fetch_add", aargs, 2, 0);
            keel_rt_closure_make(rt, f, 8, 1, NULL, 0); /* fn_p3_mutex_inc */
            int32_t margs[2] = { 3, 8 };
            st = keel_rt_mutex_op(rt, f, 7, "with_lock", margs, 2, 0, 2);
            if (st != KEEL_OK) return st;
            /* fallthrough */
        }
        case 2: {
            int32_t sargs[2] = { 1, 5 };
            st = keel_rt_channel_op(rt, f, 7, "send", sargs, 2, 0, 3);
            if (st != KEEL_OK) return st;
            /* fallthrough */
        }
        default:
            f->hdr.pc = 0;
            continue;
        }
    }
}

static int32_t fn_p3_cancel_victim(KeelRt *rt, KeelFrame *f) {
    /* slot 0: never_ch */
    int32_t rargs[1] = { 0 };
    int32_t st = keel_rt_channel_op(rt, f, 1, "recv", rargs, 1, 0, 1);
    if (st != KEEL_OK) return st;
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_trap2_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=req, 1=resp, 2=atomic, 3=mutex, 4=never_ch, 5=victim_task,
     *        6=i, 7=sum, 8=tmp, 9=tmp2, 10=list_of_workers */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 0);
        keel_rt_channel_op(rt, f, 1, "new", NULL, 0, 0, 0);
        f->hdr.slots[8] = keel_val_int(0);
        int32_t aa[1] = { 8 };
        keel_rt_atomic_op(rt, f, 2, "new", aa, 1, 0);
        int32_t ma[1] = { 8 };
        keel_rt_mutex_op(rt, f, 3, "new", ma, 1, 0, 0);
        keel_rt_channel_op(rt, f, 4, "new", NULL, 0, 0, 0);
        int32_t vcaps[1] = { 4 };
        keel_rt_closure_make(rt, f, 8, 3, vcaps, 1); /* fn_p3_cancel_victim */
        keel_rt_async_spawn(rt, f, 5, 8, 0);

        keel_rt_collection_new(rt, f, 10, 3); /* MutList[Task] */
        for (int w = 0; w < 6; w++) {
            int32_t wcaps[4] = { 0, 1, 2, 3 };
            keel_rt_closure_make(rt, f, 8, 2, wcaps, 4); /* fn_p3_ping_worker */
            keel_rt_async_spawn(rt, f, 9, 8, 0);
            int32_t pargs[2] = { 10, 9 };
            keel_rt_collection_op(rt, f, 8, "push", pargs, 2, 0, 0);
        }
        f->hdr.slots[6] = keel_val_int(0);
        f->hdr.slots[7] = keel_val_int(0);
        f->hdr.pc = 1;
        /* fallthrough */
    }
    case 1: {
        while (f->hdr.slots[6].payload < 200) {
            int64_t idx = f->hdr.slots[6].payload;
            if (idx == 50) {
                int32_t cargs[1] = { 5 };
                keel_rt_task_op(rt, f, 8, "cancel", cargs, 1, 0, 0);
            }
            f->hdr.slots[8] = keel_val_int(idx + 1);
            int32_t sargs[2] = { 0, 8 };
            f->hdr.slots[6] = keel_val_int(idx + 1);
            st = keel_rt_channel_op(rt, f, 9, "send", sargs, 2, 0, 1);
            if (st != KEEL_OK) return st;
        }
        int32_t clargs[1] = { 0 };
        keel_rt_channel_op(rt, f, 8, "close", clargs, 1, 0, 0);
        f->hdr.slots[6] = keel_val_int(0);
        f->hdr.pc = 2;
        /* fallthrough */
    }
    case 2: {
        while (f->hdr.slots[6].payload < 200) {
            int32_t rargs[1] = { 1 };
            st = keel_rt_channel_op(rt, f, 8, "recv", rargs, 1, 0, 3);
            if (st != KEEL_OK) return st;
            /* fallthrough to case 3 */
            CHECK(keel_rt_tag_eq(f, 8, "Some") == 1, "p3 trap2 resp Some");
            keel_rt_payload(rt, f, 9, 8, 0);
            f->hdr.slots[7] = keel_val_int(f->hdr.slots[7].payload + f->hdr.slots[9].payload);
            f->hdr.slots[6] = keel_val_int(f->hdr.slots[6].payload + 1);
        }
        f->hdr.pc = 4;
        goto trap2_join;
    }
    case 3: {
        CHECK(keel_rt_tag_eq(f, 8, "Some") == 1, "p3 trap2 resp Some (resumed)");
        keel_rt_payload(rt, f, 9, 8, 0);
        f->hdr.slots[7] = keel_val_int(f->hdr.slots[7].payload + f->hdr.slots[9].payload);
        f->hdr.slots[6] = keel_val_int(f->hdr.slots[6].payload + 1);
        f->hdr.pc = 2;
        return fn_p3_trap2_main(rt, f);
    }
    case 4:
    trap2_join: {
        int32_t jargs[1] = { 5 };
        st = keel_rt_task_op(rt, f, 8, "join", jargs, 1, 0, 5);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 5: {
        CHECK(keel_rt_tag_eq(f, 8, "Err") == 1, "p3 trap2 cancelled victim Err");
        f->hdr.slots[6] = keel_val_int(0);
        f->hdr.pc = 6;
        /* fallthrough */
    }
    case 6: {
        while (f->hdr.slots[6].payload < 6) {
            keel_rt_index(rt, f, 8, 10, 6, 0);
            f->hdr.slots[6] = keel_val_int(f->hdr.slots[6].payload + 1);
            int32_t jargs[1] = { 8 };
            st = keel_rt_task_op(rt, f, 9, "join", jargs, 1, 0, 6);
            if (st != KEEL_OK) return st;
        }
        int32_t alargs[1] = { 2 };
        keel_rt_atomic_op(rt, f, 8, "load", alargs, 1, 0);
        CHECK(f->hdr.slots[8].payload == 200, "p3 trap2 atomic count == 200");
        CHECK(f->hdr.slots[7].payload == 20100, "p3 trap2 ping-pong sum == 20100");
        KeelObjMutex *mx = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[3]);
        CHECK(mx && mx->shared && mx->shared->mode == (uint8_t)KEEL_MTX_VAL_SCALAR &&
              mx->shared->scalar_val.tag == KEEL_VAL_INT && mx->shared->scalar_val.payload == 200,
              "p3 trap2 mutex count == 200");
        f->hdr.result = f->hdr.slots[7];
        return KEEL_STEP_DONE;
    }
    default:
        return KEEL_STEP_DONE;
    }
}

/* Trap 3: True multi-shard global quiescence deadlock */
static int32_t fn_p3_deadlock_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 0);
        keel_rt_channel_op(rt, f, 1, "new", NULL, 0, 0, 0);
        int32_t c0[1] = { 0 };
        keel_rt_closure_make(rt, f, 2, 1, c0, 1); /* fn_p3_cancel_victim */
        keel_rt_async_spawn(rt, f, 3, 2, 0);
        int32_t c1[1] = { 1 };
        keel_rt_closure_make(rt, f, 2, 1, c1, 1);
        keel_rt_async_spawn(rt, f, 4, 2, 0);
        int32_t rargs[1] = { 0 };
        st = keel_rt_channel_op(rt, f, 5, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

/* Trap 4: Cancel-before-materialize + remote proxy scope failure + nested KeelSharedScope */
static int32_t fn_p3_noop_yield(KeelRt *rt, KeelFrame *f) {
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[0] = keel_val_int(7);
        int32_t st = keel_rt_async_await(rt, f, 1, 0, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = f->hdr.slots[1];
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_grandchild_defer(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic flag */
    f->hdr.slots[1] = keel_val_int(1);
    int32_t aa[2] = { 0, 1 };
    keel_rt_atomic_op(rt, f, 2, "fetch_add", aa, 2, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_grandchild_trace(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic flag, slot 1: started_ch, slot 2: block_ch */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        int32_t dcaps[1] = { 0 };
        keel_rt_closure_make(rt, f, 3, 6, dcaps, 1); /* fn_p3_grandchild_defer */
        keel_rt_defer_push(rt, f, 4, 3);
        f->hdr.slots[5] = keel_val_int(1);
        int32_t sargs[2] = { 1, 5 };
        st = keel_rt_channel_op(rt, f, 4, "send", sargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 2 };
        st = keel_rt_channel_op(rt, f, 4, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_grandchild_spawner(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic flag, slot 1: gate_ch, slot 2: started_ch */
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 3, "new", NULL, 0, 0, 0); /* block_ch */
        int32_t gcaps[3] = { 0, 2, 3 };
        keel_rt_closure_make(rt, f, 4, 2, gcaps, 3); /* fn_p3_grandchild_trace */
        keel_rt_async_spawn(rt, f, 5, 4, 0);
        int32_t sargs[2] = { 1, 0 };
        int32_t st = keel_rt_channel_op(rt, f, 4, "send", sargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_remote_boom(KeelRt *rt, KeelFrame *f) {
    /* slot 0: gate_ch */
    switch (f->hdr.pc) {
    case 0: {
        int32_t rargs[1] = { 0 };
        int32_t st = keel_rt_channel_op(rt, f, 1, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        keel_rt_lit_str(rt, f, 2, "remote-boom", 11);
        return keel_rt_panic(rt, f, 2, 0);
    }
}

static int32_t fn_p3_trap4_scope_body(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic flag, slot 1: scope (unused param) */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 2, "new", NULL, 0, 0, 0); /* gate_ch */
        keel_rt_channel_op(rt, f, 7, "new", NULL, 0, 0, 0); /* started_ch */
        int32_t scaps[3] = { 0, 2, 7 };
        keel_rt_closure_make(rt, f, 3, 3, scaps, 3); /* fn_p3_grandchild_spawner */
        keel_rt_async_spawn(rt, f, 4, 3, 0);
        int32_t bcaps[1] = { 2 };
        keel_rt_closure_make(rt, f, 3, 4, bcaps, 1); /* fn_p3_remote_boom */
        keel_rt_async_spawn(rt, f, 5, 3, 0);
        /* Wait for spawner AND grandchild to arm its defer before scope exits */
        int32_t jargs[1] = { 4 };
        st = keel_rt_task_op(rt, f, 6, "join", jargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 7 };
        st = keel_rt_channel_op(rt, f, 6, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        KeelObjTask *boom = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[5]);
        CHECK(boom && boom->hdr.kind == KEEL_OBJ_TASK && boom->is_remote_proxy && boom->shared,
              "p3 trap4b boom task is a remote proxy");
        if (boom && boom->hdr.kind == KEEL_OBJ_TASK && boom->shared &&
            keel_atomic_load_u32(&boom->shared->done) == 0u) {
            f->hdr.slots[8] = keel_val_unit();
            return keel_rt_async_await(rt, f, 6, 8, 0, 2);
        }
        CHECK(!boom || boom->hdr.kind != KEEL_OBJ_TASK || !boom->shared ||
              keel_atomic_load_u32(&boom->shared->joined) == 0u,
              "p3 trap4b boom task remained unjoined before scope drain");
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_int(123);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap4_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=list, 1=i, 2=tmp, 3=tmp2, 4=atomic, 5=scope_res, 6=err */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        /* 4a: 16 cancel-before-materialize tasks */
        keel_rt_collection_new(rt, f, 0, 3); /* MutList[Task] */
        for (int i = 0; i < 16; i++) {
            keel_rt_closure_make(rt, f, 2, 1, NULL, 0); /* fn_p3_noop_yield */
            keel_rt_async_spawn(rt, f, 3, 2, 0);
            int32_t cargs[1] = { 3 };
            keel_rt_task_op(rt, f, 2, "cancel", cargs, 1, 0, 0);
            int32_t pargs[2] = { 0, 3 };
            keel_rt_collection_op(rt, f, 2, "push", pargs, 2, 0, 0);
        }
        f->hdr.slots[1] = keel_val_int(0);
        f->hdr.pc = 1;
        /* fallthrough */
    }
    case 1: {
        while (f->hdr.slots[1].payload < 16) {
            keel_rt_index(rt, f, 2, 0, 1, 0);
            f->hdr.slots[1] = keel_val_int(f->hdr.slots[1].payload + 1);
            int32_t jargs[1] = { 2 };
            st = keel_rt_task_op(rt, f, 3, "join", jargs, 1, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* 4b: remote proxy failure + grandchild KeelSharedScope drain */
        CHECK(rt->exec && rt->exec->shard_count == 4u,
              "p3 trap4b expects 4 executor shards");
        if (rt->exec && rt->exec->shard_count == 4u) {
            keel_atomic_store_u32(&rt->exec->spawn_rr, 1u);
        }
        f->hdr.slots[2] = keel_val_int(0);
        int32_t aa[1] = { 2 };
        keel_rt_atomic_op(rt, f, 4, "new", aa, 1, 0);
        keel_rt_recover_enter(rt, f, 2, 3, 6);
        int32_t caps[1] = { 4 };
        keel_rt_closure_make(rt, f, 3, 5, caps, 1); /* fn_p3_trap4_scope_body */
        st = keel_rt_async_scope(rt, f, 5, 3, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        CHECK(false, "p3 trap4 scope must propagate remote-boom");
        return KEEL_STEP_DONE;
    case 3: {
        keel_rt_field_get(rt, f, 2, 6, "primary", 0);
        KeelObjString *prim = (KeelObjString *)keel_val_as_obj(f->hdr.slots[2]);
        CHECK(prim && strcmp(prim->data, "remote-boom") == 0,
              "p3 trap4 async.scope propagated remote proxy failure 'remote-boom'");
        int32_t la[1] = { 4 };
        keel_rt_atomic_op(rt, f, 3, "load", la, 1, 0);
        CHECK(f->hdr.slots[3].payload == 1,
              "p3 trap4 grandchild spawned into shared scope ran and drained");
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    default:
        return KEEL_STEP_DONE;
    }
}

/* Trap 5: Reactor paged slot boundary (>270 sockets) + concurrent close-vs-read race + stale handle */
static int32_t fn_p3_reader_task(KeelRt *rt, KeelFrame *f) {
    /* slot 0: stream handle, slot 1: atomic done */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[2] = keel_val_int(64);
        int32_t rargs[2] = { 0, 2 };
        st = keel_rt_async_io_op(rt, f, 3, "tcp_read", rargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default: {
        f->hdr.slots[4] = keel_val_int(1);
        int32_t aa[2] = { 1, 4 };
        keel_rt_atomic_op(rt, f, 5, "fetch_add", aa, 2, 0);
        f->hdr.result = f->hdr.slots[3];
        return KEEL_STEP_DONE;
    }
    }
}

static int32_t fn_p3_closer_task(KeelRt *rt, KeelFrame *f) {
    /* slot 0: stream handle */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[1] = keel_val_int(15);
        int32_t sargs[1] = { 1 };
        st = keel_rt_async_io_op(rt, f, 2, "sleep_ms", sargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default: {
        int32_t cargs[1] = { 0 };
        keel_rt_io_op(rt, f, 2, "net_close", cargs, 1, 0);
        f->hdr.result = f->hdr.slots[2];
        return KEEL_STEP_DONE;
    }
    }
}

static int32_t fn_p3_trap5_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=list_of_handles, 1=host, 2=port0, 3=tmp, 4=tmp2, 5=listener,
     *        6=client, 7=server, 8=atomic, 9=t_read, 10=t_close, 11=old_h */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        /* 5a: Open 270 TCP listeners across the 256-slot page boundary */
        keel_rt_collection_new(rt, f, 0, 10); /* MutList[Int] */
        keel_rt_lit_str(rt, f, 1, "127.0.0.1", 9);
        f->hdr.slots[2] = keel_val_int(0);
        for (int i = 0; i < 270; i++) {
            int32_t largs[2] = { 1, 2 };
            st = keel_rt_async_io_op(rt, f, 3, "tcp_listen", largs, 2, 0, 0);
            CHECK(st == KEEL_OK && keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 tcp_listen page boundary");
            keel_rt_payload(rt, f, 4, 3, 0);
            if (i == 0 || i == 269) {
                int32_t aargs[1] = { 4 };
                keel_rt_io_op(rt, f, 3, "net_local_addr", aargs, 1, 0);
                CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 net_local_addr on page 0 & page 1");
            }
            int32_t pargs[2] = { 0, 4 };
            keel_rt_collection_op(rt, f, 3, "push", pargs, 2, 0, 0);
        }
        /* Close all 270 listeners */
        for (int i = 0; i < 270; i++) {
            f->hdr.slots[3] = keel_val_int(i);
            keel_rt_index(rt, f, 4, 0, 3, 0);
            int32_t cargs[1] = { 4 };
            keel_rt_io_op(rt, f, 3, "net_close", cargs, 1, 0);
            CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 close paged listener");
        }
        /* 5b: Concurrent tcp_read vs net_close across shards + stale handle rejection */
        int32_t largs[2] = { 1, 2 };
        keel_rt_async_io_op(rt, f, 3, "tcp_listen", largs, 2, 0, 0);
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 race listener Ok");
        keel_rt_payload(rt, f, 5, 3, 0); /* listener handle */
        int32_t laargs[1] = { 5 };
        keel_rt_io_op(rt, f, 3, "net_local_addr", laargs, 1, 0);
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 race listener addr Ok");
        keel_rt_payload(rt, f, 4, 3, 0); /* (ip, port) */
        keel_rt_tuple_get(rt, f, 2, 4, 1); /* port */
        int32_t cnargs[2] = { 1, 2 };
        st = keel_rt_async_io_op(rt, f, 3, "tcp_connect", cnargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 tcp_connect Ok");
        keel_rt_payload(rt, f, 6, 3, 0); /* client handle */
        int32_t acargs[1] = { 5 };
        st = keel_rt_async_io_op(rt, f, 3, "tcp_accept", acargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 tcp_accept Ok");
        keel_rt_payload(rt, f, 4, 3, 0); /* (stream_handle, peer_ip, peer_port) */
        keel_rt_tuple_get(rt, f, 7, 4, 0); /* server stream handle */
        f->hdr.slots[11] = f->hdr.slots[7]; /* remember old server handle */
        f->hdr.slots[3] = keel_val_int(0);
        int32_t aa[1] = { 3 };
        keel_rt_atomic_op(rt, f, 8, "new", aa, 1, 0);
        int32_t rcaps[2] = { 7, 8 };
        keel_rt_closure_make(rt, f, 3, 1, rcaps, 2); /* fn_p3_reader_task */
        keel_rt_async_spawn(rt, f, 9, 3, 0);
        int32_t ccaps[1] = { 7 };
        keel_rt_closure_make(rt, f, 3, 2, ccaps, 1); /* fn_p3_closer_task */
        keel_rt_async_spawn(rt, f, 10, 3, 0);
        int32_t j0[1] = { 9 };
        st = keel_rt_task_op(rt, f, 3, "join", j0, 1, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 reader task finished without hang");
        int32_t j1[1] = { 10 };
        st = keel_rt_task_op(rt, f, 3, "join", j1, 1, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4: {
        /* Open a fresh listener (reuses closed slot with bumped generation) and verify old handle rejected */
        f->hdr.slots[2] = keel_val_int(0);
        int32_t largs[2] = { 1, 2 };
        keel_rt_async_io_op(rt, f, 3, "tcp_listen", largs, 2, 0, 0);
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 reused slot listener Ok");
        keel_rt_payload(rt, f, 4, 3, 0); /* fresh handle */
        int32_t stale_args[1] = { 11 };
        keel_rt_io_op(rt, f, 3, "net_close", stale_args, 1, 0);
        CHECK(keel_rt_tag_eq(f, 3, "Err") == 1, "p3 trap5 stale handle rejected by generation tag");
        /* Astra L1: zero-length tcp_write on closed/stale handle must return Err, not Ok(0). */
        keel_rt_lit_bytes(rt, f, 2, (const uint8_t *)"", 0);
        int32_t zw_args[2] = { 11, 2 };
        st = keel_rt_async_io_op(rt, f, 3, "tcp_write", zw_args, 2, 0, 0);
        CHECK(st == KEEL_OK && keel_rt_tag_eq(f, 3, "Err") == 1,
              "p3 trap5 zero-length tcp_write on closed handle rejected (L1)");
        int32_t fresh_addr[1] = { 4 };
        keel_rt_io_op(rt, f, 3, "net_local_addr", fresh_addr, 1, 0);
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap5 fresh listener unaffected by stale close");
        /* Cleanup remaining handles */
        int32_t cl0[1] = { 4 };
        keel_rt_io_op(rt, f, 3, "net_close", cl0, 1, 0);
        int32_t cl1[1] = { 6 };
        keel_rt_io_op(rt, f, 3, "net_close", cl1, 1, 0);
        int32_t cl2[1] = { 5 };
        keel_rt_io_op(rt, f, 3, "net_close", cl2, 1, 0);
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    default:
        return KEEL_STEP_DONE;
    }
}

/* Trap 6: async.pool Option B (validation, nested pools, outer shared handles, concurrent par.map) */
static int32_t fn_p3_pool_bad_body(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic, slot 1: scope */
    f->hdr.slots[2] = keel_val_int(1);
    int32_t aa[2] = { 0, 2 };
    keel_rt_atomic_op(rt, f, 3, "fetch_add", aa, 2, 0);
    f->hdr.result = keel_val_int(999);
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_par_double(KeelRt *rt, KeelFrame *f) {
    /* slot 0: x */
    (void)rt;
    f->hdr.slots[1] = keel_val_int(f->hdr.slots[0].payload * 2);
    f->hdr.result = f->hdr.slots[1];
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_pool_worker_par(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic, slot 1: ch */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[2] = keel_val_int(1);
        f->hdr.slots[3] = keel_val_int(2);
        f->hdr.slots[4] = keel_val_int(3);
        int32_t lslots[3] = { 2, 3, 4 };
        keel_rt_list_make_typed(rt, f, 5, 8, lslots, 3); /* List[Int] */
        keel_rt_closure_make(rt, f, 6, 2, NULL, 0); /* fn_p3_par_double */
        st = keel_rt_par_map(rt, f, 7, 5, 6, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        KeelObjList *out = (KeelObjList *)keel_val_as_obj(f->hdr.slots[7]);
        int64_t sum = 0;
        if (out) {
            for (size_t i = 0; i < out->len; i++) sum += keel_list_get(out, i).payload;
        }
        f->hdr.slots[2] = keel_val_int(sum);
        int32_t aa[2] = { 0, 2 };
        keel_rt_atomic_op(rt, f, 3, "fetch_add", aa, 2, 0);
        int32_t sargs[2] = { 1, 2 };
        st = keel_rt_channel_op(rt, f, 3, "send", sargs, 2, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = f->hdr.slots[2];
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_inner_pool_body(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic, slot 1: ch, slot 2: scope */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        int32_t caps[2] = { 0, 1 };
        keel_rt_closure_make(rt, f, 3, 3, caps, 2); /* fn_p3_pool_worker_par */
        keel_rt_async_spawn(rt, f, 4, 3, 0);
        keel_rt_closure_make(rt, f, 3, 3, caps, 2);
        keel_rt_async_spawn(rt, f, 5, 3, 0);
        int32_t j0[1] = { 4 };
        st = keel_rt_task_op(rt, f, 6, "join", j0, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t j1[1] = { 5 };
        st = keel_rt_task_op(rt, f, 6, "join", j1, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_int(24);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_plain_inner_scope(KeelRt *rt, KeelFrame *f) {
    (void)rt;
    f->hdr.result = keel_val_int(7);
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_pool1_child(KeelRt *rt, KeelFrame *f) {
    /* Verify async.pool(1) child runs on owner shard (shard_id == 0) */
    f->hdr.result = keel_val_int((int64_t)rt->shard_id);
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_pool1_body(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_closure_make(rt, f, 1, 7, NULL, 0); /* fn_p3_pool1_child */
        keel_rt_async_spawn(rt, f, 2, 1, 0);
        int32_t jargs[1] = { 2 };
        st = keel_rt_task_op(rt, f, 3, "join", jargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        CHECK(keel_rt_tag_eq(f, 3, "Ok") == 1, "p3 trap6 pool(1) child join Ok");
        keel_rt_payload(rt, f, 4, 3, 0);
        CHECK(f->hdr.slots[4].payload == 0, "p3 trap6 pool(1) stays on owner shard (Astra #5)");
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_outer_pool_body(KeelRt *rt, KeelFrame *f) {
    /* slot 0: atomic, slot 1: ch, slot 2: scope */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        /* Astra #4: plain async.scope inside async.pool must preserve outer active_pool. */
        keel_rt_closure_make(rt, f, 8, 6, NULL, 0); /* fn_p3_plain_inner_scope */
        st = keel_rt_async_scope(rt, f, 9, 8, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(f->hdr.slots[9].payload == 7, "p3 trap6 plain inner async.scope returned 7");
        CHECK(rt->current_task->active_pool != NULL && rt->current_task->active_pool->shard_count >= 2u,
              "p3 trap6 exiting plain async.scope preserved enclosing async.pool (Astra #4)");
        int32_t caps[2] = { 0, 1 };
        keel_rt_closure_make(rt, f, 3, 3, caps, 2); /* fn_p3_pool_worker_par */
        keel_rt_async_spawn(rt, f, 4, 3, 0);
        /* Nested async.pool(2, ...) inside async.pool(4, ...) */
        f->hdr.slots[5] = keel_val_int(2);
        keel_rt_closure_make(rt, f, 6, 4, caps, 2); /* fn_p3_inner_pool_body */
        st = keel_sched_async_pool(rt, f, 7, 5, 6, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        CHECK(f->hdr.slots[7].payload == 24, "p3 trap6 nested inner pool returned 24");
        /* Nested async.pool(1, ...) must stay on owner shard (Astra #5). */
        f->hdr.slots[5] = keel_val_int(1);
        keel_rt_closure_make(rt, f, 6, 8, NULL, 0); /* fn_p3_pool1_body */
        st = keel_sched_async_pool(rt, f, 9, 5, 6, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        CHECK(f->hdr.slots[9].payload == 1, "p3 trap6 nested pool(1) returned 1");
        int32_t j0[1] = { 4 };
        st = keel_rt_task_op(rt, f, 8, "join", j0, 1, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_int(36);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap6_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=atomic_bad, 1=atomic_sum, 2=ch, 3=threads, 4=cb, 5=res, 6=err */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[5] = keel_val_int(0);
        int32_t a0[1] = { 5 };
        keel_rt_atomic_op(rt, f, 0, "new", a0, 1, 0);
        keel_rt_atomic_op(rt, f, 1, "new", a0, 1, 0);
        keel_rt_channel_op(rt, f, 2, "new", NULL, 0, 0, 0);
        /* 6a: threads = 0 panics before body runs */
        keel_rt_recover_enter(rt, f, 5, 2, 6);
        f->hdr.slots[3] = keel_val_int(0);
        int32_t bcaps[1] = { 0 };
        keel_rt_closure_make(rt, f, 4, 1, bcaps, 1); /* fn_p3_pool_bad_body */
        st = keel_sched_async_pool(rt, f, 5, 3, 4, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        CHECK(false, "p3 trap6 threads=0 must panic");
        return KEEL_STEP_DONE;
    case 2: {
        keel_rt_field_get(rt, f, 5, 6, "primary", 0);
        KeelObjString *prim = (KeelObjString *)keel_val_as_obj(f->hdr.slots[5]);
        CHECK(prim && strcmp(prim->data, "async.pool requires threads >= 1") == 0,
              "p3 trap6 threads=0 panic message exact");
        /* 6b: threads = -3 panics before body runs */
        keel_rt_recover_enter(rt, f, 5, 4, 6);
        f->hdr.slots[3] = keel_val_int(-3);
        int32_t bcaps[1] = { 0 };
        keel_rt_closure_make(rt, f, 4, 1, bcaps, 1);
        st = keel_sched_async_pool(rt, f, 5, 3, 4, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3:
        CHECK(false, "p3 trap6 threads=-3 must panic");
        return KEEL_STEP_DONE;
    case 4: {
        int32_t la[1] = { 0 };
        keel_rt_atomic_op(rt, f, 5, "load", la, 1, 0);
        CHECK(f->hdr.slots[5].payload == 0, "p3 trap6 invalid threads did not invoke body");
        /* 6c: outer async.pool(4) + nested async.pool(2) + concurrent par.map */
        f->hdr.slots[3] = keel_val_int(4);
        int32_t ocaps[2] = { 1, 2 };
        keel_rt_closure_make(rt, f, 4, 5, ocaps, 2); /* fn_p3_outer_pool_body */
        st = keel_sched_async_pool(rt, f, 5, 3, 4, 0, 5);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default: {
        CHECK(f->hdr.slots[5].payload == 36, "p3 trap6 outer pool returned 36");
        int32_t la[1] = { 1 };
        keel_rt_atomic_op(rt, f, 5, "load", la, 1, 0);
        CHECK(f->hdr.slots[5].payload == 36, "p3 trap6 3 concurrent par.map tasks summed to 36");
        f->hdr.result = f->hdr.slots[5];
        return KEEL_STEP_DONE;
    }
    }
}

/* Trap 7a: Cross-shard trace + capture_output merge */
static int32_t fn_p3_log_worker(KeelRt *rt, KeelFrame *f) {
    /* slot 0: msg str */
    keel_rt_trace(rt, f, 1, 0);
    int32_t pargs[1] = { 0 };
    keel_rt_io_op(rt, f, 1, "println", pargs, 1, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_trap7_logs_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_collection_new(rt, f, 0, 3);
        const char *msgs[4] = { "shard-log-0", "shard-log-1", "shard-log-2", "shard-log-3" };
        for (int i = 0; i < 4; i++) {
            keel_rt_lit_str(rt, f, 1, msgs[i], (int32_t)strlen(msgs[i]));
            int32_t caps[1] = { 1 };
            keel_rt_closure_make(rt, f, 2, 1, caps, 1); /* fn_p3_log_worker */
            keel_rt_async_spawn(rt, f, 3, 2, 0);
            int32_t pargs[2] = { 0, 3 };
            keel_rt_collection_op(rt, f, 2, "push", pargs, 2, 0, 0);
        }
        f->hdr.slots[4] = keel_val_int(0);
        f->hdr.pc = 1;
        /* fallthrough */
    }
    case 1: {
        while (f->hdr.slots[4].payload < 4) {
            keel_rt_index(rt, f, 2, 0, 4, 0);
            f->hdr.slots[4] = keel_val_int(f->hdr.slots[4].payload + 1);
            int32_t jargs[1] = { 2 };
            st = keel_rt_task_op(rt, f, 3, "join", jargs, 1, 0, 1);
            if (st != KEEL_OK) return st;
        }
        f->hdr.result = keel_val_int(4);
        return KEEL_STEP_DONE;
    }
    default:
        return KEEL_STEP_DONE;
    }
}

/* Trap 7b: Astra #11 shared-handle cycle memory budget fail-closed panic */
static int32_t fn_p3_mutex_set_peer(KeelRt *rt, KeelFrame *f) {
    /* slot 0: peer_mutex (captured), slot 1: guard */
    int32_t sargs[2] = { 1, 0 };
    keel_rt_mutex_op(rt, f, 2, "set", sargs, 2, 0, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_trap7_budget_main(KeelRt *rt, KeelFrame *f) {
    /* Repeatedly build Mutex <-> Mutex cycles until shared_max_bytes trips */
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        f->hdr.slots[0] = keel_val_int(0);
        f->hdr.pc = 1;
        /* fallthrough */
    case 1:
        while (f->hdr.slots[0].payload < 128) {
            f->hdr.slots[1] = keel_val_int(0);
            int32_t ma[1] = { 1 };
            st = keel_rt_mutex_op(rt, f, 2, "new", ma, 1, 0, 1);
            if (st != KEEL_OK) return st;
            st = keel_rt_mutex_op(rt, f, 3, "new", ma, 1, 0, 1);
            if (st != KEEL_OK) return st;
            int32_t c0[1] = { 3 };
            keel_rt_closure_make(rt, f, 4, 1, c0, 1); /* fn_p3_mutex_set_peer */
            int32_t w0[2] = { 2, 4 };
            st = keel_rt_mutex_op(rt, f, 5, "with_lock", w0, 2, 0, 2);
            if (st != KEEL_OK) return st;
            /* fallthrough to case 2 */
            goto p3_b2;
        }
        f->hdr.result = keel_val_int(0);
        return KEEL_STEP_DONE;
    case 2:
    p3_b2: {
        int32_t c1[1] = { 2 };
        keel_rt_closure_make(rt, f, 4, 1, c1, 1);
        int32_t w1[2] = { 3, 4 };
        f->hdr.slots[0] = keel_val_int(f->hdr.slots[0].payload + 1);
        st = keel_rt_mutex_op(rt, f, 5, "with_lock", w1, 2, 0, 1);
        if (st != KEEL_OK) return st;
        f->hdr.pc = 1;
        return fn_p3_trap7_budget_main(rt, f);
    }
    default:
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8_desc_local(KeelRt *rt, KeelFrame *f) {
    /* slot 0: drained, slot 1: desc_local_shard */
    f->hdr.slots[2] = keel_val_int((int64_t)rt->shard_id);
    int32_t sa[2] = { 1, 2 };
    keel_rt_atomic_op(rt, f, 3, "store", sa, 2, 0);
    int32_t dcaps[1] = { 0 };
    keel_rt_closure_make(rt, f, 3, 6, dcaps, 1); /* fn_p3_grandchild_defer */
    keel_rt_defer_push(rt, f, 4, 3);
    keel_rt_lit_str(rt, f, 5, "desc-local-boom", 15);
    return keel_rt_panic(rt, f, 5, 0);
}

static int32_t fn_p3_trap8_desc_remote(KeelRt *rt, KeelFrame *f) {
    /* slot 0: drained, slot 1: desc_remote_shard, slot 2: ready_ch, slot 3: block_ch */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[4] = keel_val_int((int64_t)rt->shard_id);
        int32_t sa[2] = { 1, 4 };
        keel_rt_atomic_op(rt, f, 5, "store", sa, 2, 0);
        int32_t dcaps[1] = { 0 };
        keel_rt_closure_make(rt, f, 5, 6, dcaps, 1); /* fn_p3_grandchild_defer */
        keel_rt_defer_push(rt, f, 6, 5);
        f->hdr.slots[7] = keel_val_int(1);
        int32_t sargs[2] = { 2, 7 };
        st = keel_rt_channel_op(rt, f, 6, "send", sargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 3 };
        st = keel_rt_channel_op(rt, f, 6, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8_hop_root(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=drained, 1=hop2_shard, 2=desc_remote_shard, 3=desc_local_shard,
     *        4=ready_ch, 5=task_ch, 6=block_ch */
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[7] = keel_val_int((int64_t)rt->shard_id);
        int32_t sa[2] = { 1, 7 };
        keel_rt_atomic_op(rt, f, 8, "store", sa, 2, 0);
        int32_t rcaps[4] = { 0, 2, 4, 6 };
        keel_rt_closure_make(rt, f, 8, 4, rcaps, 4); /* fn_p3_trap8_desc_remote (rr=3 -> worker 1) */
        keel_rt_async_spawn(rt, f, 9, 8, 0);
        int32_t lcaps[2] = { 0, 3 };
        keel_rt_closure_make(rt, f, 8, 5, lcaps, 2); /* fn_p3_trap8_desc_local (rr=4 -> root 0) */
        keel_rt_async_spawn(rt, f, 9, 8, 0);
        KeelObjTask *local = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[9]);
        CHECK(local && local->hdr.kind == KEEL_OBJ_TASK &&
              !local->is_remote_proxy && local->shared &&
              keel_atomic_load_u32(&local->shared->exported) == 1u,
              "p3 trap8 imported local spawn exported before channel send");
        int32_t sargs[2] = { 5, 9 };
        int32_t st = keel_rt_channel_op(rt, f, 8, "send", sargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8_hop_worker(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=drained, 1=hop1_shard, 2=hop2_shard, 3=desc_remote_shard,
     *        4=desc_local_shard, 5=ready_ch, 6=task_ch, 7=block_ch */
    f->hdr.slots[8] = keel_val_int((int64_t)rt->shard_id);
    int32_t sa[2] = { 1, 8 };
    keel_rt_atomic_op(rt, f, 9, "store", sa, 2, 0);
    int32_t hcaps[7] = { 0, 2, 3, 4, 5, 6, 7 };
    keel_rt_closure_make(rt, f, 9, 3, hcaps, 7); /* fn_p3_trap8_hop_root (rr=2 -> root 0) */
    keel_rt_async_spawn(rt, f, 10, 9, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_trap8_scope_body(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=drained, 1=hop1_shard, 2=hop2_shard, 3=desc_remote_shard,
     *        4=desc_local_shard, 5=scope (unused) */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 6, "new", NULL, 0, 0, 0); /* ready_ch */
        keel_rt_channel_op(rt, f, 7, "new", NULL, 0, 0, 0); /* task_ch */
        keel_rt_channel_op(rt, f, 8, "new", NULL, 0, 0, 0); /* block_ch */
        int32_t wcaps[8] = { 0, 1, 2, 3, 4, 6, 7, 8 };
        keel_rt_closure_make(rt, f, 9, 2, wcaps, 8); /* fn_p3_trap8_hop_worker (rr=1 -> worker 1) */
        keel_rt_async_spawn(rt, f, 10, 9, 0);
        int32_t rargs[1] = { 6 };
        st = keel_rt_channel_op(rt, f, 11, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 7 };
        st = keel_rt_channel_op(rt, f, 11, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        KeelObjVariant *opt = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[11]);
        KeelObjTask *desc_local = (opt && opt->hdr.kind == KEEL_OBJ_VARIANT && opt->len == 1u)
            ? (KeelObjTask *)keel_val_as_obj(opt->items[0]) : NULL;
        CHECK(desc_local && desc_local->hdr.kind == KEEL_OBJ_TASK &&
              desc_local->is_remote_proxy && desc_local->shared,
              "p3 trap8 desc_local received over channel is a proxy");
        if (desc_local && desc_local->hdr.kind == KEEL_OBJ_TASK && desc_local->shared &&
            keel_atomic_load_u32(&desc_local->shared->done) == 0u) {
            f->hdr.slots[9] = keel_val_unit();
            return keel_rt_async_await(rt, f, 12, 9, 0, 2);
        }
        CHECK(!desc_local || desc_local->hdr.kind != KEEL_OBJ_TASK || !desc_local->shared ||
              keel_atomic_load_u32(&desc_local->shared->joined) == 0u,
              "p3 trap8 desc_local remained unjoined before scope drain");
        int32_t jargs[1] = { 10 };
        st = keel_rt_task_op(rt, f, 12, "join", jargs, 1, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default:
        f->hdr.result = keel_val_int(99);
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=drained, 1=hop1_shard, 2=hop2_shard, 3=desc_remote_shard,
     *        4=desc_local_shard, 5=tmp, 6=scope_res, 7=err, 8=tmp2 */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[5] = keel_val_int(0);
        int32_t a0[1] = { 5 };
        keel_rt_atomic_op(rt, f, 0, "new", a0, 1, 0);
        f->hdr.slots[5] = keel_val_int(-1);
        keel_rt_atomic_op(rt, f, 1, "new", a0, 1, 0);
        keel_rt_atomic_op(rt, f, 2, "new", a0, 1, 0);
        keel_rt_atomic_op(rt, f, 3, "new", a0, 1, 0);
        keel_rt_atomic_op(rt, f, 4, "new", a0, 1, 0);
        keel_rt_recover_enter(rt, f, 5, 2, 7);
        int32_t caps[5] = { 0, 1, 2, 3, 4 };
        keel_rt_closure_make(rt, f, 5, 1, caps, 5); /* fn_p3_trap8_scope_body */
        st = keel_rt_async_scope(rt, f, 6, 5, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        CHECK(false, "p3 trap8 scope must propagate desc-local-boom");
        return KEEL_STEP_DONE;
    case 2: {
        keel_rt_field_get(rt, f, 5, 7, "primary", 0);
        KeelObjString *prim = (KeelObjString *)keel_val_as_obj(f->hdr.slots[5]);
        CHECK(prim && strcmp(prim->data, "desc-local-boom") == 0,
              "p3 trap8 propagated local descendant panic from imported root wrapper");
        int32_t la0[1] = { 0 };
        keel_rt_atomic_op(rt, f, 8, "load", la0, 1, 0);
        CHECK(f->hdr.slots[8].payload == 2,
              "p3 trap8 drained both remote and local descendants via shared scope");
        int32_t la1[1] = { 1 };
        keel_rt_atomic_op(rt, f, 8, "load", la1, 1, 0);
        CHECK(f->hdr.slots[8].payload == 1, "p3 trap8 hop1 ran on worker shard 1");
        int32_t la2[1] = { 2 };
        keel_rt_atomic_op(rt, f, 8, "load", la2, 1, 0);
        CHECK(f->hdr.slots[8].payload == 0, "p3 trap8 hop2 ran on root shard 0");
        int32_t la3[1] = { 3 };
        keel_rt_atomic_op(rt, f, 8, "load", la3, 1, 0);
        CHECK(f->hdr.slots[8].payload == 1, "p3 trap8 desc_remote ran on worker shard 1");
        int32_t la4[1] = { 4 };
        keel_rt_atomic_op(rt, f, 8, "load", la4, 1, 0);
        CHECK(f->hdr.slots[8].payload == 0, "p3 trap8 desc_local ran on root shard 0");
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    default:
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8b_spawner(KeelRt *rt, KeelFrame *f) {
    /* slot 0: count */
    int32_t caps[1] = { 0 };
    keel_rt_closure_make(rt, f, 1, 2, caps, 1); /* fn_p3_grandchild_defer (queued in sc->shared) */
    keel_rt_async_spawn(rt, f, 2, 1, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_p3_trap8b_scope_body(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=count, 1=before_major, 2=scope (unused), 3=tmp_cl, 4=tmp_task, 5=tmp_val */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        for (int i = 0; i < 7; i++) {
            keel_atomic_store_u32(&rt->exec->spawn_rr, 0u);
            int32_t caps[1] = { 0 };
            keel_rt_closure_make(rt, f, 3, 2, caps, 1); /* fn_p3_grandchild_defer */
            keel_rt_async_spawn(rt, f, 4, 3, 0);
        }
        CHECK(rt->exec && rt->exec->shard_count == 2u,
              "p3 trap8b expects 2 executor shards");
        keel_atomic_store_u32(&rt->exec->spawn_rr, 1u);
        int32_t caps[1] = { 0 };
        keel_rt_closure_make(rt, f, 3, 3, caps, 1); /* fn_p3_trap8b_spawner (8th entry in sc->tasks) */
        keel_rt_async_spawn(rt, f, 4, 3, 0);
        KeelObjTask *remote = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[4]);
        CHECK(remote && remote->hdr.kind == KEEL_OBJ_TASK && remote->is_remote_proxy && remote->shared,
              "p3 trap8b spawner dispatched to worker shard");
        int32_t jargs[1] = { 4 };
        st = keel_rt_task_op(rt, f, 5, "join", jargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t lc[1] = { 0 };
        keel_rt_atomic_op(rt, f, 5, "load", lc, 1, 0);
        if (f->hdr.slots[5].payload < 8) {
            f->hdr.slots[3] = keel_val_unit();
            return keel_rt_async_await(rt, f, 5, 3, 0, 1);
        }
        KeelObjScope *sc = rt->current_task ? rt->current_task->scope : NULL;
        CHECK(sc && sc->len == 8u && sc->tasks && sc->tasks->cap == 8u,
              "p3 trap8b owning scope task array is exactly full at cap 8");
        size_t shared_len = 0u;
        if (sc && sc->shared) {
            keel_os_lock_acquire(sc->shared->os_lock);
            shared_len = sc->shared->len;
            keel_os_lock_release(sc->shared->os_lock);
        }
        CHECK(shared_len == 1u,
              "p3 trap8b grandchild waiting in shared scope before cap 8->16 grow");
        /* Prime nursery with a live young object, then set threshold to old_bytes + 1
         * so keel_wrap_shared_task's old-gen alloc crosses the threshold WITHOUT firing
         * major GC early, and scope_add_task_rooted's stressed keel_alloc_val_array(16)
         * fires keel_gc_minor -> keel_gc_major RIGHT while proxy must remain rooted. */
        rt->gc_stress_enabled = true;
        KeelObjValArray *primer = keel_alloc_val_array(rt, 1);
        f->hdr.slots[5] = keel_val_int((int64_t)rt->gc_stats.major_gcs);
        int32_t sa[2] = { 1, 5 };
        keel_rt_atomic_op(rt, f, 5, "store", sa, 2, 0);
        rt->major_threshold = rt->old_bytes + 1u;
        f->hdr.result = keel_val_obj(&primer->hdr);
        return KEEL_STEP_DONE;
    }
    default:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
}

static int32_t fn_p3_trap8b_main(KeelRt *rt, KeelFrame *f) {
    /* slots: 0=count, 1=before_major, 2=tmp, 3=scope_res */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[2] = keel_val_int(0);
        int32_t a0[1] = { 2 };
        keel_rt_atomic_op(rt, f, 0, "new", a0, 1, 0);
        keel_rt_atomic_op(rt, f, 1, "new", a0, 1, 0);
        int32_t caps[2] = { 0, 1 };
        keel_rt_closure_make(rt, f, 2, 1, caps, 2); /* fn_p3_trap8b_scope_body */
        st = keel_rt_async_scope(rt, f, 3, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    default: {
        int32_t lc[1] = { 0 };
        keel_rt_atomic_op(rt, f, 2, "load", lc, 1, 0);
        CHECK(f->hdr.slots[2].payload == 8,
              "p3 trap8b all 7 local + 1 imported remote grandchild ran and drained");
        int32_t lb[1] = { 1 };
        keel_rt_atomic_op(rt, f, 2, "load", lb, 1, 0);
        CHECK(rt->gc_stats.major_gcs > (uint64_t)f->hdr.slots[2].payload,
              "p3 trap8b triggered major GC during imported-proxy array growth");
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    }
}

#endif /* !__wasi__ */

void test_gamma_phase3(void) {
#if !defined(__wasi__)
    static const int32_t p0[1] = { 0 };
    static const int32_t p01[2] = { 0, 1 };
    static const int32_t p012[3] = { 0, 1, 2 };
    static const int32_t p0123[4] = { 0, 1, 2, 3 };

    /* Trap 1: Delayed remote producer waking parked root (Astra #6) */
    {
        static const KeelFnDesc fns[] = {
            { "main",     fn_p3_trap1_main,       0, NULL, 8, 0 },
            { "producer", fn_p3_delayed_producer, 1, p0,   6, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 42,
              "p3 trap1 completed with 42 and zero false deadlock");
        keel_rt_destroy(rt);
    }

    /* Trap 2: Multi-shard ping-pong + Atomic + Mutex + interleaved cancel storm */
    {
        static const KeelFnDesc fns[] = {
            { "main",       fn_p3_trap2_main,    0, NULL,  12, 0 },
            { "mutex_inc",  fn_p3_mutex_inc,     1, p0,    6,  0 },
            { "worker",     fn_p3_ping_worker,   4, p0123, 10, 0 },
            { "victim",     fn_p3_cancel_victim, 1, p0,    4,  0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 4, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 20100,
              "p3 trap2 multi-shard ping-pong storm passed");
        keel_rt_destroy(rt);
    }

    /* Trap 3: True multi-shard global quiescence deadlock */
    {
        static const KeelFnDesc fns[] = {
            { "main",   fn_p3_deadlock_main, 0, NULL, 8, 0 },
            { "victim", fn_p3_cancel_victim, 1, p0,   4, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(!ok && fail != NULL && fail->primary != NULL &&
              strcmp(fail->primary->data, "async deadlock: no runnable tasks") == 0,
              "p3 trap3 true multi-shard deadlock detected cleanly via two-phase quiescence");
        keel_rt_destroy(rt);
    }

    /* Trap 4: Cancel-before-materialize + remote proxy scope failure + grandchild shared scope */
    {
        static const KeelFnDesc fns[] = {
            { "main",       fn_p3_trap4_main,         0, NULL, 8, 0 },
            { "noop",       fn_p3_noop_yield,         0, NULL, 4, 0 },
            { "grandchild", fn_p3_grandchild_trace,   3, p012, 8, 0 },
            { "spawner",    fn_p3_grandchild_spawner, 3, p012, 8, 0 },
            { "boom",       fn_p3_remote_boom,        1, p0,   4, 0 },
            { "scope_body", fn_p3_trap4_scope_body,   2, p01,  9, 0 },
            { "gc_defer",   fn_p3_grandchild_defer,   1, p0,   4, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 7, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 1,
              "p3 trap4 cancel-before-materialize + remote scope failure + grandchild passed");
        keel_rt_destroy(rt);
    }

    /* Trap 5: Reactor paged slots (>270) + concurrent close-vs-read + stale handle + reset_call_state */
    {
        static const KeelFnDesc fns[] = {
            { "main",   fn_p3_trap5_main,  0, NULL, 12, 0 },
            { "reader", fn_p3_reader_task, 2, p01,  6,  0 },
            { "closer", fn_p3_closer_task, 1, p0,   4,  0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 3, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        if (!ok) {
            fprintf(stderr, "p3 trap5 panic: %s\n", (fail && fail->primary) ? fail->primary->data : "null");
        }
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 1,
              "p3 trap5 paged reactor + close-vs-read race + stale generation tag passed");
        uint64_t prev_gen = rt->call_gen;
        keel_sched_reset_call_state(rt);
        CHECK(rt->call_gen == prev_gen + 1u, "p3 trap5 reset_call_state bumps call_gen");
        keel_rt_destroy(rt);
    }

    /* Trap 6: async.pool validation, nested pools, outer shared handles, concurrent par.map */
    {
        static const KeelFnDesc fns[] = {
            { "main",        fn_p3_trap6_main,        0, NULL, 8,  0 },
            { "bad_body",    fn_p3_pool_bad_body,     2, p01,  6,  0 },
            { "par_double",  fn_p3_par_double,        1, p0,   4,  0 },
            { "worker_par",  fn_p3_pool_worker_par,   2, p01,  10, 0 },
            { "inner_pool",  fn_p3_inner_pool_body,   3, p012, 8,  0 },
            { "outer_pool",  fn_p3_outer_pool_body,   3, p012, 10, 0 },
            { "plain_scope", fn_p3_plain_inner_scope, 0, NULL, 2,  0 },
            { "pool1_child", fn_p3_pool1_child,       0, NULL, 2,  0 },
            { "pool1_body",  fn_p3_pool1_body,        1, p0,   6,  0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 9, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 2u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 36,
              "p3 trap6 async.pool validation + nesting + concurrent par.map passed");
        keel_rt_destroy(rt);
    }

    /* Trap 7a: Cross-shard trace + capture_output merge */
    {
        static const KeelFnDesc fns[] = {
            { "main",       fn_p3_trap7_logs_main, 0, NULL, 6, 0 },
            { "log_worker", fn_p3_log_worker,      1, p0,   4, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 4u;
        rt->capture_output = 1;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        keel_exec_flush_logs_to_root(rt);
        CHECK(ok && fail == NULL && rt->trace_count == 4,
              "p3 trap7a merged 4 cross-shard trace entries");
        CHECK(rt->output_count == 4, "p3 trap7a merged 4 cross-shard captured output events");
        int seen_mask = 0;
        for (size_t i = 0; i < rt->output_count; i++) {
            const char *d = rt->outputs[i].data;
            size_t n = rt->outputs[i].len;
            if (d && n >= 11u) {
                if (memcmp(d, "shard-log-0", 11u) == 0) seen_mask |= 1;
                if (memcmp(d, "shard-log-1", 11u) == 0) seen_mask |= 2;
                if (memcmp(d, "shard-log-2", 11u) == 0) seen_mask |= 4;
                if (memcmp(d, "shard-log-3", 11u) == 0) seen_mask |= 8;
            }
        }
        CHECK(seen_mask == 15, "p3 trap7a merged all 4 cross-shard captured stdout lines");
        keel_rt_destroy(rt);
    }

    /* Trap 7b: Astra #11 shared-handle cycle memory budget fail-closed panic + clean teardown */
    {
        static const KeelFnDesc fns[] = {
            { "main",     fn_p3_trap7_budget_main, 0, NULL, 8, 0 },
            { "set_peer", fn_p3_mutex_set_peer,    2, p01,  4, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 2u;
        rt->exec->shared_max_bytes = 2048u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(!ok && fail != NULL && fail->primary != NULL &&
              strstr(fail->primary->data, "memory budget exceeded") != NULL,
              "p3 trap7b shared-handle cycle budget tripped fail-closed panic");
        CHECK(keel_atomic_load_u64(&rt->exec->shared_live_count) > 0u &&
              keel_atomic_load_u64(&rt->exec->shared_est_bytes) > 0u,
              "p3 trap7b accounting tracked live cycle bytes prior to teardown");
        keel_rt_destroy(rt);
    }

    /* Trap 8: Bug B — root -> worker -> root -> descendant shared-scope drain */
    {
        static const int32_t p012345[6] = { 0, 1, 2, 3, 4, 5 };
        static const int32_t p0123456[7] = { 0, 1, 2, 3, 4, 5, 6 };
        static const int32_t p01234567[8] = { 0, 1, 2, 3, 4, 5, 6, 7 };
        static const KeelFnDesc fns[] = {
            { "main",        fn_p3_trap8_main,        0, NULL,      9,  0 },
            { "scope_body",  fn_p3_trap8_scope_body,  6, p012345,   13, 0 },
            { "hop_worker",  fn_p3_trap8_hop_worker,  8, p01234567, 11, 0 },
            { "hop_root",    fn_p3_trap8_hop_root,    7, p0123456,  10, 0 },
            { "desc_remote", fn_p3_trap8_desc_remote, 4, p0123,     8,  0 },
            { "desc_local",  fn_p3_trap8_desc_local,  2, p01,       6,  0 },
            { "inc_defer",   fn_p3_grandchild_defer,  1, p0,        4,  0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 7, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 2u;
        keel_atomic_store_u32(&rt->exec->spawn_rr, 1u);
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        if (!ok || fail != NULL) {
            fprintf(stderr, "p3 trap8 failed: ok=%d primary=%s\n",
                    (int)ok, (fail && fail->primary) ? fail->primary->data : "null");
        }
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 1,
              "p3 trap8 root->worker->root->descendant shared-scope drain passed");
        keel_rt_destroy(rt);
    }

    /* Trap 8b: Bug A — force major GC during imported-proxy scope array growth (cap 8 -> 16) */
    {
        static const KeelFnDesc fns[] = {
            { "main",       fn_p3_trap8b_main,       0, NULL, 4, 0 },
            { "scope_body", fn_p3_trap8b_scope_body, 3, p012, 6, 0 },
            { "inc_task",   fn_p3_grandchild_defer,  1, p0,   4, 0 },
            { "spawner",    fn_p3_trap8b_spawner,    1, p0,   4, 0 },
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 4, fns
        };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 2u;
        KeelVal out = keel_val_unit();
        KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &out, &fail);
        CHECK(ok && fail == NULL && out.tag == KEEL_VAL_INT && out.payload == 1,
              "p3 trap8b imported proxy survived major GC during scope array growth");
        keel_rt_destroy(rt);
    }
#endif
}

