#include "keel_test_smoke.h"

static void par_test_set_env(const char *k, const char *v) {
#ifdef _WIN32
    _putenv_s(k, v ? v : "");
#else
    if (v && v[0]) setenv(k, v, 1);
    else unsetenv(k);
#endif
}

/* Reference sequential canonical split_at(count/2) reduction for non-associative check */
static int64_t ref_nonassoc_reduce(const int64_t *arr, int32_t start, int32_t count) {
    if (count == 1) return arr[start];
    int32_t half = count / 2;
    int64_t l = ref_nonassoc_reduce(arr, start, half);
    int64_t r = ref_nonassoc_reduce(arr, start + half, count - half);
    return l * 131 - r + 7;
}

/* fn 0: map_gc_cb(prefix_str=0, x=1) -> (String, Int) while churning BOTH nursery AND worker old-gen */
static int32_t fn_par_map_gc_cb(KeelRt *rt, KeelFrame *f) {
    int32_t st = keel_rt_tick(rt, f, 0);
    if (st != KEEL_OK) return st;
    int64_t x = f->hdr.slots[1].payload;
    /* Allocate a 900-byte string held in slot[5] while filling a 4 KiB nursery so slot[5]
     * gets promoted to w_rt.old_head, then overwrite slot[5] so w_rt's major GC marks & sweeps it! */
    int rounds = rt->gc_stress_enabled ? 2 : 3;
    char big[900];
    memset(big, 'A' + (int)(x & 15), sizeof(big) - 1);
    big[sizeof(big) - 1] = '\0';
    for (int r = 0; r < rounds; r++) {
        big[0] = (char)('0' + r);
        keel_rt_lit_str(rt, f, 5, big, (int32_t)(sizeof(big) - 1));
        int inner = rt->gc_stress_enabled ? 1 : 6;
        for (int i = 0; i < inner; i++) {
            keel_rt_lit_str(rt, f, 2, big, 700);
            f->hdr.slots[3] = keel_val_int(x + i);
            int32_t targs[2] = { 2, 3 };
            keel_rt_tuple_make(rt, f, 4, targs, 2);
        }
    }
    f->hdr.slots[5] = keel_val_unit(); /* drop promoted old-gen string so worker major GC sweeps it */
    KeelObjString *pfx = (KeelObjString *)keel_val_as_obj(f->hdr.slots[0]);
    char rbuf[80];
    int rn = snprintf(rbuf, sizeof(rbuf), "%s:%lld", pfx ? pfx->data : "?", (long long)(x * 3 + 1));
    keel_rt_lit_str(rt, f, 2, rbuf, rn);
    f->hdr.slots[3] = keel_val_int(x * x + 5);
    int32_t out_args[2] = { 2, 3 };
    keel_rt_tuple_make(rt, f, 4, out_args, 2);
    f->hdr.result = f->hdr.slots[4];
    return KEEL_STEP_DONE;
}

/* fn 1: reduce_nonassoc_cb(a=0, b=1) -> a * 131 - b + 7 (allocating transient garbage) */
static int32_t fn_par_reduce_nonassoc_cb(KeelRt *rt, KeelFrame *f) {
    int32_t st = keel_rt_tick(rt, f, 0);
    if (st != KEEL_OK) return st;
    keel_rt_lit_str(rt, f, 2, "reduce-node-garbage-0123456789abcdef", 36);
    int64_t a = f->hdr.slots[0].payload;
    int64_t b = f->hdr.slots[1].payload;
    f->hdr.result = keel_val_int(a * 131 - b + 7);
    return KEEL_STEP_DONE;
}

/* fn 2: mutex_get_cb(x=0, guard=1) -> guard.get() + x */
static int32_t fn_par_mutex_get_cb(KeelRt *rt, KeelFrame *f) {
    int32_t gargs[1] = { 1 };
    int32_t st = keel_rt_mutex_op(rt, f, 2, "get", gargs, 1, 0, 1);
    if (st != KEEL_OK) return st;
    f->hdr.result = keel_val_int(f->hdr.slots[2].payload + f->hdr.slots[0].payload);
    return KEEL_STEP_DONE;
}

/* fn 3: mutex_atom_worker(mutex=0, atom=1, x=2) -> m.with_lock(g => g.get() + x) + atom.load() */
static int32_t fn_par_mutex_atom_worker(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        int32_t caps[1] = { 2 };
        keel_rt_closure_make(rt, f, 3, 2, caps, 1);
        int32_t wargs[2] = { 0, 3 };
        st = keel_rt_mutex_op(rt, f, 4, "with_lock", wargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t aargs[1] = { 1 };
        st = keel_rt_atomic_op(rt, f, 5, "load", aargs, 1, 0);
        if (st != KEEL_OK) return st;
        f->hdr.result = keel_val_int(f->hdr.slots[4].payload + f->hdr.slots[5].payload);
        return KEEL_STEP_DONE;
    }
    }
    return KEEL_STEP_DONE;
}

/* fn 4: mutex_reentrant_inner(mutex=0, guard=1) -> tries m.with_lock again on SAME worker! */
static int32_t fn_par_mutex_reentrant_inner(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[2] = keel_val_int(0);
        int32_t caps[1] = { 2 };
        keel_rt_closure_make(rt, f, 3, 2, caps, 1);
        int32_t wargs[2] = { 0, 3 };
        st = keel_rt_mutex_op(rt, f, 4, "with_lock", wargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        f->hdr.result = f->hdr.slots[4];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 5: mutex_reentrant_worker(mutex=0, x=1) -> panics on x == 0 via same-worker re-entrancy */
static int32_t fn_par_mutex_reentrant_worker(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        if (f->hdr.slots[1].payload == 0) {
            int32_t caps[1] = { 0 };
            keel_rt_closure_make(rt, f, 2, 4, caps, 1);
            int32_t wargs[2] = { 0, 2 };
            st = keel_rt_mutex_op(rt, f, 3, "with_lock", wargs, 2, 0, 1);
            if (st != KEEL_OK) return st;
        } else {
            int32_t caps[1] = { 1 };
            keel_rt_closure_make(rt, f, 2, 2, caps, 1);
            int32_t wargs[2] = { 0, 2 };
            st = keel_rt_mutex_op(rt, f, 3, "with_lock", wargs, 2, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* fallthrough */
    }
    case 1:
        f->hdr.result = f->hdr.slots[3];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 6: map_multi_panic_cb(x=0) -> panics at indices 37, 38, 53, 91, 125 */
static int32_t fn_par_map_multi_panic_cb(KeelRt *rt, KeelFrame *f) {
    int64_t x = f->hdr.slots[0].payload;
    if (x == 37 || x == 38 || x == 53 || x == 91 || x == 125) {
        char pbuf[32];
        int n = snprintf(pbuf, sizeof(pbuf), "map-boom-%lld", (long long)x);
        keel_rt_lit_str(rt, f, 1, pbuf, n);
        return keel_rt_panic(rt, f, 1, 1);
    }
    f->hdr.result = keel_val_int(x + 1);
    return KEEL_STEP_DONE;
}

/* fn 7: reduce_postorder_panic_cb(a=0, b=1) ->
 * For 0..127 (L=32 leaves of 4 elements each: leaf0=[0..3]->sum 6, leaf1=[4..7]->sum 22,
 * combine(leaf0, leaf1) sees (6, 22) -> panics "combine-0-1", while leaf2=[8..11] panics
 * "leaf-2-boom" on (8, 9)! Leftmost-postorder MUST pick "combine-0-1" over "leaf-2-boom"! */
static int32_t fn_par_reduce_postorder_panic_cb(KeelRt *rt, KeelFrame *f) {
    int64_t a = f->hdr.slots[0].payload;
    int64_t b = f->hdr.slots[1].payload;
    if (a == 6 && b == 22) {
        keel_rt_lit_str(rt, f, 2, "combine-0-1", 11);
        return keel_rt_panic(rt, f, 2, 1);
    }
    if (a == 8 && b == 9) {
        keel_rt_lit_str(rt, f, 2, "leaf-2-boom", 11);
        return keel_rt_panic(rt, f, 2, 1);
    }
    f->hdr.result = keel_val_int(a + b);
    return KEEL_STEP_DONE;
}

/* fn 8: driver_main() exercising all multi-core fork-join scenarios */
static int32_t fn_par_driver_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    int32_t n_map = rt->gc_stress_enabled ? 80 : 600;
    int32_t n_red = rt->gc_stress_enabled ? 75 : 257;
    int32_t n_mtx = rt->gc_stress_enabled ? 80 : 256;

    switch (f->hdr.pc) {
    case 0: {
        /* 1. Build input list [0 .. n_map-1] and run multi-core par.map with small worker heaps */
        KeelObjList *in_l = keel_alloc_list_typed(rt, (size_t)n_map, KEEL_LIST_ELEM_I64);
        in_l->len = (size_t)n_map;
        for (int32_t i = 0; i < n_map; i++) {
            ((KeelObjI64Array *)in_l->arr)->items[i] = i;
        }
        f->hdr.slots[0] = keel_val_obj(&in_l->hdr);
        keel_rt_lit_str(rt, f, 1, "tag", 3);
        int32_t caps[1] = { 1 };
        keel_rt_closure_make(rt, f, 2, 0, caps, 1);
        st = keel_rt_par_map(rt, f, 3, 0, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        KeelObjList *out_l = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
        CHECK(out_l && out_l->hdr.kind == KEEL_OBJ_LIST && (int32_t)out_l->len == n_map,
              "par.map output list len");
        CHECK(rt->gc_stats.minor_gcs >= 50, "par.map triggered >= 50 worker minor GCs");
        if (!rt->gc_stress_enabled) {
            CHECK(rt->gc_stats.major_gcs >= 50, "par.map triggered >= 50 worker major GCs");
            CHECK(rt->gc_stats.major_swept_objs >= 50, "par.map swept >= 50 tenured worker old-gen objects");
        }
        /* Run a full parent major GC AFTER splicing worker old_head lists! */
        keel_gc_major(rt);
        out_l = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
        for (int32_t i = 0; i < n_map; i++) {
            KeelObjTuple *tup = (KeelObjTuple *)keel_val_as_obj(keel_list_get(out_l, (size_t)i));
            CHECK(tup && tup->hdr.kind == KEEL_OBJ_TUPLE && tup->len == 2, "par.map tuple kind");
            CHECK(tup->hdr.reserved == 0, "spliced worker tuple reserved cleared to 0");
            KeelObjString *s = (KeelObjString *)keel_val_as_obj(tup->items[0]);
            char want[64];
            snprintf(want, sizeof(want), "tag:%lld", (long long)(i * 3 + 1));
            CHECK(s && s->hdr.reserved == 0 && strcmp(s->data, want) == 0, "par.map tuple string exact");
            CHECK(tup->items[1].payload == (int64_t)i * i + 5, "par.map tuple int exact");
        }

        /* 2. Non-associative par.reduce over odd size n_red (75 or 257) */
        KeelObjList *rl = keel_alloc_list_typed(rt, (size_t)n_red, KEEL_LIST_ELEM_I64);
        rl->len = (size_t)n_red;
        for (int32_t i = 0; i < n_red; i++) {
            ((KeelObjI64Array *)rl->arr)->items[i] = (i * 17) ^ 5;
        }
        f->hdr.slots[0] = keel_val_obj(&rl->hdr);
        keel_rt_closure_make(rt, f, 2, 1, NULL, 0);
        st = keel_rt_par_reduce(rt, f, 3, 0, 2, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        int64_t ref_arr[300];
        for (int32_t i = 0; i < n_red; i++) ref_arr[i] = (i * 17) ^ 5;
        int64_t want_red = ref_nonassoc_reduce(ref_arr, 0, n_red);
        CHECK(keel_rt_tag_eq(f, 3, "Some") == 1, "par.reduce Some");
        keel_rt_payload(rt, f, 4, 3, 0);
        CHECK(f->hdr.slots[4].tag == KEEL_VAL_INT && f->hdr.slots[4].payload == want_red,
              "par.reduce exact non-associative binary bracket parity");

        /* 3. Concurrent Mutex.with_lock { g => g.get() } + Atomic.load() across workers */
        KeelObjList *ml = keel_alloc_list_typed(rt, (size_t)n_mtx, KEEL_LIST_ELEM_I64);
        ml->len = (size_t)n_mtx;
        for (int32_t i = 0; i < n_mtx; i++) ((KeelObjI64Array *)ml->arr)->items[i] = i;
        f->hdr.slots[0] = keel_val_obj(&ml->hdr);
        f->hdr.slots[1] = keel_val_int(1000);
        int32_t mnew[1] = { 1 };
        keel_rt_mutex_op(rt, f, 5, "new", mnew, 1, 0, 3);
        f->hdr.slots[1] = keel_val_int(77);
        keel_rt_atomic_op(rt, f, 6, "new", mnew, 1, 0);
        int32_t mcaps[2] = { 5, 6 };
        keel_rt_closure_make(rt, f, 2, 3, mcaps, 2);
        st = keel_rt_par_map(rt, f, 3, 0, 2, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        KeelObjList *out_m = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
        CHECK(out_m && (int32_t)out_m->len == n_mtx, "mutex+atomic par.map len");
        for (int32_t i = 0; i < n_mtx; i++) {
            CHECK(keel_list_get(out_m, (size_t)i).payload == 1077 + i, "mutex+atomic par.map value");
        }

        /* 4. Same-worker Mutex re-entrancy inside parallel par.map MUST panic "mutex already locked" */
        keel_rt_recover_enter(rt, f, 9, 5, 7);
        int32_t rcaps[1] = { 5 };
        keel_rt_closure_make(rt, f, 2, 5, rcaps, 1);
        st = keel_rt_par_map(rt, f, 3, 0, 2, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4:
        CHECK(false, "re-entrant mutex inside par.map must panic");
        return KEEL_STEP_DONE;
    case 5: {
        keel_rt_field_get(rt, f, 8, 7, "primary", 0);
        KeelObjString *pmsg = (KeelObjString *)keel_val_as_obj(f->hdr.slots[8]);
        CHECK(pmsg && strcmp(pmsg->data, "mutex already locked") == 0,
              "same-worker mutex re-entrancy panicked 'mutex already locked'");

        /* 5. Canonical first-index panic propagation in par.map (indices 37, 38, 53, 91, 125) */
        KeelObjList *pl = keel_alloc_list_typed(rt, 160, KEEL_LIST_ELEM_I64);
        pl->len = 160;
        for (int32_t i = 0; i < 160; i++) ((KeelObjI64Array *)pl->arr)->items[i] = i;
        f->hdr.slots[0] = keel_val_obj(&pl->hdr);
        keel_rt_recover_enter(rt, f, 9, 7, 7);
        keel_rt_closure_make(rt, f, 2, 6, NULL, 0);
        st = keel_rt_par_map(rt, f, 3, 0, 2, 0, 6);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 6:
        CHECK(false, "multi-panic par.map must panic");
        return KEEL_STEP_DONE;
    case 7: {
        KeelObjFailure *fo = (KeelObjFailure *)keel_val_as_obj(f->hdr.slots[7]);
        CHECK(fo && fo->primary && strcmp(fo->primary->data, "map-boom-37") == 0,
              "par.map selected deterministic earliest failing index 37");
        CHECK(fo->bt_len >= 2 && fo->bt_frames != NULL,
              "par.map failure captured worker + parent backtrace frames");
        const KeelBtFrame *bt = (const KeelBtFrame *)(const void *)fo->bt_frames->data;
        CHECK(strcmp(bt[0].fn_name, "map_multi_panic_cb") == 0 &&
              strcmp(bt[1].fn_name, "main") == 0,
              "par.map backtrace stitches worker callback -> parent caller");

        /* 6. Leftmost-postorder par.reduce combine(leaf0, leaf1) panic vs leaf2 panic */
        KeelObjList *rl2 = keel_alloc_list_typed(rt, 128, KEEL_LIST_ELEM_I64);
        rl2->len = 128;
        for (int32_t i = 0; i < 128; i++) ((KeelObjI64Array *)rl2->arr)->items[i] = i;
        f->hdr.slots[0] = keel_val_obj(&rl2->hdr);
        keel_rt_recover_enter(rt, f, 9, 9, 7);
        keel_rt_closure_make(rt, f, 2, 7, NULL, 0);
        st = keel_rt_par_reduce(rt, f, 3, 0, 2, 0, 8);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 8:
        CHECK(false, "postorder par.reduce must panic");
        return KEEL_STEP_DONE;
    case 9: {
        KeelObjFailure *fo2 = (KeelObjFailure *)keel_val_as_obj(f->hdr.slots[7]);
        CHECK(fo2 && fo2->primary && strcmp(fo2->primary->data, "combine-0-1") == 0,
              "par.reduce selected combine(leaf0, leaf1) over leaf2 in leftmost-postorder");
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    }
    return KEEL_STEP_DONE;
}

/* Issue #166: decoded and dirty values belong to one acquisition, even when
 * parallel workers share the same old-generation mutex handle. */
enum BlobGuardCase {
    BLOB_READ, BLOB_INCREMENT, BLOB_FAST, BLOB_SLOW, BLOB_PANIC, BLOB_FATAL,
    BLOB_WORKER, BLOB_WORKER_STRESS
};

/* Slots 2..4 are scratch. Keep the string rooted while allocating the tuple. */
static void make_seed_pair(KeelRt *rt, KeelFrame *f, int64_t n) {
    KeelObjString *s = keel_alloc_string(rt, "seed", 4);
    f->hdr.slots[2] = keel_val_obj(&s->hdr);
    f->hdr.slots[3] = keel_val_int(n);
    int32_t items[] = { 2, 3 };
    CHECK(keel_rt_tuple_make(rt, f, 4, items, 2) == KEEL_OK, "make mutex pair");
    f->hdr.slots[2] = f->hdr.slots[3] = keel_val_unit();
}

static int64_t seed_number(KeelVal v) {
    KeelObjTuple *t = (KeelObjTuple *)keel_val_as_obj(v);
    CHECK(t && t->hdr.kind == KEEL_OBJ_TUPLE && t->len == 2, "mutex pair survived GC");
    KeelObjString *s = (KeelObjString *)keel_val_as_obj(t->items[0]);
    CHECK(s && s->hdr.kind == KEEL_OBJ_STRING && strcmp(s->data, "seed") == 0 &&
          t->items[1].tag == KEEL_VAL_INT, "mutex pair contents");
    return t->items[1].payload;
}

static KeelSharedMutex *new_seed_mutex(KeelRt *rt, KeelFrame *f, int64_t n) {
    make_seed_pair(rt, f, n);
    int32_t init[] = { 4 };
    CHECK(keel_rt_mutex_op(rt, f, 1, "new", init, 1, 0, 0) == KEEL_OK, "new blob mutex");
    f->hdr.slots[4] = keel_val_unit();
    return ((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[1]))->shared;
}

static void check_blob_lock(KeelSharedMutex *sm, bool poisoned) {
    CHECK(!sm->locked && keel_atomic_load_ptr(&sm->owner_rt) == 0u &&
          sm->poisoned == poisoned && sm->mode == KEEL_MTX_VAL_BLOB && sm->blob,
          "blob mutex released with expected poison state");
}

static int64_t guard_seed_number(KeelRt *rt, KeelFrame *f) {
    int32_t get[] = { 1 };
    CHECK(keel_rt_mutex_op(rt, f, 4, "get", get, 1, 0, 0) == KEEL_OK, "get mutex pair");
    int64_t n = seed_number(f->hdr.slots[4]);
    f->hdr.slots[4] = keel_val_unit();
    return n;
}

static int32_t fn_blob_guard(KeelRt *rt, KeelFrame *f) {
    int64_t action = f->hdr.slots[0].payload;
    if (action == BLOB_WORKER || action == BLOB_WORKER_STRESS) {
        KeelObjHdr *g = keel_val_as_obj(f->hdr.slots[1]);
        CHECK(g && keel_stack_arena_contains(rt, g) && g->reserved == 1,
              "worker owns scoped guard on both allocation paths");
    }
    if (action == BLOB_SLOW) {
        KeelFrame *cf = f->parent;
        CHECK(cf && cf->kind == KEEL_FRAME_CONT_MUTEX_LOCK && cf->hdr.slot_count == 3 &&
              cf->hdr.slots[2].payload == f->hdr.slots[1].payload, "continuation roots guard");
    }
    if (action == BLOB_FATAL) CHECK(guard_seed_number(rt, f) == 11, "original fatal-test pair");
    int64_t expected = 42;
    if (action == BLOB_READ || action == BLOB_INCREMENT) {
        keel_gc_minor(rt);
        int64_t n = guard_seed_number(rt, f);
        if (action == BLOB_READ) {
            f->hdr.result = keel_val_int(n);
            return KEEL_STEP_DONE;
        }
        expected = n + 1;
    }
    make_seed_pair(rt, f, expected);
    int32_t set[] = { 1, 4 };
    CHECK(keel_rt_mutex_op(rt, f, 2, "set", set, 2, 0, 0) == KEEL_OK, "set mutex pair");
    f->hdr.slots[4] = keel_val_unit();
    if (action == BLOB_INCREMENT) {
        keel_gc_minor(rt);
        CHECK(guard_seed_number(rt, f) == expected, "dirty pair survives minor GC");
    } else {
        /* Only the fast-call root or the continuation now owns the guard. */
        f->hdr.slots[1] = keel_val_unit();
        keel_gc_minor(rt);
        keel_gc_major(rt);
        if (action == BLOB_PANIC) return keel_raise_panic(rt, f, "discard", 0);
        if (action == BLOB_FATAL) return keel_raise_fatal_span_id(rt, "fatal discard", 0);
    }
    f->hdr.result = keel_val_int(7);
    return KEEL_STEP_DONE;
}

/* Captures mutex, integer atomic, boolean atomic and operation, followed by x. */
static int32_t fn_blob_map(KeelRt *rt, KeelFrame *f) {
    if (f->hdr.pc == 0) {
        int32_t cap[] = { 3 }, lock[] = { 0, 5 };
        keel_rt_closure_make(rt, f, 5, 0, cap, 1);
        int32_t st = keel_rt_mutex_op(rt, f, 6, "with_lock", lock, 2, 0, 1);
        if (st != KEEL_OK) return st;
    }
    int32_t ai[] = { 1 }, ab[] = { 2 };
    CHECK(keel_rt_atomic_op(rt, f, 7, "load", ai, 1, 0) == KEEL_OK &&
          keel_rt_atomic_op(rt, f, 8, "load", ab, 1, 0) == KEEL_OK, "load captured atomics");
    CHECK(f->hdr.slots[8].tag == KEEL_VAL_BOOL && f->hdr.slots[8].payload, "captured true");
    f->hdr.result = keel_val_int(f->hdr.slots[6].payload + f->hdr.slots[7].payload +
                                (f->hdr.slots[8].payload ? 4 : 0) + f->hdr.slots[4].payload);
    return KEEL_STEP_DONE;
}

static int32_t fn_blob_maps(KeelRt *rt, KeelFrame *f) {
    if (f->hdr.pc == 0) {
        KeelObjList *xs = keel_alloc_list_typed(rt, 256, KEEL_LIST_ELEM_I64);
        xs->len = 256;
        for (int i = 0; i < 256; i++) ((KeelObjI64Array *)xs->arr)->items[i] = i;
        f->hdr.slots[0] = keel_val_obj(&xs->hdr);
        int32_t init[] = { 2 };
        f->hdr.slots[2] = keel_val_int(23);
        CHECK(keel_rt_atomic_op(rt, f, 5, "new", init, 1, 0) == KEEL_OK, "new atomic int");
        f->hdr.slots[2] = keel_val_bool(true);
        CHECK(keel_rt_atomic_op(rt, f, 6, "new", init, 1, 0) == KEEL_OK, "new atomic bool");
    }
    /* A suspended map resumes at the same result checks as a synchronous one. */
    int action = f->hdr.pc == 0 ? BLOB_READ : f->hdr.pc - 1;
    for (; action <= BLOB_INCREMENT; action++) {
        if (f->hdr.pc != action + 1) {
            new_seed_mutex(rt, f, action == BLOB_READ ? 500 : 0);
            f->hdr.slots[2] = keel_val_int(action);
            int32_t caps[] = { 1, 5, 6, 2 };
            keel_rt_closure_make(rt, f, 3, 1, caps, 4);
            int32_t st = keel_rt_par_map(rt, f, 4, 0, 3, 0, action + 1);
            if (st != KEEL_OK) return st;
        }
        KeelSharedMutex *sm = ((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[1]))->shared;
        check_blob_lock(sm, false);
        KeelObjList *out = (KeelObjList *)keel_val_as_obj(f->hdr.slots[4]);
        CHECK(out && out->len == 256, "blob mutex par.map length");
        if (action == BLOB_READ) {
            for (size_t i = 0; i < 256; i++) {
                KeelVal v = keel_list_get(out, i);
                CHECK(v.tag == KEEL_VAL_INT && v.payload == 527 + (int64_t)i, "blob mutex map result");
            }
        } else {
            CHECK(seed_number(keel_send_decode_val(rt, sm->blob)) == 256, "parent sees all increments");
        }
    }
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define KEEL_TEST_HAS_ASAN 1
#endif
#endif
#if defined(__SANITIZE_ADDRESS__) && !defined(KEEL_TEST_HAS_ASAN)
#define KEEL_TEST_HAS_ASAN 1
#endif

static int32_t fn_blob_local(KeelRt *rt, KeelFrame *f) {
    int64_t action = f->hdr.slots[0].payload;
    int32_t cap[] = { 0 }, lock[] = { 1, 5 };
    if (f->hdr.pc == 4) {
        KeelSharedMutex *sm = ((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[1]))->shared;
        check_blob_lock(sm, false);
        CHECK(f->hdr.slots[6].payload == 42, "reacquired committed pair");
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
    if (f->hdr.pc == 0) {
        KeelSharedMutex *sm = new_seed_mutex(rt, f, 11);
        KeelSendBlob *original = sm->blob;
        keel_rt_closure_make(rt, f, 5, 0, cap, 1);
        if (action == BLOB_PANIC) keel_rt_recover_enter(rt, f, 7, 2, 8);
        if (action == BLOB_SLOW) rt->sync_call_depth = 48;
        int32_t st = keel_rt_mutex_op(rt, f, 6, "with_lock", lock, 2, 0, 1);
        if (action == BLOB_SLOW) rt->sync_call_depth = 0;
        if (action == BLOB_FAST) {
#if defined(KEEL_TEST_HAS_ASAN)
            /* ASan fake-stack slabs can exceed keel_fast_enter_sync's 192 KB probe delta. */
            CHECK(st == KEEL_OK || st == KEEL_STEP_SUSPENDED, "synchronous mutex fast or slow path");
#else
            CHECK(st == KEEL_OK, "synchronous mutex fast path");
#endif
        }
        if (action == BLOB_FATAL) {
#if defined(KEEL_TEST_HAS_ASAN)
            CHECK((rt->has_fatal && st == KEEL_STEP_PANICKED) || st == KEEL_STEP_SUSPENDED,
                  "fatal callback failed or suspended");
#else
            CHECK(rt->has_fatal && st == KEEL_STEP_PANICKED, "fatal callback failed");
#endif
            if (st == KEEL_STEP_PANICKED) {
                check_blob_lock(sm, true);
                CHECK(sm->blob == original, "fatal callback retained original blob");
            }
        }
        if (st != KEEL_OK) return st;
    }
    KeelSharedMutex *sm = ((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[1]))->shared;
    check_blob_lock(sm, action == BLOB_PANIC);
    if (action == BLOB_PANIC) {
        CHECK(f->hdr.pc == 2 || f->hdr.pc == 3, "both lock attempts must panic");
        KeelObjFailure *err = (KeelObjFailure *)keel_val_as_obj(f->hdr.slots[8]);
        CHECK(err && err->primary && strcmp(err->primary->data, f->hdr.pc == 2 ? "discard" : "mutex poisoned") == 0,
              "recover callback failure and poisoned reacquisition");
        CHECK(seed_number(keel_send_decode_val(rt, sm->blob)) == 11, "panic discarded replacement");
        if (f->hdr.pc == 2) {
            keel_rt_recover_enter(rt, f, 7, 3, 8);
            return keel_rt_mutex_op(rt, f, 6, "with_lock", lock, 2, 0, 1);
        }
    } else {
        CHECK(f->hdr.slots[6].payload == 7, "scalar callback result");
        f->hdr.slots[0] = keel_val_int(BLOB_READ);
        keel_rt_closure_make(rt, f, 5, 0, cap, 1);
        int32_t rst = keel_rt_mutex_op(rt, f, 6, "with_lock", lock, 2, 0, 4);
        if (rst == KEEL_STEP_SUSPENDED) return rst;
        CHECK(rst == KEEL_OK && f->hdr.slots[6].payload == 42, "reacquired committed pair");
    }
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static void test_blob_mutex_gc(void) {
    static const int32_t params[] = { 0, 1, 2, 3, 4 };
    static const KeelFnDesc fns[] = {
        { "blob_guard", fn_blob_guard, 2, params, 5, 0 },
        { "blob_map", fn_blob_map, 5, params, 9, 0 },
        { "main", fn_blob_maps, 0, NULL, 7, 0 },
        { "blob_local", fn_blob_local, 0, NULL, 9, 0 }
    };
    static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 4, fns };
    KeelRt *rt = keel_rt_create(&mod, 128, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    CHECK(keel_rt_run_entry(rt, "main", &val, &fail), "parallel blob mutex GC");
    keel_rt_destroy(rt);

    for (int action = BLOB_FAST; action <= BLOB_WORKER_STRESS; action++) {
        rt = keel_rt_create(&mod, 128, false);
        if (action == BLOB_WORKER || action == BLOB_WORKER_STRESS) {
            CHECK(rt->stack_arena_base != NULL, "synthetic worker has stack arena");
            rt->worker_id = 1;
            rt->gc_stress_enabled = action == BLOB_WORKER_STRESS;
            keel_rt_sync_nursery_limit(rt);
        } else {
            free(rt->stack_arena_base);
            rt->stack_arena_base = NULL;
            rt->stack_arena_cap = 0;
        }
        KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(*t));
        rt->root_task = rt->current_task = t;
        keel_sched_task_active_add(rt, t);
        KeelFrame *f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, 9, 1, 0);
        f->fn_id = 3;
        f->step_fn = fn_blob_local;
        f->hdr.slots[0] = keel_val_int(action);
        t->top_frame = f;
        keel_sched_drive_task(rt, t, false, keel_val_unit(), NULL);
        CHECK(action == BLOB_FATAL ? rt->has_fatal : (t->done && !t->has_failure && !rt->has_fatal),
              "local blob mutex outcome");
        if (action == BLOB_FATAL) {
            KeelSharedMutex *fsm = ((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[1]))->shared;
            check_blob_lock(fsm, true);
            CHECK(seed_number(keel_send_decode_val(rt, fsm->blob)) == 11, "fatal callback discarded replacement");
        }
        CHECK(rt->held_mutex_count == 0 && rt->temp_root_count == 0, "mutex roots and locks balanced");
        keel_sched_task_active_remove(rt, t);
        rt->current_task = rt->root_task = NULL;
        keel_rt_destroy(rt);
    }
}

void test_disentangled_par_multicore(void) {
    static const KeelSpan spans[] = {
        { "par_smoke.keel", 0, 10, 1, 1 },
        { "par_smoke.keel", 20, 30, 5, 3 }
    };
    static const int32_t p2[2] = { 0, 1 };
    static const int32_t p3[3] = { 0, 1, 2 };
    static const int32_t p1[1] = { 0 };
    static const KeelFnDesc fns[] = {
        { "map_gc_cb",             fn_par_map_gc_cb,                 2, p2, 6, 0 },
        { "reduce_nonassoc_cb",    fn_par_reduce_nonassoc_cb,        2, p2, 4, 0 },
        { "mutex_get_cb",          fn_par_mutex_get_cb,              2, p2, 4, 0 },
        { "mutex_atom_worker",     fn_par_mutex_atom_worker,         3, p3, 7, 0 },
        { "mutex_reentrant_inner", fn_par_mutex_reentrant_inner,     2, p2, 6, 0 },
        { "mutex_reentrant_wk",    fn_par_mutex_reentrant_worker,    2, p2, 5, 0 },
        { "map_multi_panic_cb",    fn_par_map_multi_panic_cb,        1, p1, 3, 0 },
        { "reduce_postorder_cb",   fn_par_reduce_postorder_panic_cb, 2, p2, 4, 0 },
        { "main",                  fn_par_driver_main,               0, NULL, 12, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 2, spans, 0, NULL, 0, NULL, 9, fns
    };

    const char *old_threads = getenv("KEEL_PAR_THREADS");
    char saved_threads[32] = {0};
    if (old_threads) snprintf(saved_threads, sizeof(saved_threads), "%s", old_threads);
    const char *old_nursery = getenv("KEEL_GC_NURSERY_BYTES");
    char saved_nursery[32] = {0};
    if (old_nursery) snprintf(saved_nursery, sizeof(saved_nursery), "%s", old_nursery);
    const char *old_major = getenv("KEEL_GC_MAJOR_BYTES");
    char saved_major[32] = {0};
    if (old_major) snprintf(saved_major, sizeof(saved_major), "%s", old_major);

    par_test_set_env("KEEL_PAR_THREADS", "8");
    par_test_set_env("KEEL_GC_NURSERY_BYTES", "4096");
    par_test_set_env("KEEL_GC_MAJOR_BYTES", "16384");
    test_blob_mutex_gc();

    KeelRt *rt = keel_rt_create(&mod, 128, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    if (!ok && fail && fail->primary) {
        fprintf(stderr, "par_driver_main unexpected panic: %s\n", fail->primary->data);
    }
    CHECK(ok && val.tag == KEEL_VAL_INT && val.payload == 1, "disentangled par multi-core suite ok");
    keel_rt_destroy(rt);

    par_test_set_env("KEEL_PAR_THREADS", saved_threads[0] ? saved_threads : NULL);
    par_test_set_env("KEEL_GC_NURSERY_BYTES", saved_nursery[0] ? saved_nursery : NULL);
    par_test_set_env("KEEL_GC_MAJOR_BYTES", saved_major[0] ? saved_major : NULL);
}

typedef struct AtomicRaceCtx {
    const KeelModule *mod;
    KeelObjAtomic *atom;
    int32_t iters;
} AtomicRaceCtx;

static int32_t fn_atomic_inc_cb(KeelRt *rt, KeelFrame *f) {
    f->hdr.slots[1] = keel_val_int(1);
    int32_t fa_args[2] = { 0, 1 };
    int32_t st = keel_rt_atomic_op(rt, f, 2, "fetch_add", fa_args, 2, 0);
    if (st != KEEL_OK) return st;
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static void run_atomic_race_worker(const AtomicRaceCtx *ctx) {
    KeelRt *wrt = keel_rt_create(ctx->mod, 64, false);
    KeelObjTask *wt = (KeelObjTask *)keel_gc_alloc_old(wrt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    keel_sched_task_active_add(wrt, wt);
    wrt->root_task = wt;
    wrt->current_task = wt;
    KeelFrame *f = keel_frame_alloc_rt(wrt, KEEL_FRAME_LLVM, 4, 1, 0);
    f->hdr.slots[0] = keel_val_obj(&ctx->atom->hdr);
    f->hdr.slots[1] = keel_val_int(1);
    int32_t fa_args[2] = { 0, 1 };
    KeelGuard g;
    memset(&g, 0, sizeof(g));
    g.kind = KEEL_GUARD_CLEANUP;
    g.handler_pc = 0;
    g.handler_slot = KEEL_CLEANUP_ATOMIC_FETCH_ADD;
    g.cleanup = keel_val_obj(&ctx->atom->hdr);
    g.fast_imm = 1;
    for (int32_t i = 0; i < ctx->iters; i++) {
        int32_t st = keel_rt_atomic_op(wrt, f, 2, "fetch_add", fa_args, 2, 0);
        CHECK(st == KEEL_OK && f->hdr.slots[2].tag == KEEL_VAL_INT, "atomic race fetch_add ok");
        wt->top_frame = f;
        wt->done = 0;
        wt->has_failure = 0;
        wt->pending_panic = NULL;
        st = keel_run_cleanup_guard(wrt, f, g, 0, -1);
        if (st == KEEL_STEP_SUSPENDED) {
            /* Under KEEL_GC_STRESS=1 ticks_needed forces fallback push of fn_atomic_inc_cb. */
            CHECK(wt->top_frame != f, "atomic cleanup fallback pushed callee");
            KeelFrame *callee = wt->top_frame;
            int32_t cst = callee->step_fn(wrt, callee);
            CHECK(cst == KEEL_STEP_DONE, "atomic cleanup fallback completed");
            wt->top_frame = f;
            keel_frame_free_rt(wrt, callee);
        } else {
            CHECK(st == KEEL_OK, "atomic race cleanup fetch_add ok");
        }
        wt->top_frame = NULL;
    }
    keel_sched_task_active_remove(wrt, wt);
    wrt->current_task = NULL;
    wrt->root_task = NULL;
    keel_frame_free_rt(wrt, f);
    keel_rt_destroy(wrt);
}

typedef struct MutexShareCtx {
    const KeelModule *mod;
    KeelObjMutex *mtx;
    int32_t iters;
    int32_t panics;
} MutexShareCtx;

static int32_t fn_mutex_inc_cb(KeelRt *rt, KeelFrame *f) {
    int32_t gargs[1] = { 0 };
    keel_rt_mutex_op(rt, f, 1, "get", gargs, 1, 0, 0);
    f->hdr.slots[2] = keel_val_int(f->hdr.slots[1].payload + 1);
    int32_t sargs[2] = { 0, 2 };
    keel_rt_mutex_op(rt, f, 3, "set", sargs, 2, 0, 0);
    f->hdr.result = f->hdr.slots[2];
    return KEEL_STEP_DONE;
}

static int32_t fn_mutex_share_driver(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        keel_rt_closure_make(rt, f, 1, 1, NULL, 0);
        {
            int32_t wargs[2] = { 0, 1 };
            st = keel_rt_mutex_op(rt, f, 2, "with_lock", wargs, 2, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* fallthrough */
    case 1:
        f->hdr.result = f->hdr.slots[2];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static void run_mutex_share_worker(MutexShareCtx *ctx) {
    KeelRt *wrt = keel_rt_create(ctx->mod, 64, false);
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(wrt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    wrt->root_task = t;
    wrt->current_task = t;
    for (int32_t i = 0; i < ctx->iters; i++) {
        KeelFrame *f = keel_frame_alloc_rt(wrt, KEEL_FRAME_LLVM, 4, 1, 0);
        f->fn_id = 0;
        f->step_fn = fn_mutex_share_driver;
        f->hdr.pc = 0;
        f->hdr.slots[0] = keel_val_obj(&ctx->mtx->hdr);
        t->top_frame = f;
        t->done = 0;
        t->has_failure = 0;
        t->pending_panic = NULL;
        keel_sched_task_active_add(wrt, t);
        keel_sched_drive_task(wrt, t, false, keel_val_unit(), NULL);
        if (t->has_failure) {
            ctx->panics++;
        }
    }
    keel_sched_task_active_remove(wrt, t);
    wrt->current_task = NULL;
    wrt->root_task = NULL;
    keel_rt_destroy(wrt);
}

#if defined(_WIN32)
static DWORD WINAPI atomic_race_thread_entry(LPVOID arg) {
    run_atomic_race_worker((const AtomicRaceCtx *)arg);
    return 0;
}
static DWORD WINAPI mutex_share_thread_entry(LPVOID arg) {
    run_mutex_share_worker((MutexShareCtx *)arg);
    return 0;
}
#elif !defined(__wasi__)
static void *atomic_race_thread_entry(void *arg) {
    run_atomic_race_worker((const AtomicRaceCtx *)arg);
    return NULL;
}
static void *mutex_share_thread_entry(void *arg) {
    run_mutex_share_worker((MutexShareCtx *)arg);
    return NULL;
}
#endif

static KeelObjMutex *g_bail_test_mutex = NULL;
static int64_t g_bail_probe_ran = 0;

static int32_t fn_bail_lock_body(KeelRt *rt, KeelFrame *f) {
    (void)rt;
    f->hdr.result = keel_val_int(f->hdr.slots[0].tag);
    return KEEL_STEP_SUSPENDED;
}

static int32_t fn_fast_bail_mutex_cb(KeelRt *rt, KeelFrame *f) {
    /* Only bail inside the worker-1 fast-scalar probe (disabled under gc_stress);
     * normal/stress sequential fallback completes cleanly. */
    if (rt->worker_id == 0 || rt->gc_stress_enabled) {
        f->hdr.result = keel_val_int(f->hdr.slots[0].payload);
        return KEEL_STEP_DONE;
    }
    int64_t first = 0;
    if (!keel_atomic_cas_i64(&g_bail_probe_ran, &first, 1)) {
        f->hdr.result = keel_val_int(f->hdr.slots[0].payload);
        return KEEL_STEP_DONE;
    }
    /* Grow frame guards past KEEL_FRAME_INLINE_GUARDS to verify keel_frame_free_guards. */
    for (int i = 0; i < 4; i++) {
        keel_rt_recover_enter(rt, f, 3, 0, 3);
    }
    int32_t wargs[2] = { 1, 2 };
    int32_t st = keel_rt_mutex_op(rt, f, 3, "with_lock", wargs, 2, 0, 1);
    CHECK(st == KEEL_STEP_SUSPENDED, "bailout mutex with_lock spliced continuation");
    return KEEL_STEP_SUSPENDED;
}

static int32_t fn_fast_bail_probe_cb(KeelRt *rt, KeelFrame *f) {
    f->hdr.slots[1] = keel_val_obj(&g_bail_test_mutex->hdr);
    keel_rt_closure_make(rt, f, 2, 1, NULL, 0);
    return fn_fast_bail_mutex_cb(rt, f);
}

static int32_t fn_fast_bail_driver(KeelRt *rt, KeelFrame *f) {
    switch (f->hdr.pc) {
    case 0: {
        keel_atomic_store_i64(&g_bail_probe_ran, 0);
        f->hdr.slots[1] = keel_val_int(9);
        int32_t mnew[1] = { 1 };
        keel_rt_mutex_op(rt, f, 4, "new", mnew, 1, 0, 1);
        g_bail_test_mutex = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[4]);
        KeelObjList *l = keel_alloc_list_typed(rt, 64, KEEL_LIST_ELEM_I64);
        l->len = 64;
        for (int32_t i = 0; i < 64; i++) ((KeelObjI64Array *)l->arr)->items[i] = i;
        f->hdr.slots[0] = keel_val_obj(&l->hdr);
        keel_rt_closure_make(rt, f, 2, 0, NULL, 0);
        int32_t st = keel_rt_par_map(rt, f, 3, 0, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(keel_atomic_load_i64(&g_bail_probe_ran) == 1 || rt->gc_stress_enabled,
              "fast-scalar par.map probe exercised bailout");
        CHECK(keel_atomic_load_ptr(&g_bail_test_mutex->shared->owner_rt) == 0u,
              "fast-scalar par.map bailout unlocked spliced mutex frame");
        /* Confirm mutex is actually acquirable again (OS lock released, not just owner_rt cleared). */
        keel_rt_closure_make(rt, f, 5, 0, NULL, 0);
        int32_t wargs[2] = { 4, 5 };
        int32_t wst = keel_rt_mutex_op(rt, f, 3, "with_lock", wargs, 2, 0, 2);
        if (wst != KEEL_OK) return wst;
        /* fallthrough */
    }
    case 2:
        CHECK(keel_atomic_load_ptr(&g_bail_test_mutex->shared->owner_rt) == 0u,
              "re-acquired mutex unlocked cleanly");
        g_bail_test_mutex = NULL;
        f->hdr.result = keel_val_int(1);
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

void test_concurrency_bugfixes(void) {
    static const int32_t p1[1] = { 0 };
    static const KeelFnDesc atomic_fns[] = {
        { "inc_cb", fn_atomic_inc_cb, 1, p1, 4, 0 }
    };
    static const KeelModule atomic_mod = {
        KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 1, atomic_fns
    };

    /* 1. KeelObjAtomic old-gen allocation, overflow safety, CAS, and multi-thread contention */
    KeelRt *rt = keel_rt_create(&atomic_mod, 64, false);
    KeelFrame *f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, 8, 1, 0);
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    keel_sched_task_active_add(rt, t);
    rt->root_task = t;
    rt->current_task = t;
    f->hdr.slots[0] = keel_val_int(0);
    int32_t anew[1] = { 0 };
    CHECK(keel_rt_atomic_op(rt, f, 1, "new", anew, 1, 0) == KEEL_OK, "atomic new int ok");
    KeelObjAtomic *atom = (KeelObjAtomic *)keel_val_as_obj(f->hdr.slots[1]);
    CHECK(atom != NULL && (atom->hdr.flags & KEEL_GC_OLD) != 0, "atomic allocated in old-gen");
    CHECK(atom->shared != NULL && atom->shared->val_kind == (uint8_t)KEEL_VAL_INT, "atomic val_kind is INT");

#if !defined(__wasi__)
    {
        AtomicRaceCtx actx = { &atomic_mod, atom, 2000 };
#if defined(_WIN32)
        HANDLE ths[4];
        for (int i = 0; i < 4; i++) {
            ths[i] = CreateThread(NULL, 0, atomic_race_thread_entry, &actx, 0, NULL);
            CHECK(ths[i] != NULL, "atomic race thread created");
        }
        CHECK(WaitForMultipleObjects(4, ths, TRUE, 30000) == WAIT_OBJECT_0, "atomic race threads finished");
        for (int i = 0; i < 4; i++) CloseHandle(ths[i]);
#else
        pthread_t ths[4];
        for (int i = 0; i < 4; i++) {
            CHECK(pthread_create(&ths[i], NULL, atomic_race_thread_entry, &actx) == 0, "atomic race thread created");
        }
        for (int i = 0; i < 4; i++) pthread_join(ths[i], NULL);
#endif
        CHECK(keel_atomic_load_i64(&atom->shared->payload) == 4 * 2000 * 2,
              "atomic multi-thread fetch_add + defer cleanup exact sum");
    }
#endif

    /* Overflow leaves payload unchanged */
    f->hdr.slots[0] = keel_val_int(INT64_MAX);
    CHECK(keel_rt_atomic_op(rt, f, 2, "new", anew, 1, 0) == KEEL_OK, "atomic max new ok");
    KeelObjAtomic *amax = (KeelObjAtomic *)keel_val_as_obj(f->hdr.slots[2]);
    f->hdr.slots[3] = keel_val_int(1);
    int32_t of_args[2] = { 2, 3 };
    CHECK(keel_rt_atomic_op(rt, f, 4, "fetch_add", of_args, 2, 0) == KEEL_STEP_PANICKED,
          "atomic fetch_add overflow panics");
    t->pending_panic = NULL;
    CHECK(keel_atomic_load_i64(&amax->shared->payload) == INT64_MAX,
          "atomic fetch_add overflow preserves payload");

    /* CAS Ok/Err */
    f->hdr.slots[3] = keel_val_int(INT64_MAX);
    f->hdr.slots[4] = keel_val_int(123);
    int32_t cas_args[3] = { 2, 3, 4 };
    CHECK(keel_rt_atomic_op(rt, f, 5, "compare_exchange", cas_args, 3, 0) == KEEL_OK, "atomic cas ok");
    CHECK(keel_rt_tag_eq(f, 5, "Ok") == 1 && keel_atomic_load_i64(&amax->shared->payload) == 123, "atomic cas matched");
    CHECK(keel_rt_atomic_op(rt, f, 6, "compare_exchange", cas_args, 3, 0) == KEEL_OK, "atomic cas mismatch ok");
    CHECK(keel_rt_tag_eq(f, 6, "Err") == 1 && keel_atomic_load_i64(&amax->shared->payload) == 123, "atomic cas kept value");
    keel_rt_payload(rt, f, 7, 6, 0);
    CHECK(f->hdr.slots[7].tag == KEEL_VAL_INT && f->hdr.slots[7].payload == 123, "atomic cas Err carries actual");

    /* 2. Independent KeelRt instances sharing a KeelObjMutex (owner_rt uniqueness) */
#if !defined(__wasi__)
    {
        static const KeelFnDesc mtx_fns[] = {
            { "driver", fn_mutex_share_driver, 1, p1, 4, 0 },
            { "inc_cb", fn_mutex_inc_cb,       1, p1, 4, 0 }
        };
        static const KeelModule mtx_mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, mtx_fns
        };
        f->hdr.slots[0] = keel_val_int(0);
        int32_t mnew[1] = { 0 };
        CHECK(keel_rt_mutex_op(rt, f, 3, "new", mnew, 1, 0, 0) == KEEL_OK, "shared mutex created");
        KeelObjMutex *mtx = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[3]);
        MutexShareCtx mctx1 = { &mtx_mod, mtx, 1000, 0 };
        MutexShareCtx mctx2 = { &mtx_mod, mtx, 1000, 0 };
#if defined(_WIN32)
        HANDLE mt[2];
        mt[0] = CreateThread(NULL, 0, mutex_share_thread_entry, &mctx1, 0, NULL);
        mt[1] = CreateThread(NULL, 0, mutex_share_thread_entry, &mctx2, 0, NULL);
        CHECK(mt[0] != NULL && mt[1] != NULL, "mutex share threads created");
        CHECK(WaitForMultipleObjects(2, mt, TRUE, 30000) == WAIT_OBJECT_0, "mutex share threads finished");
        CloseHandle(mt[0]);
        CloseHandle(mt[1]);
#else
        pthread_t mt[2];
        CHECK(pthread_create(&mt[0], NULL, mutex_share_thread_entry, &mctx1) == 0, "mutex share thread 0");
        CHECK(pthread_create(&mt[1], NULL, mutex_share_thread_entry, &mctx2) == 0, "mutex share thread 1");
        pthread_join(mt[0], NULL);
        pthread_join(mt[1], NULL);
#endif
        CHECK(mctx1.panics == 0 && mctx2.panics == 0, "independent KeelRts do not collide on owner_rt");
        CHECK(mtx->shared->mode == (uint8_t)KEEL_MTX_VAL_SCALAR &&
              mtx->shared->scalar_val.tag == KEEL_VAL_INT &&
              mtx->shared->scalar_val.payload == 2000, "shared mutex serialized increments");
    }
#endif

    /* 3. Non-power-of-two Channel ring buffer wraparound (cap = 3) */
    {
        CHECK(keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 0) == KEEL_OK, "ch3 created");
        KeelObjChannel *ch = (KeelObjChannel *)keel_val_as_obj(f->hdr.slots[0]);
        ch->shared->msg_cap = 3u;
        ch->shared->msgs = (KeelChanMsg *)calloc(3u, sizeof(KeelChanMsg));
        CHECK(ch->shared->msgs != NULL, "ch3 msgs alloc");
        f->hdr.slots[0] = keel_val_obj(&ch->hdr);
        int32_t sargs[2] = { 0, 1 };
        int32_t rargs[1] = { 0 };
        for (int64_t round = 0; round < 5; round++) {
            f->hdr.slots[1] = keel_val_int(round * 2 + 1);
            CHECK(keel_rt_channel_op(rt, f, 2, "send", sargs, 2, 0, 0) == KEEL_OK, "ch3 send a");
            f->hdr.slots[1] = keel_val_int(round * 2 + 2);
            CHECK(keel_rt_channel_op(rt, f, 2, "send", sargs, 2, 0, 0) == KEEL_OK, "ch3 send b");
            CHECK(keel_rt_channel_op(rt, f, 3, "recv", rargs, 1, 0, 0) == KEEL_OK, "ch3 recv a");
            keel_rt_payload(rt, f, 4, 3, 0);
            CHECK(f->hdr.slots[4].payload == round * 2 + 1, "ch3 wrap fifo a");
            CHECK(keel_rt_channel_op(rt, f, 3, "recv", rargs, 1, 0, 0) == KEEL_OK, "ch3 recv b");
            keel_rt_payload(rt, f, 4, 3, 0);
            CHECK(f->hdr.slots[4].payload == round * 2 + 2, "ch3 wrap fifo b");
        }
    }

    keel_frame_free_rt(rt, f);
    keel_sched_task_active_remove(rt, t);
    rt->current_task = NULL;
    rt->root_task = NULL;
    keel_rt_destroy(rt);

    /* 4. Fast-scalar par.map probe/bailout frees guards and unlocks spliced mutex frames */
    {
        static const KeelFnDesc bail_fns[] = {
            { "bail_cb",   fn_fast_bail_probe_cb, 1, p1, 4, 0 },
            { "bail_lock", fn_bail_lock_body,     1, p1, 2, 0 },
            { "main",      fn_fast_bail_driver,   0, NULL, 6, 0 }
        };
        static const KeelModule bail_mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 3, bail_fns
        };
        KeelRt *brt = keel_rt_create(&bail_mod, 64, false);
        const char *old_pt = getenv("KEEL_PAR_THREADS");
        char saved_pt[32] = {0};
        if (old_pt) snprintf(saved_pt, sizeof(saved_pt), "%s", old_pt);
        par_test_set_env("KEEL_PAR_THREADS", "4");
        KeelVal bval = keel_val_unit();
        KeelObjFailure *bfail = NULL;
        bool bok = keel_rt_run_entry(brt, "main", &bval, &bfail);
        if (!bok && bfail && bfail->primary) {
            fprintf(stderr, "fast_bail_driver unexpected panic: %s\n", bfail->primary->data);
        }
        CHECK(bok && bval.tag == KEEL_VAL_INT && bval.payload == 1, "fast-scalar par.map bailout cleanup ok");
        par_test_set_env("KEEL_PAR_THREADS", saved_pt[0] ? saved_pt : NULL);
        keel_rt_destroy(brt);
    }
}
