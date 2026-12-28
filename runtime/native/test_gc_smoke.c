#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"
#include "keel_cabi.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(_WIN32) && !defined(__wasi__)
#include <pthread.h>
#endif

static uint32_t g_checks = 0u;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        exit(1); \
    } \
    (void)keel_atomic_fetch_add_u32(&g_checks, 1u); \
} while (0)

/* ============================================================================
 * 1. Float Formatting Exact Parity Tests
 * ============================================================================ */

static void check_float_eq(double f, const char *expected) {
    char buf[64];
    keel_format_float(f, buf, sizeof(buf));
    if (strcmp(buf, expected) != 0) {
        fprintf(stderr, "FAIL float_fmt: expected '%s', got '%s'\n", expected, buf);
        exit(1);
    }
    (void)keel_atomic_fetch_add_u32(&g_checks, 1u);
}

static void test_float_formatting(void) {
    double pos_zero = 0.0;
    double neg_zero = -0.0;
    double nan_val = pos_zero / pos_zero;
    double pos_inf = 1.0 / pos_zero;
    double neg_inf = -1.0 / pos_zero;

    check_float_eq(pos_zero, "0.");
    check_float_eq(neg_zero, "-0.");
    check_float_eq(nan_val, "NaN");
    check_float_eq(pos_inf, "+inf");
    check_float_eq(neg_inf, "-inf");
    check_float_eq(1e-6, "1e-06");
    check_float_eq(1e-5, "1e-05");
    check_float_eq(1e-4, "0.0001");
    check_float_eq(0.125, "0.125");
    check_float_eq(0.1, "0.1");
    check_float_eq(3.141592653589793, "3.14159265359");
    check_float_eq(1e20, "1e+20");
    check_float_eq(123456789012.0, "123456789012.");
    check_float_eq(1e12, "1e+12");
    check_float_eq(1e11, "100000000000.");
    check_float_eq(-42.5, "-42.5");
    check_float_eq(5e-324, "4.94065645841e-324");
    check_float_eq(1.7976931348623157e+308, "1.79769313486e+308");
}

/* ============================================================================
 * 2. Generational GC Tests: Minor GC, Write Barrier, Major Mark-Sweep
 * ============================================================================ */

static const char *const k_box_fields[] = { "val" };
static const KeelSchema k_gc_schemas[] = {
    { "Box", KEEL_SCHEMA_CLASS, 1, k_box_fields }
};

static int32_t fn_gc_stress(KeelRt *rt, KeelFrame *f) {
    /* slots:
     * 0: Class Box (will become OLD)
     * 1: Cell (will become OLD)
     * 2: MutList (will become OLD)
     * 3: MutMap (will become OLD)
     * 4: tmp / key
     * 5: tmp / val
     * 6: alias of Box (for ref_eq across minor GC)
     * 7: result
     */
    f->hdr.slots[4] = keel_val_int(1);
    int32_t c_args[1] = { 4 };
    CHECK(keel_rt_construct(rt, f, 0, 0, c_args, 1) == KEEL_OK, "construct Box");
    f->hdr.slots[6] = f->hdr.slots[0]; /* alias */
    CHECK(keel_rt_cell_new(rt, f, 1, 4) == KEEL_OK, "cell_new");
    CHECK(keel_rt_collection_new(rt, f, 2, KEEL_LAYOUT_MUT_LIST) == KEEL_OK, "mut_list");
    CHECK(keel_rt_collection_new(rt, f, 3, KEEL_LAYOUT_MUT_MAP) == KEEL_OK, "mut_map");

    /* Allocate garbage strings to trigger minor GC and promote slots 0..3 to OLD gen */
    for (int i = 0; i < 400; i++) {
        char buf[64];
        snprintf(buf, sizeof(buf), "garbage-before-barrier-%d", i);
        CHECK(keel_rt_lit_str(rt, f, 5, buf, (int32_t)strlen(buf)) == KEEL_OK, "garbage str");
    }
    CHECK(rt->gc_stats.minor_gcs > 0, "minor GC should have triggered");
    CHECK(rt->gc_stats.promoted_objs > 0, "live objects should have been promoted");

    /* Verify Box, Cell, MutList, MutMap are now in OLD gen */
    CHECK((keel_val_as_obj(f->hdr.slots[0])->flags & KEEL_GC_OLD) != 0, "Box promoted to old gen");
    CHECK((keel_val_as_obj(f->hdr.slots[1])->flags & KEEL_GC_OLD) != 0, "Cell promoted to old gen");
    CHECK((keel_val_as_obj(f->hdr.slots[2])->flags & KEEL_GC_OLD) != 0, "MutList promoted to old gen");
    CHECK((keel_val_as_obj(f->hdr.slots[3])->flags & KEEL_GC_OLD) != 0, "MutMap promoted to old gen");

    /* Verify Ref_eq preserved across minor GC forwarding */
    CHECK(keel_rt_ref_eq(rt, f, 7, 0, 6) == KEEL_OK, "ref_eq");
    CHECK(f->hdr.slots[7].tag == KEEL_VAL_BOOL && f->hdr.slots[7].payload == 1, "Box alias identity preserved");

    /* Allocate fresh YOUNG strings and store them ONLY into OLD containers (triggers write barriers!) */
    uint64_t wb_before = rt->gc_stats.write_barriers;
    CHECK(keel_rt_lit_str(rt, f, 5, "young-in-class", 14) == KEEL_OK, "young class str");
    CHECK((keel_val_as_obj(f->hdr.slots[5])->flags & KEEL_GC_OLD) == 0, "str is young");
    CHECK(keel_rt_field_set(rt, f, 7, 0, 5, "val", -1) == KEEL_OK, "class field_set");

    CHECK(keel_rt_lit_str(rt, f, 5, "young-in-cell", 13) == KEEL_OK, "young cell str");
    CHECK(keel_rt_cell_set(rt, f, 7, 1, 5) == KEEL_OK, "cell_set");

    CHECK(keel_rt_lit_str(rt, f, 5, "young-in-list", 13) == KEEL_OK, "young list str");
    int32_t push_args[2] = { 2, 5 };
    CHECK(keel_rt_collection_op(rt, f, 7, "push", push_args, 2, -1, 0) == KEEL_OK, "mutlist push");

    CHECK(keel_rt_lit_str(rt, f, 4, "k1", 2) == KEEL_OK, "young map key");
    CHECK(keel_rt_lit_str(rt, f, 5, "young-in-map", 12) == KEEL_OK, "young map val");
    int32_t ins_args[3] = { 3, 4, 5 };
    CHECK(keel_rt_collection_op(rt, f, 7, "insert", ins_args, 3, -1, 0) == KEEL_OK, "mutmap insert");

    /* Clear temporary slots 4 & 5 so the ONLY references to those young strings are from OLD objects! */
    f->hdr.slots[4] = keel_val_unit();
    f->hdr.slots[5] = keel_val_unit();
    CHECK(rt->gc_stats.write_barriers > wb_before, "write barrier recorded old->young pointers");

    /* Force another minor GC + overwrite nursery with fresh garbage */
    keel_gc_minor(rt);
    for (int i = 0; i < 100; i++) {
        CHECK(keel_rt_lit_str(rt, f, 5, "overwrite-nursery-zzzzzzzzzzzz", 30) == KEEL_OK, "overwrite");
    }
    f->hdr.slots[5] = keel_val_unit();

    /* Verify every single young object stored into OLD containers survived intact! */
    CHECK(keel_rt_field_get(rt, f, 7, 0, "val", -1) == KEEL_OK, "read Box.val");
    KeelObjString *s0 = (KeelObjString *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(s0 && s0->hdr.kind == KEEL_OBJ_STRING && strcmp(s0->data, "young-in-class") == 0, "class write barrier survived");

    CHECK(keel_rt_cell_get(rt, f, 7, 1) == KEEL_OK, "read Cell");
    KeelObjString *s1 = (KeelObjString *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(s1 && s1->hdr.kind == KEEL_OBJ_STRING && strcmp(s1->data, "young-in-cell") == 0, "cell write barrier survived");

    f->hdr.slots[4] = keel_val_int(0);
    CHECK(keel_rt_index(rt, f, 7, 2, 4, -1) == KEEL_OK, "read MutList[0]");
    KeelObjString *s2 = (KeelObjString *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(s2 && s2->hdr.kind == KEEL_OBJ_STRING && strcmp(s2->data, "young-in-list") == 0, "list write barrier survived");

    CHECK(keel_rt_lit_str(rt, f, 4, "k1", 2) == KEEL_OK, "lookup key");
    int32_t get_args[2] = { 3, 4 };
    CHECK(keel_rt_collection_op(rt, f, 7, "get", get_args, 2, -1, 0) == KEEL_OK, "mutmap get");
    CHECK(keel_rt_tag_eq(f, 7, "Some") == 1, "map found Some");
    CHECK(keel_rt_payload(rt, f, 7, 7, 0) == KEEL_OK, "map payload");
    KeelObjString *s3 = (KeelObjString *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(s3 && s3->hdr.kind == KEEL_OBJ_STRING && strcmp(s3->data, "young-in-map") == 0, "map write barrier survived");

    /* Major mark-sweep GC test: promote a batch of objects to old gen, drop them, sweep! */
    for (int i = 0; i < 200; i++) {
        CHECK(keel_rt_lit_str(rt, f, 5, "to-be-promoted-and-swept-0123456789", 35) == KEEL_OK, "alloc old garbage");
        keel_gc_minor(rt); /* promotes slot 5 to old gen */
    }
    f->hdr.slots[4] = keel_val_unit();
    f->hdr.slots[5] = keel_val_unit();
    f->hdr.slots[7] = keel_val_unit();
    size_t old_before_major = rt->old_count;
    keel_gc_major(rt);
    CHECK(rt->gc_stats.major_gcs > 0, "major GC ran");
    CHECK(rt->gc_stats.major_swept_objs >= 190, "major GC swept dead old objects");
    CHECK(rt->old_count < old_before_major, "old live count decreased");

    /* Confirm live objects STILL intact after major mark-sweep */
    CHECK(keel_rt_field_get(rt, f, 7, 0, "val", -1) == KEEL_OK, "read Box.val post-major");
    s0 = (KeelObjString *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(s0 && strcmp(s0->data, "young-in-class") == 0, "live object survived major GC");

    f->hdr.result = keel_val_int(42);
    return KEEL_STEP_DONE;
}

static void test_gc_generations(void) {
    static const KeelFnDesc fns[] = {
        { "main", fn_gc_stress, 0, NULL, 8, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 1, k_gc_schemas, 0, NULL, 1, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, true);
    /* Force small nursery so minor GCs happen frequently even without env var */
    if (rt->nursery_cap > 4096) {
        free(rt->nursery_base);
        rt->nursery_cap = 4096;
        rt->nursery_base = (uint8_t *)malloc(rt->nursery_cap);
        rt->hdr.nursery_cur = rt->nursery_base;
        keel_rt_sync_nursery_limit(rt);
    }
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    CHECK(ok && val.tag == KEEL_VAL_INT && val.payload == 42, "gc stress returned 42");
    keel_gc_print_stats(rt, stderr);
    keel_rt_destroy(rt);
}

/* ============================================================================
 * 3. Cooperative Scheduler: Channels + Async_scope LIFO Cancel + Defer/Recover
 *    + Mutex Poisoning + Par_reduce + CTFE + Nominal Eq/Hashable + UTF-8
 * ============================================================================ */

static const KeelSpan k_sched_spans[] = {
    { "smoke.keel", 0, 10, 1, 1 },
    { "smoke.keel", 11, 20, 2, 1 }
};

/* --- Helper closures for scheduler test ---
 * fn 0: main
 * fn 1: producer(ch, v1, v2)
 * fn 2: consumer(ch) -> sum
 * fn 3: scope_child(ready, block, label)  [defers trace(label), sends ready, blocks on block.recv]
 * fn 4: scope_child_defer(label)          [traces label]
 * fn 5: scope_body(scope)                 [spawns older & younger, waits 2 ready, returns 99]
 * fn 6: defer_panic_one()                 [trace("first"); panic("cleanup one")]
 * fn 7: defer_panic_two()                 [trace("second"); panic("cleanup two")]
 * fn 8: explode()                         [defer 1, defer 2, panic("original")]
 * fn 9: mutex_ok_cb(guard)                [set(42), return get()]
 * fn 10: mutex_fail_cb(guard)             [set(5), panic("broken")]
 * fn 11: sub_cb(a, b)                     [return a - b]
 * fn 12: const_A_init()                   [Const_get B + 1]
 * fn 13: const_B_init()                   [return 41]
 * fn 14: Key.eq(a, b)                     [a.n % 2 == b.n % 2]
 * fn 15: Key.hash(self, state)            [state.write_int(self.n % 2)]
 */

static const int32_t k_p1[] = { 0 };
static const int32_t k_p2[] = { 0, 1 };
static const int32_t k_p3[] = { 0, 1, 2 };

static const char *const k_key_fields[] = { "n", "name" };
static const KeelSchema k_sched_schemas[] = {
    { "Key", KEEL_SCHEMA_RECORD, 2, k_key_fields }
};

static const KeelConstInit k_sched_consts[] = {
    { "A", 12 },
    { "B", 13 }
};

/* fn 1: producer(ch=0, v1=1, v2=2) */
static int32_t fn_producer(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        int32_t args[2] = { 0, 1 };
        st = keel_rt_channel_op(rt, f, 3, "send", args, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        st = keel_rt_async_await(rt, f, 3, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    case 2: {
        int32_t args[2] = { 0, 2 };
        st = keel_rt_channel_op(rt, f, 3, "send", args, 2, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        int32_t args[1] = { 0 };
        st = keel_rt_channel_op(rt, f, 3, "close", args, 1, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 2: consumer(ch=0) -> Int (sum until None) */
static int32_t fn_consumer(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        f->hdr.slots[1] = keel_val_int(0); /* acc */
        /* fallthrough */
    case 1: {
        int32_t args[1] = { 0 };
        st = keel_rt_channel_op(rt, f, 2, "recv", args, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        if (keel_rt_tag_eq(f, 2, "None")) {
            f->hdr.result = f->hdr.slots[1];
            return KEEL_STEP_DONE;
        }
        st = keel_rt_payload(rt, f, 3, 2, 0);
        if (st != KEEL_OK) return st;
        st = keel_rt_binary(rt, f, 1, "+", 1, 3, 0, 3);
        if (st != KEEL_OK) return st;
        f->hdr.pc = 1;
        return fn_consumer(rt, f);
    }
    return KEEL_STEP_DONE;
}

/* fn 4: scope_child_defer(label=0) */
static int32_t fn_scope_child_defer(KeelRt *rt, KeelFrame *f) {
    int32_t st = keel_rt_trace(rt, f, 1, 0);
    if (st != KEEL_OK) return st;
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

/* fn 3: scope_child(ready=0, block=1, label=2) */
static int32_t fn_scope_child(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        int32_t cap[1] = { 2 };
        st = keel_rt_closure_make(rt, f, 3, 4, cap, 1);
        if (st != KEEL_OK) return st;
        st = keel_rt_defer_push(rt, f, 4, 3);
        if (st != KEEL_OK) return st;
        f->hdr.slots[4] = keel_val_int(1);
        int32_t sargs[2] = { 0, 4 };
        st = keel_rt_channel_op(rt, f, 5, "send", sargs, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 1 };
        st = keel_rt_channel_op(rt, f, 5, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        st = keel_rt_defer_run(rt, f, 5, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    case 3:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 5: scope_body(scope=0) */
static int32_t fn_scope_body(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        st = keel_rt_channel_op(rt, f, 1, "new", NULL, 0, 0, 1); /* ready */
        if (st != KEEL_OK) return st;
        st = keel_rt_channel_op(rt, f, 2, "new", NULL, 0, 0, 1); /* block */
        if (st != KEEL_OK) return st;
        st = keel_rt_lit_str(rt, f, 3, "older", 5);
        if (st != KEEL_OK) return st;
        int32_t caps1[3] = { 1, 2, 3 };
        st = keel_rt_closure_make(rt, f, 4, 3, caps1, 3);
        if (st != KEEL_OK) return st;
        st = keel_rt_async_spawn(rt, f, 5, 4, 0);
        if (st != KEEL_OK) return st;

        st = keel_rt_lit_str(rt, f, 3, "younger", 7);
        if (st != KEEL_OK) return st;
        int32_t caps2[3] = { 1, 2, 3 };
        st = keel_rt_closure_make(rt, f, 4, 3, caps2, 3);
        if (st != KEEL_OK) return st;
        st = keel_rt_async_spawn(rt, f, 6, 4, 0);
        if (st != KEEL_OK) return st;

        int32_t rargs[1] = { 1 };
        st = keel_rt_channel_op(rt, f, 7, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        int32_t rargs[1] = { 1 };
        st = keel_rt_channel_op(rt, f, 7, "recv", rargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        f->hdr.result = keel_val_int(99);
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 6: defer_panic_one() */
static int32_t fn_defer_one(KeelRt *rt, KeelFrame *f) {
    keel_rt_lit_str(rt, f, 0, "first", 5);
    keel_rt_trace(rt, f, 1, 0);
    keel_rt_lit_str(rt, f, 0, "cleanup one", 11);
    return keel_rt_panic(rt, f, 0, 0);
}

/* fn 7: defer_panic_two() */
static int32_t fn_defer_two(KeelRt *rt, KeelFrame *f) {
    keel_rt_lit_str(rt, f, 0, "second", 6);
    keel_rt_trace(rt, f, 1, 0);
    keel_rt_lit_str(rt, f, 0, "cleanup two", 11);
    return keel_rt_panic(rt, f, 0, 1);
}

/* fn 8: explode() */
static int32_t fn_explode(KeelRt *rt, KeelFrame *f) {
    keel_rt_closure_make(rt, f, 0, 6, NULL, 0);
    keel_rt_defer_push(rt, f, 1, 0);
    keel_rt_closure_make(rt, f, 0, 7, NULL, 0);
    keel_rt_defer_push(rt, f, 1, 0);
    keel_rt_lit_str(rt, f, 0, "original", 8);
    return keel_rt_panic(rt, f, 0, 0);
}

/* fn 9: mutex_ok_cb(guard=0) */
static int32_t fn_mutex_ok(KeelRt *rt, KeelFrame *f) {
    f->hdr.slots[1] = keel_val_int(42);
    int32_t sargs[2] = { 0, 1 };
    keel_rt_mutex_op(rt, f, 2, "set", sargs, 2, 0, 1);
    int32_t gargs[1] = { 0 };
    keel_rt_mutex_op(rt, f, 2, "get", gargs, 1, 0, 1);
    f->hdr.result = f->hdr.slots[2];
    return KEEL_STEP_DONE;
}

/* fn 10: mutex_fail_cb(guard=0) */
static int32_t fn_mutex_fail(KeelRt *rt, KeelFrame *f) {
    f->hdr.slots[1] = keel_val_int(5);
    int32_t sargs[2] = { 0, 1 };
    keel_rt_mutex_op(rt, f, 2, "set", sargs, 2, 0, 1);
    keel_rt_lit_str(rt, f, 2, "broken", 6);
    return keel_rt_panic(rt, f, 2, 1);
}

/* fn 11: sub_cb(a=0, b=1) */
static int32_t fn_sub_cb(KeelRt *rt, KeelFrame *f) {
    int32_t st = keel_rt_binary(rt, f, 2, "-", 0, 1, 0, 1);
    if (st != KEEL_OK) return st;
    f->hdr.result = f->hdr.slots[2];
    return KEEL_STEP_DONE;
}

/* fn 12: const A = B + 1 */
static int32_t fn_const_a(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        st = keel_rt_tick(rt, f, 0);
        if (st != KEEL_OK) return st;
        st = keel_rt_const_get(rt, f, 0, 1, 0, 1); /* B */
        if (st != KEEL_OK) return st;
        /* fallthrough */
    case 1:
        f->hdr.slots[1] = keel_val_int(1);
        st = keel_rt_binary(rt, f, 2, "+", 0, 1, 0, 2);
        if (st != KEEL_OK) return st;
        f->hdr.result = f->hdr.slots[2];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

/* fn 13: const B = 41 */
static int32_t fn_const_b(KeelRt *rt, KeelFrame *f) {
    int32_t st = keel_rt_tick(rt, f, 0);
    if (st != KEEL_OK) return st;
    f->hdr.result = keel_val_int(41);
    return KEEL_STEP_DONE;
}

/* fn 14: Key.eq(a=0, b=1) -> a.n % 2 == b.n % 2 */
static int32_t fn_key_eq(KeelRt *rt, KeelFrame *f) {
    keel_rt_field_get(rt, f, 2, 0, "n", 0);
    keel_rt_field_get(rt, f, 3, 1, "n", 0);
    f->hdr.slots[4] = keel_val_int(2);
    keel_rt_binary(rt, f, 2, "%", 2, 4, 0, 1);
    keel_rt_binary(rt, f, 3, "%", 3, 4, 0, 1);
    keel_rt_binary(rt, f, 5, "==", 2, 3, 0, 1);
    f->hdr.result = f->hdr.slots[5];
    return KEEL_STEP_DONE;
}

/* fn 15: Key.hash(self=0, state=1) -> state.write_int(self.n % 2) */
static int32_t fn_key_hash(KeelRt *rt, KeelFrame *f) {
    keel_rt_field_get(rt, f, 2, 0, "n", 0);
    f->hdr.slots[3] = keel_val_int(2);
    keel_rt_binary(rt, f, 2, "%", 2, 3, 0, 1);
    int32_t wargs[2] = { 1, 2 };
    keel_rt_slice_op(rt, f, 4, "write_int", wargs, 2, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

/* fn 0: main orchestrating all runtime checks */
static int32_t fn_sched_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        /* A. CTFE Const_get A == 42 */
        st = keel_rt_const_get(rt, f, 0, 0, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(f->hdr.slots[0].tag == KEEL_VAL_INT && f->hdr.slots[0].payload == 42, "CTFE forward const A == 42");

        /* B. 2 async tasks communicating over Channel + Task.join */
        keel_rt_channel_op(rt, f, 1, "new", NULL, 0, 0, 2);
        f->hdr.slots[2] = keel_val_int(17);
        f->hdr.slots[3] = keel_val_int(25);
        int32_t pcaps[3] = { 1, 2, 3 };
        keel_rt_closure_make(rt, f, 4, 1, pcaps, 3);
        keel_rt_async_spawn(rt, f, 5, 4, 0); /* producer task */

        int32_t ccaps[1] = { 1 };
        keel_rt_closure_make(rt, f, 4, 2, ccaps, 1);
        keel_rt_async_spawn(rt, f, 6, 4, 0); /* consumer task */

        int32_t jargs[1] = { 6 };
        st = keel_rt_task_op(rt, f, 7, "join", jargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        CHECK(keel_rt_tag_eq(f, 7, "Ok") == 1, "consumer join Ok");
        keel_rt_payload(rt, f, 8, 7, 0);
        CHECK(f->hdr.slots[8].tag == KEEL_VAL_INT && f->hdr.slots[8].payload == 42, "channel sum == 42");

        int32_t jargs[1] = { 5 };
        st = keel_rt_task_op(rt, f, 7, "join", jargs, 1, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        /* C. Async_scope LIFO cancellation */
        keel_rt_closure_make(rt, f, 4, 5, NULL, 0);
        st = keel_rt_async_scope(rt, f, 7, 4, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4: {
        CHECK(f->hdr.slots[7].tag == KEEL_VAL_INT && f->hdr.slots[7].payload == 99, "async_scope returned 99");
        CHECK(rt->trace_count == 2, "scope cancelled 2 children");
        KeelObjString *t0 = (KeelObjString *)keel_val_as_obj(rt->traces[0]);
        KeelObjString *t1 = (KeelObjString *)keel_val_as_obj(rt->traces[1]);
        CHECK(strcmp(t0->data, "younger") == 0 && strcmp(t1->data, "older") == 0, "LIFO cancel order");

        /* D. defer LIFO unwind + suppressed failures + recover */
        keel_rt_recover_enter(rt, f, 9, 6, 10);
        st = keel_rt_call_direct(rt, f, 7, 8, NULL, 0, 0, 5);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 5:
        CHECK(false, "explode should not return normally");
        return KEEL_STEP_DONE;
    case 6: {
        /* Recover handler: slot 10 holds Failure("original", ["cleanup two", "cleanup one"]) */
        keel_rt_field_get(rt, f, 11, 10, "primary", 0);
        KeelObjString *prim = (KeelObjString *)keel_val_as_obj(f->hdr.slots[11]);
        CHECK(prim && strcmp(prim->data, "original") == 0, "recovered primary == original");
        keel_rt_field_get(rt, f, 12, 10, "suppressed", 0);
        KeelObjList *sup = (KeelObjList *)keel_val_as_obj(f->hdr.slots[12]);
        CHECK(sup && sup->len == 2, "2 suppressed failures");
        KeelObjString *sm0 = (KeelObjString *)keel_val_as_obj(keel_list_get(sup, 0));
        KeelObjString *sm1 = (KeelObjString *)keel_val_as_obj(keel_list_get(sup, 1));
        CHECK(strcmp(sm0->data, "cleanup two") == 0 && strcmp(sm1->data, "cleanup one") == 0, "LIFO suppressed");

        /* E. Mutex lock, panic poisoning, and poisoned rejection */
        f->hdr.slots[11] = keel_val_int(1);
        int32_t mnew[1] = { 11 };
        keel_rt_mutex_op(rt, f, 13, "new", mnew, 1, 0, 7);
        keel_rt_closure_make(rt, f, 14, 9, NULL, 0);
        int32_t wargs[2] = { 13, 14 };
        st = keel_rt_mutex_op(rt, f, 15, "with_lock", wargs, 2, 0, 7);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 7: {
        CHECK(f->hdr.slots[15].tag == KEEL_VAL_INT && f->hdr.slots[15].payload == 42, "mutex with_lock == 42");
        keel_rt_recover_enter(rt, f, 9, 9, 10);
        keel_rt_closure_make(rt, f, 14, 10, NULL, 0);
        int32_t wargs[2] = { 13, 14 };
        st = keel_rt_mutex_op(rt, f, 15, "with_lock", wargs, 2, 0, 8);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 8:
        CHECK(false, "mutex_fail should have panicked");
        return KEEL_STEP_DONE;
    case 9: {
        keel_rt_field_get(rt, f, 11, 10, "primary", 0);
        CHECK(strcmp(((KeelObjString *)keel_val_as_obj(f->hdr.slots[11]))->data, "broken") == 0, "mutex panic broken");

        /* Now try locking poisoned mutex -> must panic with "mutex poisoned" */
        keel_rt_recover_enter(rt, f, 9, 11, 10);
        keel_rt_closure_make(rt, f, 14, 9, NULL, 0);
        int32_t wargs[2] = { 13, 14 };
        st = keel_rt_mutex_op(rt, f, 15, "with_lock", wargs, 2, 0, 10);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 10:
        CHECK(false, "poisoned mutex should have panicked");
        return KEEL_STEP_DONE;
    case 11: {
        keel_rt_field_get(rt, f, 11, 10, "primary", 0);
        CHECK(strcmp(((KeelObjString *)keel_val_as_obj(f->hdr.slots[11]))->data, "mutex poisoned") == 0, "mutex poisoned");

        /* F. Par_reduce canonical split_at(len/2): [2, 4, 6, 8, 10] with (a,b)=>a-b == Some(-10) */
        f->hdr.slots[0] = keel_val_int(2);
        f->hdr.slots[1] = keel_val_int(4);
        f->hdr.slots[2] = keel_val_int(6);
        f->hdr.slots[3] = keel_val_int(8);
        f->hdr.slots[4] = keel_val_int(10);
        int32_t largs[5] = { 0, 1, 2, 3, 4 };
        keel_rt_list_make(rt, f, 16, largs, 5);
        keel_rt_closure_make(rt, f, 17, 11, NULL, 0);
        st = keel_rt_par_reduce(rt, f, 18, 16, 17, 0, 12);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 12: {
        CHECK(keel_rt_tag_eq(f, 18, "Some") == 1, "par_reduce Some");
        keel_rt_payload(rt, f, 19, 18, 0);
        CHECK(f->hdr.slots[19].tag == KEEL_VAL_INT && f->hdr.slots[19].payload == -10, "par_reduce == -10");

        /* G. Nominal Eq/Hashable inside MutMap: Key(1,"a")->42, Key(3,"b")->13, get(Key(5,"c"))==Some(13) */
        keel_rt_collection_new(rt, f, 16, KEEL_LAYOUT_MUT_MAP);
        f->hdr.slots[0] = keel_val_int(1);
        keel_rt_lit_str(rt, f, 1, "a", 1);
        int32_t k1[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, k1, 2);
        f->hdr.slots[3] = keel_val_int(42);
        int32_t iargs1[3] = { 16, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", iargs1, 3, 0, 13);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 13: {
        f->hdr.slots[0] = keel_val_int(3);
        keel_rt_lit_str(rt, f, 1, "b", 1);
        int32_t k2[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, k2, 2);
        f->hdr.slots[3] = keel_val_int(13);
        int32_t iargs2[3] = { 16, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", iargs2, 3, 0, 14);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 14: {
        f->hdr.slots[0] = keel_val_int(5);
        keel_rt_lit_str(rt, f, 1, "c", 1);
        int32_t k3[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, k3, 2);
        int32_t gargs[2] = { 16, 2 };
        st = keel_rt_collection_op(rt, f, 17, "get", gargs, 2, 0, 15);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 15: {
        CHECK(keel_rt_tag_eq(f, 17, "Some") == 1, "nominal map get Some");
        keel_rt_payload(rt, f, 18, 17, 0);
        CHECK(f->hdr.slots[18].tag == KEEL_VAL_INT && f->hdr.slots[18].payload == 13, "nominal map == 13");

        /* H. UTF-8 show_value & OCaml escaping parity: ("\233\155\170", '雪', Bytes("\255")) */
        static const char utf8_snow[] = "\xE9\x9B\xAA";
        static const uint8_t raw_ff[] = { 0xFF };
        keel_rt_lit_str(rt, f, 0, utf8_snow, 3);
        f->hdr.slots[1] = keel_val_rune(0x96EA);
        keel_rt_lit_bytes(rt, f, 2, raw_ff, 1);
        int32_t targs[3] = { 0, 1, 2 };
        keel_rt_tuple_make(rt, f, 3, targs, 3);

        KeelStrBuf sb;
        keel_sb_init(&sb);
        keel_sb_show_value(rt, &sb, f->hdr.slots[3]);
        const char *want = "(\"\\233\\155\\170\", '\xE9\x9B\xAA', Bytes(\"\\255\"))";
        CHECK(strcmp(sb.data, want) == 0, "utf8 & OCaml escape show_value parity");
        keel_sb_free(&sb);

        /* Invalid UTF-8 Bytes.to_string -> Err("invalid UTF-8") */
        int32_t sargs[1] = { 2 };
        keel_rt_str_op(rt, f, 4, "to_string", sargs, 1, 0);
        CHECK(keel_rt_tag_eq(f, 4, "Err") == 1, "invalid utf8 Err");

        /* I. Map == Map with nominal Eq/Hashable keys in opposite insertion order */
        keel_rt_collection_new(rt, f, 15, KEEL_LAYOUT_MAP);
        keel_rt_collection_new(rt, f, 16, KEEL_LAYOUT_MAP);
        f->hdr.slots[0] = keel_val_int(0);
        keel_rt_lit_str(rt, f, 1, "even0", 5);
        int32_t km1[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, km1, 2);
        f->hdr.slots[3] = keel_val_int(100);
        int32_t ia1[3] = { 15, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", ia1, 3, 0, 16);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 16: {
        f->hdr.slots[0] = keel_val_int(1);
        keel_rt_lit_str(rt, f, 1, "odd1", 4);
        int32_t km2[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, km2, 2);
        f->hdr.slots[3] = keel_val_int(200);
        int32_t ia2[3] = { 15, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", ia2, 3, 0, 17);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 17: {
        /* Second map inserts odd first, then even with different Key.n/name but same n % 2 */
        f->hdr.slots[0] = keel_val_int(3);
        keel_rt_lit_str(rt, f, 1, "odd3", 4);
        int32_t km3[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, km3, 2);
        f->hdr.slots[3] = keel_val_int(200);
        int32_t ia3[3] = { 16, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", ia3, 3, 0, 18);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 18: {
        f->hdr.slots[0] = keel_val_int(4);
        keel_rt_lit_str(rt, f, 1, "even4", 5);
        int32_t km4[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, km4, 2);
        f->hdr.slots[3] = keel_val_int(100);
        int32_t ia4[3] = { 16, 2, 3 };
        st = keel_rt_collection_op(rt, f, 17, "insert", ia4, 3, 0, 19);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 19: {
        st = keel_rt_binary(rt, f, 17, "==", 15, 16, 0, 20);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 20: {
        CHECK(f->hdr.slots[17].tag == KEEL_VAL_BOOL && f->hdr.slots[17].payload == 1,
              "nominal Map == Map independent of insertion order");
        f->hdr.result = keel_val_bool(true);
        return KEEL_STEP_DONE;
    }
    }
    return KEEL_STEP_DONE;
}

static void test_scheduler_and_runtime(void) {
    static const KeelFnDesc fns[] = {
        { "main",        fn_sched_main,        0, NULL, 20, 0 },
        { "producer",    fn_producer,          3, k_p3,  4, 0 },
        { "consumer",    fn_consumer,          1, k_p1,  4, 0 },
        { "scope_child", fn_scope_child,       3, k_p3,  6, 0 },
        { "child_defer", fn_scope_child_defer, 1, k_p1,  2, 0 },
        { "scope_body",  fn_scope_body,        1, k_p1,  8, 0 },
        { "defer_one",   fn_defer_one,         0, NULL,  2, 0 },
        { "defer_two",   fn_defer_two,         0, NULL,  2, 0 },
        { "explode",     fn_explode,           0, NULL,  2, 0 },
        { "mutex_ok",    fn_mutex_ok,          1, k_p1,  3, 0 },
        { "mutex_fail",  fn_mutex_fail,        1, k_p1,  3, 0 },
        { "sub_cb",      fn_sub_cb,            2, k_p2,  3, 0 },
        { "const_a",     fn_const_a,           0, NULL,  3, 0 },
        { "const_b",     fn_const_b,           0, NULL,  1, 0 },
        { "Key.eq",      fn_key_eq,            2, k_p2,  6, 0 },
        { "Key.hash",    fn_key_hash,          2, k_p2,  5, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION,
        2, k_sched_spans,
        1, k_sched_schemas,
        2, k_sched_consts,
        16, fns
    };

    KeelRt *rt = keel_rt_create(&mod, 512, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    if (!ok) {
        fprintf(stderr, "FAIL scheduler test panicked: %s\n",
                (fail && fail->primary) ? fail->primary->data : "unknown");
        exit(1);
    }
    CHECK(val.tag == KEEL_VAL_BOOL && val.payload == 1, "scheduler suite returned true");
    keel_rt_destroy(rt);
}

/* ============================================================================
 * 4. CTFE Budget & Cycle & Panic Error Tests
 * ============================================================================ */

static int32_t fn_ctfe_inf_loop(KeelRt *rt, KeelFrame *f) {
    for (;;) {
        int32_t st = keel_rt_tick(rt, f, 0);
        if (st != KEEL_OK) return st;
    }
}

static int32_t fn_ctfe_cyc_a(KeelRt *rt, KeelFrame *f) {
    return keel_rt_const_get(rt, f, 0, 1, 0, 1);
}

static int32_t fn_ctfe_cyc_b(KeelRt *rt, KeelFrame *f) {
    return keel_rt_const_get(rt, f, 0, 0, 0, 1);
}

static int32_t fn_ctfe_div0(KeelRt *rt, KeelFrame *f) {
    f->hdr.slots[0] = keel_val_int(1);
    f->hdr.slots[1] = keel_val_int(0);
    return keel_rt_binary(rt, f, 2, "/", 0, 1, 0, 1);
}

static int32_t fn_noop_main(KeelRt *rt, KeelFrame *f) {
    (void)rt;
    f->hdr.result = keel_val_int(0);
    return KEEL_STEP_DONE;
}

static void test_ctfe_errors(void) {
    /* 1. Step budget exceeded */
    {
        static const KeelConstInit cs[] = { { "BAD", 1 } };
        static const KeelFnDesc fns[] = {
            { "main", fn_noop_main, 0, NULL, 1, 0 },
            { "bad",  fn_ctfe_inf_loop, 0, NULL, 1, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 1, cs, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "constant evaluation step budget exceeded") == 0,
              "CTFE step budget error");
        keel_rt_destroy(rt);
    }
    /* 2. Cyclic constant */
    {
        static const KeelConstInit cs[] = { { "A", 1 }, { "B", 2 } };
        static const KeelFnDesc fns[] = {
            { "main", fn_noop_main, 0, NULL, 1, 0 },
            { "ca",   fn_ctfe_cyc_a, 0, NULL, 1, 0 },
            { "cb",   fn_ctfe_cyc_b, 0, NULL, 1, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 2, cs, 3, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "cyclic constant A") == 0, "CTFE cycle error");
        keel_rt_destroy(rt);
    }
    /* 3. CTFE panic wrapping */
    {
        static const KeelConstInit cs[] = { { "BAD", 1 } };
        static const KeelFnDesc fns[] = {
            { "main", fn_noop_main, 0, NULL, 1, 0 },
            { "bad",  fn_ctfe_div0, 0, NULL, 3, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 1, cs, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "constant BAD panicked: division by zero") == 0,
              "CTFE panic wrapping");
        keel_rt_destroy(rt);
    }
}

static int32_t fn_deadlock_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 1);
        {
            int32_t rargs[1] = { 0 };
            st = keel_rt_channel_op(rt, f, 1, "recv", rargs, 1, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* fallthrough */
    case 1:
        f->hdr.result = f->hdr.slots[1];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_mut_iter_cb(KeelRt *rt, KeelFrame *f) {
    /* captures: slot 0 = mut_list; param: slot 1 = elem */
    int32_t pargs[2] = { 0, 1 };
    keel_rt_collection_op(rt, f, 2, "push", pargs, 2, 0, 1);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_mut_iter_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_collection_new(rt, f, 0, KEEL_LAYOUT_MUT_LIST);
        f->hdr.slots[1] = keel_val_int(10);
        int32_t pa[2] = { 0, 1 };
        keel_rt_collection_op(rt, f, 2, "push", pa, 2, 0, 1);
        int32_t caps[1] = { 0 };
        keel_rt_closure_make(rt, f, 3, 1, caps, 1);
        int32_t fa[2] = { 0, 3 };
        st = keel_rt_collection_op(rt, f, 4, "for_each", fa, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        f->hdr.result = keel_val_unit();
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_deep_rec(KeelRt *rt, KeelFrame *f) {
    /* param: slot 0 = n */
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        if (f->hdr.slots[0].payload == 0) {
            f->hdr.result = keel_val_int(0);
            return KEEL_STEP_DONE;
        }
        f->hdr.slots[1] = keel_val_int(f->hdr.slots[0].payload - 1);
        {
            int32_t args[1] = { 1 };
            st = keel_rt_call_direct(rt, f, 2, 0, args, 1, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* fallthrough */
    case 1:
        f->hdr.result = keel_val_int(f->hdr.slots[2].payload + 1);
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_deep_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0:
        f->hdr.slots[0] = keel_val_int(20);
        {
            int32_t args[1] = { 0 };
            st = keel_rt_call_direct(rt, f, 1, 0, args, 1, 0, 1);
            if (st != KEEL_OK) return st;
        }
        /* fallthrough */
    case 1:
        f->hdr.result = f->hdr.slots[1];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static void test_extra_edge_cases(void) {
    /* 1. Async deadlock */
    {
        static const KeelFnDesc fns[] = { { "main", fn_deadlock_main, 0, NULL, 2, 0 } };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 1, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "async deadlock: no runnable tasks") == 0,
              "async deadlock detected");
        keel_rt_destroy(rt);
    }
    /* 2. Fail-fast collection modified during iteration */
    {
        static const KeelFnDesc fns[] = {
            { "main", fn_mut_iter_main, 0, NULL, 5, 0 },
            { "cb",   fn_mut_iter_cb,   2, k_p2, 3, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "collection modified during iteration") == 0,
              "fail-fast mutation during iteration");
        keel_rt_destroy(rt);
    }
    /* 3. Stack overflow with --max-call-depth 8 */
    {
        static const KeelFnDesc fns[] = {
            { "deep", fn_deep_rec,  1, k_p1, 3, 0 },
            { "main", fn_deep_main, 0, NULL, 2, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 8, false);
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && fail && strcmp(fail->primary->data, "stack overflow") == 0, "stack overflow at depth 8");
        keel_rt_destroy(rt);

        /* Same program succeeds with max_call_depth = 64 */
        rt = keel_rt_create(&mod, 64, false);
        fail = NULL;
        ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(ok && v.tag == KEEL_VAL_INT && v.payload == 20, "depth 20 succeeds under limit 64");
        keel_rt_destroy(rt);
    }
}

/* ============================================================================
 * 5. Regression Tests for Stage 5 Audit Findings (P0-P2)
 * ============================================================================ */

/* --- 5.1. Wait-token teardown UAF (older channel / older task / newer channel) --- */

static int32_t fn_park_on_ch(KeelRt *rt, KeelFrame *f) {
    /* param 0: channel */
    int32_t rargs[1] = { 0 };
    int32_t st = keel_rt_channel_op(rt, f, 1, "recv", rargs, 1, 0, 1);
    if (st != KEEL_OK) return st;
    f->hdr.result = f->hdr.slots[1];
    return KEEL_STEP_DONE;
}

static int32_t fn_teardown_ch_older_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 1);
        int32_t caps[1] = { 0 };
        keel_rt_closure_make(rt, f, 1, 1, caps, 1);
        keel_rt_async_spawn(rt, f, 2, 1, 0);
        f->hdr.slots[3] = keel_val_unit();
        st = keel_rt_async_await(rt, f, 3, 3, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        return keel_raise_fatal(rt, "forced fatal teardown (ch older)", keel_no_span());
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_join_target_task(KeelRt *rt, KeelFrame *f) {
    /* param 0: target task */
    int32_t jargs[1] = { 0 };
    int32_t st = keel_rt_task_op(rt, f, 1, "join", jargs, 1, 0, 1);
    if (st != KEEL_OK) return st;
    f->hdr.result = f->hdr.slots[1];
    return KEEL_STEP_DONE;
}

static int32_t fn_teardown_task_older_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_channel_op(rt, f, 0, "new", NULL, 0, 0, 1);
        int32_t caps_a[1] = { 0 };
        keel_rt_closure_make(rt, f, 1, 1, caps_a, 1);
        keel_rt_async_spawn(rt, f, 2, 1, 0); /* task A (older), will park on ch */

        int32_t caps_b[1] = { 2 };
        keel_rt_closure_make(rt, f, 3, 2, caps_b, 1);
        keel_rt_async_spawn(rt, f, 4, 3, 0); /* task B (newer), will park on task A.join */

        f->hdr.slots[5] = keel_val_unit();
        st = keel_rt_async_await(rt, f, 5, 5, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        f->hdr.slots[5] = keel_val_unit();
        st = keel_rt_async_await(rt, f, 5, 5, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    case 2:
        return keel_raise_fatal(rt, "forced fatal teardown (task older)", keel_no_span());
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_park_on_cell_ch(KeelRt *rt, KeelFrame *f) {
    /* param 0: cell holding channel (populated by parent after spawn) */
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_cell_get(rt, f, 1, 0);
        int32_t rargs[1] = { 1 };
        st = keel_rt_channel_op(rt, f, 2, "recv", rargs, 1, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        f->hdr.result = f->hdr.slots[2];
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static int32_t fn_teardown_ch_newer_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[0] = keel_val_unit();
        keel_rt_cell_new(rt, f, 1, 0);
        int32_t caps[1] = { 1 };
        keel_rt_closure_make(rt, f, 2, 1, caps, 1);
        keel_rt_async_spawn(rt, f, 3, 2, 0); /* child task allocated BEFORE channel */
        keel_rt_channel_op(rt, f, 4, "new", NULL, 0, 0, 1); /* channel allocated AFTER task */
        keel_rt_cell_set(rt, f, 5, 1, 4);
        f->hdr.slots[5] = keel_val_unit();
        st = keel_rt_async_await(rt, f, 5, 5, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1:
        return keel_raise_fatal(rt, "forced fatal teardown (ch newer)", keel_no_span());
    }
    return KEEL_STEP_DONE;
}

static void test_wait_token_teardown(void) {
    /* 1a. Channel older, parked child task newer -> task freed BEFORE channel */
    for (int mode = 0; mode < 2; mode++) {
        static const KeelFnDesc fns[] = {
            { "main",       fn_teardown_ch_older_main, 0, NULL, 4, 0 },
            { "park_on_ch", fn_park_on_ch,             1, k_p1, 2, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 1u; /* single-shard old_head order test */
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && rt->has_fatal, "teardown 1a hit fatal");

        /* Find parked task & channel in old_head and confirm task precedes channel */
        KeelObjTask *parked_task = NULL;
        KeelObjChannel *ch = NULL;
        int task_pos = -1, ch_pos = -1, pos = 0;
        for (KeelObjHdr *h = rt->old_head; h != NULL; h = h->gc_next, pos++) {
            if (h->kind == KEEL_OBJ_TASK) {
                KeelObjTask *t = (KeelObjTask *)h;
                if (t->active_wait && t->active_wait->kind == KEEL_WAIT_CHANNEL) {
                    parked_task = t;
                    task_pos = pos;
                }
            } else if (h->kind == KEEL_OBJ_CHANNEL && !ch) {
                ch = (KeelObjChannel *)h;
                ch_pos = pos;
            }
        }
        CHECK(parked_task != NULL && ch != NULL, "found parked task and channel");
        CHECK(task_pos < ch_pos, "newer parked task precedes older channel in old_head");
        CHECK(ch->shared != NULL && ch->shared->readers_head != NULL, "channel has parked reader before teardown");

        if (mode == 0) {
            /* Deterministically prove freeing task first unlinks node from older channel */
            KeelSharedChannel *sc = ch->shared;
            keel_gc_free_task_aux(parked_task);
            CHECK(parked_task->active_wait == NULL, "task active_wait cleared");
            CHECK(sc->readers_head == NULL && sc->readers_tail == NULL,
                  "channel reader list unlinked before wait token release");
        }
        /* mode == 1 exercises direct keel_rt_destroy teardown without manual helper calls */
        keel_rt_destroy(rt);
    }

    /* 1b. Target task older, waiter task newer joining it -> waiter freed BEFORE target */
    for (int mode = 0; mode < 2; mode++) {
        static const KeelFnDesc fns[] = {
            { "main",        fn_teardown_task_older_main, 0, NULL, 6, 0 },
            { "park_on_ch",  fn_park_on_ch,               1, k_p1, 2, 0 },
            { "join_target", fn_join_target_task,         1, k_p1, 2, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 3, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 1u; /* single-shard old_head order test */
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && rt->has_fatal, "teardown 1b hit fatal");

        KeelObjTask *waiter_task = NULL;
        KeelObjTask *target_task = NULL;
        int waiter_pos = -1, target_pos = -1, pos = 0;
        for (KeelObjHdr *h = rt->old_head; h != NULL; h = h->gc_next, pos++) {
            if (h->kind == KEEL_OBJ_TASK) {
                KeelObjTask *t = (KeelObjTask *)h;
                if (t->active_wait && t->active_wait->kind == KEEL_WAIT_TASK) {
                    waiter_task = t;
                    waiter_pos = pos;
                    target_task = t->active_wait->shared_target_task
                        ? t->active_wait->shared_target_task->owner_local_task : NULL;
                }
            }
        }
        pos = 0;
        for (KeelObjHdr *h = rt->old_head; h != NULL; h = h->gc_next, pos++) {
            if ((KeelObjTask *)h == target_task) target_pos = pos;
        }
        CHECK(waiter_task != NULL && target_task != NULL, "found waiter and target tasks");
        CHECK(waiter_pos < target_pos, "newer waiter task precedes older target task in old_head");
        CHECK(target_task->shared != NULL && target_task->shared->waiters_head != NULL,
              "target task has waiter before teardown");

        if (mode == 0) {
            KeelSharedTask *tst = target_task->shared;
            keel_gc_free_task_aux(waiter_task);
            CHECK(tst->waiters_head == NULL && tst->waiters_tail == NULL,
                  "target task waiter list unlinked before wait token release");
        }
        keel_rt_destroy(rt);
    }

    /* 1c. Channel newer, parked task older -> channel wrapper freed BEFORE task */
    for (int mode = 0; mode < 2; mode++) {
        static const KeelFnDesc fns[] = {
            { "main",            fn_teardown_ch_newer_main, 0, NULL, 6, 0 },
            { "park_on_cell_ch", fn_park_on_cell_ch,        1, k_p1, 3, 0 }
        };
        static const KeelModule mod = { KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 0, NULL, 0, NULL, 2, fns };
        KeelRt *rt = keel_rt_create(&mod, 512, false);
        rt->exec->configured_threads = 1u; /* single-shard old_head order test (captures Cell) */
        KeelVal v; KeelObjFailure *fail = NULL;
        bool ok = keel_rt_run_entry(rt, "main", &v, &fail);
        CHECK(!ok && rt->has_fatal, "teardown 1c hit fatal");

        KeelObjTask *parked_task = NULL;
        KeelObjChannel *ch = NULL;
        int task_pos = -1, ch_pos = -1, pos = 0;
        for (KeelObjHdr *h = rt->old_head; h != NULL; h = h->gc_next, pos++) {
            if (h->kind == KEEL_OBJ_TASK) {
                KeelObjTask *t = (KeelObjTask *)h;
                if (t->active_wait && t->active_wait->kind == KEEL_WAIT_CHANNEL) {
                    parked_task = t;
                    task_pos = pos;
                }
            } else if (h->kind == KEEL_OBJ_CHANNEL && !ch) {
                ch = (KeelObjChannel *)h;
                ch_pos = pos;
            }
        }
        CHECK(parked_task != NULL && ch != NULL, "found older task and newer channel");
        CHECK(ch_pos < task_pos, "newer channel precedes older parked task in old_head");

        if (mode == 0) {
            KeelSharedChannel *sc = ch->shared;
            CHECK(keel_atomic_load_u32(&sc->hdr.refs) == 2u,
                  "shared channel retained by wrapper and parked wait token");
            keel_gc_free_channel_aux(ch);
            CHECK(parked_task->active_wait->shared_channel == sc &&
                  keel_atomic_load_u32(&sc->hdr.refs) == 1u,
                  "freeing channel wrapper keeps shared channel alive for parked token");
        }
        keel_rt_destroy(rt);
    }
}

/* --- 5.2. GC obj_size width & alignment/flex overflow checks --- */

static void test_gc_core(void) {
    size_t size;
    CHECK(!keel_gc_core_checked_align8(SIZE_MAX, &size), "core rejects alignment overflow");
    CHECK(keel_gc_core_checked_align8(sizeof(KeelGcCoreHdr) + 1, &size) &&
          size == sizeof(KeelGcCoreHdr) + 8, "core rounds up");
    KeelGcCoreArena arena = { malloc(size), size, 0 };
    CHECK(arena.base != NULL, "allocate test nursery");
    memset(arena.base, 0xff, size);
    KeelGcCoreHdr *src = keel_gc_core_nursery_alloc(&arena, KEEL_OBJ_BYTE_BUF, size);
    CHECK(src && src->kind == KEEL_OBJ_BYTE_BUF && src->flags == 0 &&
          src->obj_size == size && src->gc_next == NULL && arena.used == size &&
          arena.base[size - 1] == 0, "exact-fit zeroed bump allocation");
    CHECK(!keel_gc_core_nursery_alloc(&arena, 1, size) && arena.used == size, "no overrun");
    arena.base[size - 1] = 42;
    KeelGcCoreHdr owner = { .flags = KEEL_GC_CORE_OLD, .obj_size = sizeof(owner) };
    KeelGcCoreHdr *entries[1];
    KeelGcCoreRemset rem = { entries, 0, 0 };
    CHECK(keel_gc_core_write_barrier(&rem, &owner, src) == -1 &&
          owner.flags == KEEL_GC_CORE_OLD && !rem.count, "full remset leaves owner unchanged");
    rem.cap = 1;
    CHECK(keel_gc_core_write_barrier(&rem, &owner, src) == 1 &&
          rem.count == 1 && entries[0] == &owner &&
          (owner.flags & KEEL_GC_CORE_REMEMBERED), "remember old to young edge");
    CHECK(!keel_gc_core_write_barrier(&rem, &owner, src) &&
          !keel_gc_core_write_barrier(&rem, src, &owner), "barrier filters duplicates and young owners");

    KeelGcCoreOldList old = { &owner, 1, sizeof(owner) };
    KeelGcCoreHdr *items[1], *copy = malloc(size);
    KeelGcCoreWorklist wl = { items, 0, 0, 0 };
    KeelGcCoreFatHandle handle = { src, 3, 5 };
    CHECK(copy && keel_gc_core_rewrite_fat_handle(&handle, copy, &old, &wl) == -1 &&
          !src->flags && old.count == 1 && !wl.free_idx, "promotion can retry with a larger worklist");
    wl.cap = 1;
    CHECK(keel_gc_core_rewrite_fat_handle(&handle, NULL, &old, &wl) == -1 &&
          handle.base_obj == src && !src->flags, "promotion requests caller storage");
    CHECK(keel_gc_core_rewrite_fat_handle(&handle, copy, &old, &wl) == 1 &&
          handle.base_obj == copy && handle.offset == 3 && handle.len == 5 &&
          copy->flags == KEEL_GC_CORE_OLD && ((uint8_t *)copy)[size - 1] == 42 &&
          old.head == copy && copy->gc_next == &owner && old.count == 2 &&
          old.bytes == size + sizeof(owner), "promote fat handle and link copy");
    KeelGcCoreHdr *alias = src;
    CHECK(!keel_gc_core_forward_slot(&alias, NULL, &old, &wl) && alias == copy &&
          !keel_gc_core_forward_slot(&alias, NULL, &old, &wl), "forward once even when worklist full");
    CHECK(keel_gc_core_cheney_next(&wl) == copy && !keel_gc_core_cheney_next(&wl), "Cheney bounds");
    CHECK(keel_gc_core_mark_slot(copy, &wl) == -1 && copy->flags == KEEL_GC_CORE_OLD,
          "failed mark leaves flags unchanged");
    wl.scan = wl.free_idx = 0;
    CHECK(keel_gc_core_mark_slot(copy, &wl) == 1 && keel_gc_core_mark_slot(copy, &wl) == 0 &&
          keel_gc_core_cheney_next(&wl) == copy, "mark exactly once");
    int advance;
    CHECK(!keel_gc_core_sweep_step(&old.head, &old, &advance) && advance &&
          copy->flags == KEEL_GC_CORE_OLD, "retain live object and clear mark");
    CHECK(keel_gc_core_sweep_step(&copy->gc_next, &old, &advance) == &owner && !advance &&
          !copy->gc_next && !owner.gc_next && old.count == 1 && old.bytes == size, "unlink dead object");
    CHECK(!keel_gc_core_sweep_step(&copy->gc_next, &old, &advance) && !advance, "end of list");
    keel_gc_core_poison_nursery(&arena, 0xDEu);
    size_t i = 0;
    while (i < arena.cap && arena.base[i] == 0xDEu) i++;
    CHECK(i == arena.cap && !arena.used, "poison and reset arena");
    free(copy);
    free(arena.base);
}

static void test_gc_safepoints(void) {
    KeelRt *rt = keel_rt_create(NULL, 512, false);
    const char *stress = getenv("KEEL_GC_STRESS");
    CHECK(rt->gc_stress_enabled == (stress && strcmp(stress, "1") == 0), "stress env opt-in");
#ifdef KEEL_DEBUG_GC
    const char *shadow = getenv("KEEL_GC_SHADOW_CHECK");
    CHECK(rt->gc_shadow_check_enabled == (shadow && strcmp(shadow, "1") == 0), "shadow env opt-in");
    rt->gc_shadow_check_enabled = true;
#endif
    /* First evacuate a young slice and its young buffer in the same collection. */
    rt->gc_stress_enabled = false;
    keel_rt_sync_nursery_limit(rt);
    KeelObjByteBuf *buf = keel_alloc_byte_buf(rt, 5);
    memcpy(buf->data, "abcde", 5);
    size_t r = keel_gc_root_push(rt, keel_val_obj(&buf->hdr));
    KeelObjSlice *slice = keel_alloc_slice_view(rt, r, 1, 3);
    rt->temp_roots[r] = keel_val_obj(&slice->hdr);
    rt->gc_stress_enabled = true;
    keel_rt_sync_nursery_limit(rt);
    KeelFrame frame = {0};
    CHECK(keel_rt_tick(rt, &frame, -1) == KEEL_OK && rt->gc_stats.minor_gcs == 1,
          "tick collects a nonempty nursery");
    CHECK(keel_rt_tick(rt, &frame, -1) == KEEL_OK && rt->gc_stats.minor_gcs == 1,
          "tick skips an empty nursery");
    size_t i = 0;
    while (i < rt->nursery_cap && rt->nursery_base[i] == 0xDEu) i++;
    CHECK(i == rt->nursery_cap && !keel_rt_nursery_used(rt), "tick poisons the entire nursery");
    slice = (KeelObjSlice *)keel_val_as_obj(rt->temp_roots[r]);
    CHECK((slice->hdr.flags & KEEL_GC_OLD) && (slice->buf->hdr.flags & KEEL_GC_OLD) &&
          slice->start == 1 && slice->len == 3 &&
          memcmp(slice->buf->data + slice->start, "bcd", slice->len) == 0, "slice buffer rewritten");
    keel_alloc_string(rt, "one", 3);
    keel_alloc_string(rt, "two", 3);
    CHECK(rt->gc_stats.minor_gcs == 2, "allocation collects only a nonempty nursery");
    keel_gc_major(rt);
    CHECK(rt->old_count == 2 && rt->gc_stats.major_gcs == 1, "major retains slice and buffer");
#ifdef KEEL_DEBUG_GC
    CHECK(rt->gc_shadow_checks == 4 && rt->gc_stats.minor_gcs == 3,
          "shadow checked both safepoints, the nested minor and the major");
#endif
    keel_rt_destroy(rt);
}

static void test_gc_size_and_overflow(void) {
    CHECK(sizeof(((KeelObjHdr *)0)->obj_size) == sizeof(size_t), "KeelObjHdr.obj_size is size_t");
    CHECK(sizeof(KeelObjHdr) % 8 == 0, "KeelObjHdr is 8-byte aligned");

    size_t aligned = 0;
    CHECK(keel_gc_checked_align8(0, &aligned) && aligned == sizeof(KeelObjHdr), "align8(0) >= hdr");
    CHECK(keel_gc_checked_align8(1, &aligned) && aligned == sizeof(KeelObjHdr), "align8(1) >= hdr");
    CHECK(keel_gc_checked_align8(sizeof(KeelObjHdr) + 1, &aligned) && aligned == sizeof(KeelObjHdr) + 8,
          "align8 rounds up to multiple of 8");
    CHECK(!keel_gc_checked_align8(SIZE_MAX, &aligned), "align8 rejects SIZE_MAX overflow");
    CHECK(!keel_gc_checked_align8(SIZE_MAX - 1, &aligned), "align8 rejects SIZE_MAX-1 overflow");
    CHECK(!keel_gc_checked_align8(SIZE_MAX - 6, &aligned), "align8 rejects SIZE_MAX-6 overflow");
    CHECK(keel_gc_checked_align8(SIZE_MAX - 7, &aligned) && aligned == (SIZE_MAX - 7),
          "align8 accepts exact max aligned size");
    if (sizeof(size_t) > 4) {
        size_t big = ((size_t)1u << 33) + 5u;
        CHECK(keel_gc_checked_align8(big, &aligned) && aligned == (((size_t)1u << 33) + 8u),
              "align8 preserves >4GiB sizes without uint32_t truncation");
    }

    size_t fsz = 0;
    CHECK(!keel_flex_checked_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                  SIZE_MAX / sizeof(KeelVal) + 1, sizeof(KeelVal), 0, &fsz),
          "flex size rejects count * sizeof(KeelVal) overflow");
    CHECK(!keel_flex_checked_size(sizeof(KeelObjString), offsetof(KeelObjString, data),
                                  SIZE_MAX - offsetof(KeelObjString, data), 1, 1, &fsz),
          "flex size rejects string +1 NUL overflow");
    CHECK(keel_flex_checked_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                 0, sizeof(KeelVal), 0, &fsz) && fsz >= sizeof(KeelObjTuple),
          "flex size handles 0-element struct safely");
    CHECK(keel_flex_checked_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                 3, sizeof(KeelVal), 0, &fsz) &&
          fsz == offsetof(KeelObjTuple, items) + 3 * sizeof(KeelVal),
          "flex size computes exact 3-element tuple size");
}

/* --- 5.3. C11 flexible array members zero-UB multi-element stress --- */

static const char *const k_flex_fields3[] = { "a", "b", "c" };
static const KeelSchema k_flex_schemas[] = {
    { "Rec3", KEEL_SCHEMA_RECORD, 3, k_flex_fields3 },
    { "Cls3", KEEL_SCHEMA_CLASS,  3, k_flex_fields3 }
};
static const int32_t k_p4[] = { 0, 1, 2, 3 };

static int32_t fn_flex_closure(KeelRt *rt, KeelFrame *f) {
    /* captures: 0, 1, 2; arg: 3 -> return s0 + s1 + s2 + s3 */
    keel_rt_binary(rt, f, 4, "+", 0, 1, 0, 1);
    keel_rt_binary(rt, f, 4, "+", 4, 2, 0, 1);
    keel_rt_binary(rt, f, 4, "+", 4, 3, 0, 1);
    f->hdr.result = f->hdr.slots[4];
    return KEEL_STEP_DONE;
}

static int32_t fn_flex_witness_sum(KeelRt *rt, KeelFrame *f) {
    /* evidence deps: 0, 1; arg: 2 -> return s0 + s1 + s2 */
    keel_rt_binary(rt, f, 3, "+", 0, 1, 0, 1);
    keel_rt_binary(rt, f, 3, "+", 3, 2, 0, 1);
    f->hdr.result = f->hdr.slots[3];
    return KEEL_STEP_DONE;
}

static int32_t fn_flex_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        f->hdr.slots[0] = keel_val_int(10);
        f->hdr.slots[1] = keel_val_int(20);
        f->hdr.slots[2] = keel_val_int(30);
        f->hdr.slots[3] = keel_val_int(40);

        /* 4-element Tuple */
        int32_t targs[4] = { 0, 1, 2, 3 };
        CHECK(keel_rt_tuple_make(rt, f, 4, targs, 4) == KEEL_OK, "tuple4 make");

        /* 3-field Record + Copy + Builder Field_set */
        int32_t rargs[3] = { 0, 1, 2 };
        CHECK(keel_rt_construct(rt, f, 5, 0, rargs, 3) == KEEL_OK, "record3 make");
        const char *cp_names[1] = { "c" };
        int32_t cp_vals[1] = { 3 };
        CHECK(keel_rt_copy(rt, f, 5, 5, cp_names, cp_vals, 1) == KEEL_OK, "record3 copy");

        /* 3-field Class + Field_set on all 3 fields */
        CHECK(keel_rt_construct(rt, f, 6, 1, rargs, 3) == KEEL_OK, "class3 make");
        CHECK(keel_rt_field_set(rt, f, 12, 6, 3, "c", 0) == KEEL_OK, "class3 set c");

        /* 3-payload Variant */
        CHECK(keel_rt_variant(rt, f, 7, "Tri", "Mk", rargs, 3) == KEEL_OK, "variant3 make");

        /* 4-element ValArray via List + String concat + rune_spans (3-tuples) */
        CHECK(keel_rt_list_make(rt, f, 8, targs, 4) == KEEL_OK, "list4 make");
        CHECK(keel_rt_lit_str(rt, f, 9, "ab", 2) == KEEL_OK, "str1");
        CHECK(keel_rt_lit_str(rt, f, 10, "cd", 2) == KEEL_OK, "str2");
        int32_t cargs[2] = { 9, 10 };
        CHECK(keel_rt_str_op(rt, f, 9, "concat", cargs, 2, 0) == KEEL_OK, "str concat");
        int32_t rsargs[1] = { 9 };
        CHECK(keel_rt_str_op(rt, f, 10, "rune_spans", rsargs, 1, 0) == KEEL_OK, "rune_spans");

        /* 3-capture Closure + 2-dep Evidence */
        CHECK(keel_rt_closure_make(rt, f, 11, 1, rargs, 3) == KEEL_OK, "closure3 make");
        int32_t eargs[2] = { 0, 1 };
        CHECK(keel_rt_evidence_make(rt, f, 12, "FlexEv", eargs, 2) == KEEL_OK, "evidence2 make");

        /* Force minor + major GC to promote and scan every flexible-array struct */
        keel_gc_minor(rt);
        keel_gc_major(rt);

        /* Read back indices 0..3 from Tuple */
        for (int32_t i = 0; i < 4; i++) {
            CHECK(keel_rt_tuple_get(rt, f, 13, 4, i) == KEEL_OK, "tuple get");
            CHECK(f->hdr.slots[13].payload == (i + 1) * 10, "tuple elem intact");
        }
        /* Read back fields from Record and Class */
        CHECK(keel_rt_field_get(rt, f, 13, 5, "a", 0) == KEEL_OK && f->hdr.slots[13].payload == 10, "rec.a");
        CHECK(keel_rt_field_get(rt, f, 13, 5, "b", 0) == KEEL_OK && f->hdr.slots[13].payload == 20, "rec.b");
        CHECK(keel_rt_field_get(rt, f, 13, 5, "c", 0) == KEEL_OK && f->hdr.slots[13].payload == 40, "rec.c");
        CHECK(keel_rt_field_get(rt, f, 13, 6, "c", 0) == KEEL_OK && f->hdr.slots[13].payload == 40, "cls.c");
        /* Read back payloads from Variant */
        CHECK(keel_rt_payload(rt, f, 13, 7, 2) == KEEL_OK && f->hdr.slots[13].payload == 30, "var[2]");
        /* Read back ValArray item 3 */
        f->hdr.slots[14] = keel_val_int(3);
        CHECK(keel_rt_index(rt, f, 13, 8, 14, 0) == KEEL_OK && f->hdr.slots[13].payload == 40, "list[3]");
        /* Read back String */
        KeelObjString *cat = (KeelObjString *)keel_val_as_obj(f->hdr.slots[9]);
        CHECK(cat && cat->len == 4 && memcmp(cat->data, "abcd", 5) == 0, "concat string");

        /* Call 3-capture closure */
        int32_t call_cl[2] = { 11, 3 };
        st = keel_rt_call_indirect(rt, f, 13, call_cl, 2, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(f->hdr.slots[13].tag == KEEL_VAL_INT && f->hdr.slots[13].payload == 100, "closure3 sum == 100");
        /* Call 2-dep evidence witness */
        int32_t call_ev[2] = { 12, 2 };
        st = keel_rt_call_witness(rt, f, 14, "sum", call_ev, 2, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        CHECK(f->hdr.slots[14].tag == KEEL_VAL_INT && f->hdr.slots[14].payload == 60, "evidence2 sum == 60");
        f->hdr.result = keel_val_int(160);
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static void test_flex_arrays_ubsan(void) {
    static const KeelFnDesc fns[] = {
        { "main",       fn_flex_main,        0, NULL, 16, 0 },
        { "cl3",        fn_flex_closure,     4, k_p4,  5, 0 },
        { "FlexEv.sum", fn_flex_witness_sum, 3, k_p3,  4, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 2, k_flex_schemas, 0, NULL, 3, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    CHECK(ok && val.tag == KEEL_VAL_INT && val.payload == 160, "flex arrays UBSan stress passed");
    keel_rt_destroy(rt);
}

/* --- 5.4. Long (>260-char) nominal key names in Map/Set --- */

#define LONG_NOMINAL_KEY_NAME \
    "LongNominalKeyTypeName_" \
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef_" \
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef_" \
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef_" \
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

_Static_assert(sizeof(LONG_NOMINAL_KEY_NAME) - 1 > 260, "Long nominal key name must exceed 260 chars");

static const KeelSchema k_long_key_schemas[] = {
    { LONG_NOMINAL_KEY_NAME, KEEL_SCHEMA_RECORD, 2, k_key_fields }
};

static int32_t fn_long_key_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        keel_rt_collection_new(rt, f, 10, KEEL_LAYOUT_MUT_MAP);
        keel_rt_collection_new(rt, f, 11, KEEL_LAYOUT_MUT_SET);

        /* MutMap insert Key(1, "a") -> 100 */
        f->hdr.slots[0] = keel_val_int(1);
        keel_rt_lit_str(rt, f, 1, "a", 1);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        f->hdr.slots[3] = keel_val_int(100);
        int32_t iargs[3] = { 10, 2, 3 };
        st = keel_rt_collection_op(rt, f, 4, "insert", iargs, 3, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(keel_rt_tag_eq(f, 4, "None") == 1, "long key map first insert None");
        /* MutMap overwrite with equal parity Key(3, "b") -> 200 (triggers .hash and .eq!) */
        f->hdr.slots[0] = keel_val_int(3);
        keel_rt_lit_str(rt, f, 1, "b", 1);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        f->hdr.slots[3] = keel_val_int(200);
        int32_t iargs[3] = { 10, 2, 3 };
        st = keel_rt_collection_op(rt, f, 4, "insert", iargs, 3, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2: {
        CHECK(keel_rt_tag_eq(f, 4, "Some") == 1, "long key map overwrite returned Some");
        keel_rt_payload(rt, f, 5, 4, 0);
        CHECK(f->hdr.slots[5].payload == 100, "long key map previous value == 100");
        /* MutMap lookup with Key(5, "c") */
        f->hdr.slots[0] = keel_val_int(5);
        keel_rt_lit_str(rt, f, 1, "c", 1);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        int32_t gargs[2] = { 10, 2 };
        st = keel_rt_collection_op(rt, f, 4, "get", gargs, 2, 0, 3);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 3: {
        CHECK(keel_rt_tag_eq(f, 4, "Some") == 1, "long key map get Some");
        keel_rt_payload(rt, f, 5, 4, 0);
        CHECK(f->hdr.slots[5].payload == 200, "long key map get == 200");

        /* MutSet insert Key(1, "s1") -> true */
        f->hdr.slots[0] = keel_val_int(1);
        keel_rt_lit_str(rt, f, 1, "s1", 2);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        int32_t sargs[2] = { 11, 2 };
        st = keel_rt_collection_op(rt, f, 4, "insert", sargs, 2, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4: {
        CHECK(f->hdr.slots[4].tag == KEEL_VAL_BOOL && f->hdr.slots[4].payload == 1, "long key set insert true");
        /* MutSet insert Key(7, "s2") -> false (same parity -> equal!) */
        f->hdr.slots[0] = keel_val_int(7);
        keel_rt_lit_str(rt, f, 1, "s2", 2);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        int32_t sargs[2] = { 11, 2 };
        st = keel_rt_collection_op(rt, f, 4, "insert", sargs, 2, 0, 5);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 5: {
        CHECK(f->hdr.slots[4].tag == KEEL_VAL_BOOL && f->hdr.slots[4].payload == 0, "long key set duplicate false");
        /* MutSet contains Key(9, "s3") -> true */
        f->hdr.slots[0] = keel_val_int(9);
        keel_rt_lit_str(rt, f, 1, "s3", 2);
        int32_t kargs[2] = { 0, 1 };
        keel_rt_construct(rt, f, 2, 0, kargs, 2);
        int32_t sargs[2] = { 11, 2 };
        st = keel_rt_collection_op(rt, f, 4, "contains", sargs, 2, 0, 6);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 6:
        CHECK(f->hdr.slots[4].tag == KEEL_VAL_BOOL && f->hdr.slots[4].payload == 1, "long key set contains true");
        f->hdr.result = keel_val_bool(true);
        return KEEL_STEP_DONE;
    }
    return KEEL_STEP_DONE;
}

static void test_long_nominal_keys(void) {
    static const KeelFnDesc fns[] = {
        { "main",                          fn_long_key_main, 0, NULL, 12, 0 },
        { LONG_NOMINAL_KEY_NAME ".eq",     fn_key_eq,        2, k_p2,  6, 0 },
        { LONG_NOMINAL_KEY_NAME ".hash",   fn_key_hash,      2, k_p2,  5, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 1, k_long_key_schemas, 0, NULL, 3, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    if (!ok) {
        fprintf(stderr, "FAIL long nominal key test: %s\n",
                (fail && fail->primary) ? fail->primary->data : "unknown");
        exit(1);
    }
    CHECK(val.tag == KEEL_VAL_BOOL && val.payload == 1, "long nominal key Map/Set passed");
    keel_rt_destroy(rt);
}

/* --- 5.5. Embedded NUL preservation in text panic diagnostics --- */

static void test_embedded_nul_panic_text(void) {
    static const KeelFnDesc fns[] = {
        { "main", fn_noop_main, 0, NULL, 1, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, false);

    static const char prim_bytes[] = "head\0tail";
    static const char sup_bytes[] = "sup\0after";
    size_t mark = rt->temp_root_count;
    KeelObjFailure *f1 = keel_alloc_failure(rt, prim_bytes, sizeof(prim_bytes) - 1, keel_no_span());
    size_t r1 = keel_gc_root_push(rt, keel_val_obj(&f1->hdr));
    KeelObjFailure *f2 = keel_alloc_failure(rt, sup_bytes, sizeof(sup_bytes) - 1, keel_no_span());
    size_t r2 = keel_gc_root_push(rt, keel_val_obj(&f2->hdr));
    KeelObjFailure *merged = keel_failure_append(rt, r1, r2);
    size_t rm = keel_gc_root_push(rt, keel_val_obj(&merged->hdr));

    const char *tmp_dir = getenv("TEMP");
    if (!tmp_dir || !tmp_dir[0]) tmp_dir = getenv("TMP");
    if (!tmp_dir || !tmp_dir[0]) tmp_dir = ".";
    char tmp_path[512];
    snprintf(tmp_path, sizeof(tmp_path), "%s/keel_smoke_nul_diag.tmp", tmp_dir);
    FILE *fp = fopen(tmp_path, "wb+");
    CHECK(fp != NULL, "open binary temp file for NUL panic output test");

    merged = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[rm]);
    keel_emit_text_output(rt, false, keel_val_unit(), merged, fp, fp);

    CHECK(fseek(fp, 0, SEEK_END) == 0, "seek end");
    long nbytes = ftell(fp);
    CHECK(fseek(fp, 0, SEEK_SET) == 0, "seek start");

    static const char expected[] = "E_PANIC: head\0tail\nsuppressed: sup\0after\n";
    size_t expected_len = sizeof(expected) - 1;
    CHECK(nbytes == (long)expected_len, "embedded NUL panic output preserves exact byte length");

    char got[128];
    memset(got, 0x5A, sizeof(got));
    size_t nread = fread(got, 1, expected_len, fp);
    fclose(fp);
    remove(tmp_path);

    CHECK(nread == expected_len && memcmp(got, expected, expected_len) == 0,
          "embedded NUL panic output preserves bytes after NUL in primary and suppressed");

    keel_gc_root_pop(rt, mark);
    keel_rt_destroy(rt);
}

/* --- 5.6. Native CLI KEEL_RT_* env isolation, UTF-8 argv, and CLI exit codes --- */

#ifdef _WIN32
static void smoke_setenv(const char *k, const char *v) { _putenv_s(k, v ? v : ""); }
#else
static void smoke_setenv(const char *k, const char *v) {
    if (v) setenv(k, v, 1); else unsetenv(k);
}
#endif

static int32_t fn_ret_256(KeelRt *rt, KeelFrame *frame) {
    (void)rt;
    frame->hdr.result = keel_val_int(256);
    return KEEL_STEP_DONE;
}

static int32_t fn_ret_neg256(KeelRt *rt, KeelFrame *frame) {
    (void)rt;
    frame->hdr.result = keel_val_int(-256);
    return KEEL_STEP_DONE;
}

static int32_t fn_ret_err_boom(KeelRt *rt, KeelFrame *frame) {
    size_t mark = rt->temp_root_count;
    KeelObjString *s = keel_alloc_string(rt, "boom", 4);
    size_t r_s = keel_gc_root_push(rt, keel_val_obj(&s->hdr));
    KeelObjVariant *v = keel_alloc_variant1(rt, "Result", "Err", r_s);
    keel_gc_root_pop(rt, mark);
    frame->hdr.result = keel_val_obj(&v->hdr);
    return KEEL_STEP_DONE;
}

static int32_t fn_ret_ok_unit(KeelRt *rt, KeelFrame *frame) {
    size_t mark = rt->temp_root_count;
    size_t r_u = keel_gc_root_push(rt, keel_val_unit());
    KeelObjVariant *v = keel_alloc_variant1(rt, "Result", "Ok", r_u);
    keel_gc_root_pop(rt, mark);
    frame->hdr.result = keel_val_obj(&v->hdr);
    return KEEL_STEP_DONE;
}

static int32_t fn_check_user_args(KeelRt *rt, KeelFrame *frame) {
    (void)rt;
    KeelVal lv = frame->hdr.slots[0];
    if (lv.tag != KEEL_VAL_OBJ || lv.payload == 0) {
        frame->hdr.result = keel_val_int(99);
        return KEEL_STEP_DONE;
    }
    KeelObjList *lst = (KeelObjList *)keel_val_as_obj(lv);
    int64_t ok = (lst->len == 3) ? 1 : 0;
    if (ok) {
        KeelObjString *s0 = (KeelObjString *)keel_val_as_obj(keel_list_get(lst, 0));
        KeelObjString *s1 = (KeelObjString *)keel_val_as_obj(keel_list_get(lst, 1));
        KeelObjString *s2 = (KeelObjString *)keel_val_as_obj(keel_list_get(lst, 2));
        ok = (s0->len == 6 && memcmp(s0->data, "--json", 6) == 0 &&
              s1->len == 7 && memcmp(s1->data, "--entry", 7) == 0 &&
              s2->len == 3 && memcmp(s2->data, "foo", 3) == 0) ? 1 : 0;
    }
    frame->hdr.result = keel_val_int(ok ? 0 : 77);
    return KEEL_STEP_DONE;
}

static void test_cli_max_call_depth_validation(void) {
    static const int32_t p0[1] = { 0 };
    static const KeelFnDesc fns[] = {
        { "main", fn_noop_main, 0, NULL, 1, 0 },
        { "ret256", fn_ret_256, 0, NULL, 1, 0 },
        { "retneg256", fn_ret_neg256, 0, NULL, 1, 0 },
        { "reterr", fn_ret_err_boom, 0, NULL, 1, 0 },
        { "retok", fn_ret_ok_unit, 0, NULL, 1, 0 },
        { "with_args", fn_check_user_args, 1, p0, 1, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 6, fns
    };

    const char *bad_vals[] = {
        "2junk",
        "99999999999999999999",
        "2147483648",
        " 10",
        "0",
        "-5",
        "+8"
    };
    char prog[] = "keel_test";
    char *argv0[1] = { prog };
    for (size_t i = 0; i < sizeof(bad_vals) / sizeof(bad_vals[0]); i++) {
        smoke_setenv("KEEL_RT_MAX_CALL_DEPTH", bad_vals[i]);
        int rc = keel_rt_main(&mod, 1, argv0);
        CHECK(rc == 2, "invalid KEEL_RT_MAX_CALL_DEPTH must exit with code 2");
    }
    smoke_setenv("KEEL_RT_MAX_CALL_DEPTH", "");

    /* Invalid UTF-8 in argv[1] for main(args) exits 2 */
    {
        char bad_utf8[3] = { (char)0xFF, (char)0xFE, '\0' };
        char *argv_bad[2] = { prog, bad_utf8 };
        int rc = keel_rt_main_cli(&mod, "with_args", KEEL_CLI_RET_INT | KEEL_CLI_FLAG_ACCEPTS_ARGS, 2, argv_bad);
        CHECK(rc == 2, "invalid UTF-8 argv[1] must exit with code 2");
    }

    /* Flag-like user args (--json, --entry, foo) pass through untouched to main(args) */
    {
        char a1[] = "--json";
        char a2[] = "--entry";
        char a3[] = "foo";
        char *argv_flags[4] = { prog, a1, a2, a3 };
        int rc = keel_rt_main_cli(&mod, "with_args", KEEL_CLI_RET_INT | KEEL_CLI_FLAG_ACCEPTS_ARGS, 4, argv_flags);
        CHECK(rc == 0, "flag-like user args reach main(args) verbatim");
    }

    /* CLI entry override without JSON mode is rejected with exit 2 */
    {
        smoke_setenv("KEEL_RT_ENTRY", "ret256");
        int rc = keel_rt_main_cli(&mod, "retok", KEEL_CLI_RET_RESULT, 1, argv0);
        smoke_setenv("KEEL_RT_ENTRY", "");
        CHECK(rc == 2, "overriding CLI entry function in CLI mode must exit 2");
    }

    /* CLI Int exit mapping: 256 and -256 must map to 1 (never 0) */
    CHECK(keel_rt_main_cli(&mod, "ret256", KEEL_CLI_RET_INT, 1, argv0) == 1,
          "CLI Int 256 maps to exit 1");
    CHECK(keel_rt_main_cli(&mod, "retneg256", KEEL_CLI_RET_INT, 1, argv0) == 1,
          "CLI Int -256 maps to exit 1");

    /* CLI Result[Unit, String] exit mapping: Ok -> 0, Err("boom") -> 1 */
    CHECK(keel_rt_main_cli(&mod, "retok", KEEL_CLI_RET_RESULT, 1, argv0) == 0,
          "CLI Result Ok(()) maps to exit 0");
    CHECK(keel_rt_main_cli(&mod, "reterr", KEEL_CLI_RET_RESULT, 1, argv0) == 1,
          "CLI Result Err(\"boom\") maps to exit 1");
}

/* Compile-and-link check ensuring ALL 52 symbols in keel_rt.h are defined */
static void test_abi_symbol_completeness(void) {
    CHECK((uintptr_t)(void (*)(void))keel_rt_main != 0, "keel_rt_main");
    CHECK((uintptr_t)(void (*)(void))keel_rt_main_cli != 0, "keel_rt_main_cli");
    CHECK((uintptr_t)(void (*)(void))keel_rt_tick != 0, "keel_rt_tick");
    CHECK((uintptr_t)(void (*)(void))keel_rt_edge != 0, "keel_rt_edge");
    CHECK((uintptr_t)(void (*)(void))keel_rt_tag_eq != 0, "keel_rt_tag_eq");
    CHECK((uintptr_t)(void (*)(void))keel_rt_lit_str != 0, "keel_rt_lit_str");
    CHECK((uintptr_t)(void (*)(void))keel_rt_lit_bytes != 0, "keel_rt_lit_bytes");
    CHECK((uintptr_t)(void (*)(void))keel_rt_const_get != 0, "keel_rt_const_get");
    CHECK((uintptr_t)(void (*)(void))keel_rt_unary != 0, "keel_rt_unary");
    CHECK((uintptr_t)(void (*)(void))keel_rt_binary != 0, "keel_rt_binary");
    CHECK((uintptr_t)(void (*)(void))keel_rt_int_op != 0, "keel_rt_int_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_str_op != 0, "keel_rt_str_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_tuple_make != 0, "keel_rt_tuple_make");
    CHECK((uintptr_t)(void (*)(void))keel_rt_tuple_get != 0, "keel_rt_tuple_get");
    CHECK((uintptr_t)(void (*)(void))keel_rt_construct != 0, "keel_rt_construct");
    CHECK((uintptr_t)(void (*)(void))keel_rt_field_get != 0, "keel_rt_field_get");
    CHECK((uintptr_t)(void (*)(void))keel_rt_field_set != 0, "keel_rt_field_set");
    CHECK((uintptr_t)(void (*)(void))keel_rt_copy != 0, "keel_rt_copy");
    CHECK((uintptr_t)(void (*)(void))keel_rt_variant != 0, "keel_rt_variant");
    CHECK((uintptr_t)(void (*)(void))keel_rt_tag_is != 0, "keel_rt_tag_is");
    CHECK((uintptr_t)(void (*)(void))keel_rt_payload != 0, "keel_rt_payload");
    CHECK((uintptr_t)(void (*)(void))keel_rt_list_make != 0, "keel_rt_list_make");
    CHECK((uintptr_t)(void (*)(void))keel_rt_index != 0, "keel_rt_index");
    CHECK((uintptr_t)(void (*)(void))keel_rt_collection_new != 0, "keel_rt_collection_new");
    CHECK((uintptr_t)(void (*)(void))keel_rt_collection_op != 0, "keel_rt_collection_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_builder_new != 0, "keel_rt_builder_new");
    CHECK((uintptr_t)(void (*)(void))keel_rt_builder_freeze != 0, "keel_rt_builder_freeze");
    CHECK((uintptr_t)(void (*)(void))keel_rt_slice_borrow != 0, "keel_rt_slice_borrow");
    CHECK((uintptr_t)(void (*)(void))keel_rt_slice_op != 0, "keel_rt_slice_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_cell_new != 0, "keel_rt_cell_new");
    CHECK((uintptr_t)(void (*)(void))keel_rt_cell_get != 0, "keel_rt_cell_get");
    CHECK((uintptr_t)(void (*)(void))keel_rt_cell_set != 0, "keel_rt_cell_set");
    CHECK((uintptr_t)(void (*)(void))keel_rt_closure_make != 0, "keel_rt_closure_make");
    CHECK((uintptr_t)(void (*)(void))keel_rt_call_direct != 0, "keel_rt_call_direct");
    CHECK((uintptr_t)(void (*)(void))keel_rt_call_indirect != 0, "keel_rt_call_indirect");
    CHECK((uintptr_t)(void (*)(void))keel_rt_evidence_make != 0, "keel_rt_evidence_make");
    CHECK((uintptr_t)(void (*)(void))keel_rt_call_witness != 0, "keel_rt_call_witness");
    CHECK((uintptr_t)(void (*)(void))keel_rt_defer_push != 0, "keel_rt_defer_push");
    CHECK((uintptr_t)(void (*)(void))keel_rt_defer_run != 0, "keel_rt_defer_run");
    CHECK((uintptr_t)(void (*)(void))keel_rt_recover_enter != 0, "keel_rt_recover_enter");
    CHECK((uintptr_t)(void (*)(void))keel_rt_recover_exit != 0, "keel_rt_recover_exit");
    CHECK((uintptr_t)(void (*)(void))keel_rt_panic != 0, "keel_rt_panic");
    CHECK((uintptr_t)(void (*)(void))keel_rt_trace != 0, "keel_rt_trace");
    CHECK((uintptr_t)(void (*)(void))keel_rt_ref_eq != 0, "keel_rt_ref_eq");
    CHECK((uintptr_t)(void (*)(void))keel_rt_io_op != 0, "keel_rt_io_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_atomic_op != 0, "keel_rt_atomic_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_mutex_op != 0, "keel_rt_mutex_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_channel_op != 0, "keel_rt_channel_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_task_op != 0, "keel_rt_task_op");
    CHECK((uintptr_t)(void (*)(void))keel_rt_async_spawn != 0, "keel_rt_async_spawn");
    CHECK((uintptr_t)(void (*)(void))keel_rt_async_await != 0, "keel_rt_async_await");
    CHECK((uintptr_t)(void (*)(void))keel_rt_async_scope != 0, "keel_rt_async_scope");
    CHECK((uintptr_t)(void (*)(void))keel_rt_par_map != 0, "keel_rt_par_map");
    CHECK((uintptr_t)(void (*)(void))keel_rt_par_reduce != 0, "keel_rt_par_reduce");
}

static void test_cabi_module_validation(void) {
    static const int32_t p0[1] = { 0 };
    static const int32_t p_bad[1] = { 5 };
    static const KeelFnDesc good_fns[] = {
        { "main", fn_noop_main, 0, NULL, 1, 0 }
    };
    static const KeelFnDesc bad_step_fns[] = {
        { "main", NULL, 0, NULL, 1, 0 }
    };
    static const KeelFnDesc bad_param_slot_fns[] = {
        { "f", fn_noop_main, 1, p_bad, 2, 0 }
    };
    static const KeelFnDesc one_param_fns[] = {
        { "f", fn_noop_main, 1, p0, 2, 0 }
    };
    static const KeelSchema bad_schema_kind[] = {
        { "S", 99, 0, NULL }
    };
    static const KeelConstInit bad_const_fn[] = {
        { "C", 5 }
    };
    static const KeelConstInit bad_const_params[] = {
        { "C", 0 }
    };
    KeelInstance *inst = NULL;
    KeelCabiBytes err = { NULL, 0 };

    /* 1. NULL module */
    CHECK(keel_cabi_instance_create(NULL, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
          "cabi rejects NULL module");
    keel_cabi_bytes_free(&err);

    /* 2. Negative span_count / NULL spans with positive count */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 2, NULL, 0, NULL, 0, NULL, 1, good_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects NULL spans with span_count > 0");
        keel_cabi_bytes_free(&err);
    }

    /* 3. Invalid schema kind */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 1, bad_schema_kind, 0, NULL, 1, good_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects invalid schema kind");
        keel_cabi_bytes_free(&err);
    }

    /* 4. NULL fn step */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, bad_step_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects NULL fn step");
        keel_cabi_bytes_free(&err);
    }

    /* 5. Out-of-bounds param slot */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, bad_param_slot_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects out-of-range param_slots");
        keel_cabi_bytes_free(&err);
    }

    /* 6. Const fn_id out of range */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 1, bad_const_fn, 1, good_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects const fn_id out of range");
        keel_cabi_bytes_free(&err);
    }

    /* 7. Const pointing to non-zero-param function */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 1, bad_const_params, 1, one_param_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_ERR_INVALID_ARG && inst == NULL,
              "cabi rejects const initializer with params");
        keel_cabi_bytes_free(&err);
    }

    /* 8. Valid minimal module succeeds and destroys cleanly */
    {
        KeelModule m = { KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, good_fns };
        CHECK(keel_cabi_instance_create(&m, &inst, &err) == KEEL_CABI_OK && inst != NULL,
              "cabi accepts valid minimal module");
        keel_cabi_instance_destroy(&m, inst);
        keel_cabi_bytes_free(&err);
    }
}

static int32_t fn_fip_reuse_torture(KeelRt *rt, KeelFrame *f) {
    /* Compile-time layout locks matching llvm_abi.keel %KeelObjRecord / %KeelObjVariant */
#if UINTPTR_MAX == UINT64_MAX
    _Static_assert(offsetof(KeelObjRecord, schema_id) == 24, "KeelObjRecord.schema_id @ 24 on 64-bit");
    _Static_assert(offsetof(KeelObjRecord, len) == 32, "KeelObjRecord.len @ 32 on 64-bit");
    _Static_assert(offsetof(KeelObjRecord, fields) == 40, "KeelObjRecord.fields @ 40 on 64-bit");
    _Static_assert(offsetof(KeelObjVariant, owner) == 24, "KeelObjVariant.owner @ 24 on 64-bit");
    _Static_assert(offsetof(KeelObjVariant, tag) == 32, "KeelObjVariant.tag @ 32 on 64-bit");
    _Static_assert(offsetof(KeelObjVariant, len) == 40, "KeelObjVariant.len @ 40 on 64-bit");
    _Static_assert(offsetof(KeelObjVariant, items) == 48, "KeelObjVariant.items @ 48 on 64-bit");
#elif UINTPTR_MAX == UINT32_MAX
    _Static_assert(offsetof(KeelObjRecord, schema_id) == 16, "KeelObjRecord.schema_id @ 16 on 32-bit");
    _Static_assert(offsetof(KeelObjRecord, len) == 20, "KeelObjRecord.len @ 20 on 32-bit");
    _Static_assert(offsetof(KeelObjRecord, fields) == 24, "KeelObjRecord.fields @ 24 on 32-bit");
    _Static_assert(offsetof(KeelObjVariant, owner) == 16, "KeelObjVariant.owner @ 16 on 32-bit");
    _Static_assert(offsetof(KeelObjVariant, tag) == 20, "KeelObjVariant.tag @ 20 on 32-bit");
    _Static_assert(offsetof(KeelObjVariant, len) == 24, "KeelObjVariant.len @ 24 on 32-bit");
    _Static_assert(offsetof(KeelObjVariant, items) == 32, "KeelObjVariant.items @ 32 on 32-bit");
#endif

    /* Slots:
     * 0: src Record (promoted to OLD, then reused in-place into slot 2)
     * 1: src Variant arity 4 (promoted to OLD, then shrunk 4 -> 2 -> 0 into slot 3)
     * 2: dst Record
     * 3: dst Variant
     * 4..7: temporaries (cleared before GC!)
     */
    CHECK(keel_rt_lit_str(rt, f, 4, "init-rec-a", 10) == KEEL_OK, "init rec a");
    CHECK(keel_rt_lit_str(rt, f, 5, "init-rec-b", 10) == KEEL_OK, "init rec b");
    f->hdr.slots[6] = keel_val_int(100);
    int32_t rec_args[3] = { 4, 5, 6 };
    CHECK(keel_rt_construct(rt, f, 0, 0, rec_args, 3) == KEEL_OK, "construct PairRec");

    CHECK(keel_rt_lit_str(rt, f, 4, "v0", 2) == KEEL_OK, "v0");
    CHECK(keel_rt_lit_str(rt, f, 5, "v1", 2) == KEEL_OK, "v1");
    CHECK(keel_rt_lit_str(rt, f, 6, "v2", 2) == KEEL_OK, "v2");
    CHECK(keel_rt_lit_str(rt, f, 7, "v3", 2) == KEEL_OK, "v3");
    int32_t var_args[4] = { 4, 5, 6, 7 };
    CHECK(keel_rt_variant(rt, f, 1, "Packet", "Quad", var_args, 4) == KEEL_OK, "construct Quad");
    f->hdr.slots[4] = keel_val_unit();
    f->hdr.slots[5] = keel_val_unit();
    f->hdr.slots[6] = keel_val_unit();
    f->hdr.slots[7] = keel_val_unit();

    /* Force minor GC so both Record (slot 0) and Variant (slot 1) promote to OLD-gen */
    keel_gc_minor(rt);
    KeelObjRecord *old_rec = (KeelObjRecord *)keel_val_as_obj(f->hdr.slots[0]);
    KeelObjVariant *old_va = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[1]);
    CHECK(old_rec && (old_rec->hdr.flags & KEEL_GC_OLD) != 0, "src Record promoted to OLD");
    CHECK(old_va && (old_va->hdr.flags & KEEL_GC_OLD) != 0, "src Variant promoted to OLD");
    size_t orig_va_obj_size = old_va->hdr.obj_size;
    CHECK(old_va->len == 4, "initial Variant len == 4");

    /* Allocate fresh YOUNG nursery string & inner record for in-place FIP reuse */
    CHECK(keel_rt_lit_str(rt, f, 4, "fresh-young-rec-field", 21) == KEEL_OK, "alloc young str 1");
    CHECK(keel_rt_lit_str(rt, f, 5, "fresh-young-var-item0", 21) == KEEL_OK, "alloc young str 2");
    CHECK(keel_rt_lit_str(rt, f, 6, "inner-x", 7) == KEEL_OK, "inner x");
    CHECK(keel_rt_lit_str(rt, f, 7, "inner-y", 7) == KEEL_OK, "inner y");
    f->hdr.slots[2] = keel_val_int(777);
    int32_t inner_args[3] = { 6, 7, 2 };
    CHECK(keel_rt_construct(rt, f, 7, 0, inner_args, 3) == KEEL_OK, "alloc young inner record");
    f->hdr.slots[2] = keel_val_unit();
    f->hdr.slots[6] = keel_val_unit();

    /* Re-fetch promoted pointers in case KEEL_GC_STRESS=1 ran minor GC during allocations above;
     * ensure at least one fresh young object stays in nursery right before in-place overwrite! */
    old_rec = (KeelObjRecord *)keel_val_as_obj(f->hdr.slots[0]);
    old_va = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[1]);
    CHECK((old_rec->hdr.flags & KEEL_GC_OLD) != 0 && (old_va->hdr.flags & KEEL_GC_OLD) != 0,
          "reused owners remain OLD");
    CHECK((keel_val_as_obj(f->hdr.slots[7])->flags & KEEL_GC_OLD) == 0,
          "last allocated inner record is in young nursery");

    uint64_t wb_before = rt->gc_stats.write_barriers;

    /* 1. Simulate exact inline LLVM FIP ReuseCopy: slot 0 -> slot 2 */
    {
        KeelVal new_f0 = f->hdr.slots[4];
        KeelVal new_f1 = f->hdr.slots[7];
        old_rec->fields[0] = new_f0;
        if (new_f0.tag == KEEL_VAL_OBJ && new_f0.payload != 0) {
            keel_gc_write_barrier_obj(rt, &old_rec->hdr, (KeelObjHdr *)(uintptr_t)new_f0.payload);
        }
        old_rec->fields[1] = new_f1;
        if (new_f1.tag == KEEL_VAL_OBJ && new_f1.payload != 0) {
            keel_gc_write_barrier_obj(rt, &old_rec->hdr, (KeelObjHdr *)(uintptr_t)new_f1.payload);
        }
        f->hdr.slots[2] = f->hdr.slots[0];
        f->hdr.slots[0] = keel_val_unit();
    }

    /* 2. Simulate exact inline LLVM FIP shrinking ReuseVariant (4 -> 2): slot 1 -> slot 3 */
    {
        KeelVal new_i0 = f->hdr.slots[5];
        KeelVal new_i1 = f->hdr.slots[7];
        size_t old_len = old_va->len;
        old_va->owner = "Packet";
        old_va->tag = "Pair";
        old_va->items[0] = new_i0;
        if (new_i0.tag == KEEL_VAL_OBJ && new_i0.payload != 0) {
            keel_gc_write_barrier_obj(rt, &old_va->hdr, (KeelObjHdr *)(uintptr_t)new_i0.payload);
        }
        old_va->items[1] = new_i1;
        if (new_i1.tag == KEEL_VAL_OBJ && new_i1.payload != 0) {
            keel_gc_write_barrier_obj(rt, &old_va->hdr, (KeelObjHdr *)(uintptr_t)new_i1.payload);
        }
        for (size_t c = 2; c < old_len; c++) {
            old_va->items[c] = keel_val_unit();
        }
        old_va->len = 2;
        CHECK(old_va->hdr.obj_size == orig_va_obj_size, "shrinking Variant preserves hdr.obj_size");
        f->hdr.slots[3] = f->hdr.slots[1];
        f->hdr.slots[1] = keel_val_unit();
    }

    /* Clear ALL temporary roots so ONLY old_rec and old_va reference the young objects! */
    f->hdr.slots[4] = keel_val_unit();
    f->hdr.slots[5] = keel_val_unit();
    f->hdr.slots[7] = keel_val_unit();
    CHECK(rt->gc_stats.write_barriers > wb_before, "FIP reuse write barriers recorded old->young edges");

    /* Trigger minor GC (0xDE nursery poison) + nursery overwrite + major GC (+ shadow check) */
    keel_gc_minor(rt);
    for (int i = 0; i < 64; i++) {
        CHECK(keel_rt_lit_str(rt, f, 4, "poison-overwrite-nursery-slots!", 31) == KEEL_OK, "churn");
    }
    f->hdr.slots[4] = keel_val_unit();
    keel_gc_major(rt);

    /* Assert exact survival of every field and payload! */
    KeelObjRecord *r_after = (KeelObjRecord *)keel_val_as_obj(f->hdr.slots[2]);
    CHECK(r_after == old_rec, "Record reused in-place identity preserved");
    KeelObjString *rf0 = (KeelObjString *)keel_val_as_obj(r_after->fields[0]);
    KeelObjRecord *rf1 = (KeelObjRecord *)keel_val_as_obj(r_after->fields[1]);
    CHECK(rf0 && rf0->hdr.kind == KEEL_OBJ_STRING && strcmp(rf0->data, "fresh-young-rec-field") == 0,
          "reused Record field 0 survived minor+major GC");
    CHECK(rf1 && rf1->hdr.kind == KEEL_OBJ_RECORD && rf1->fields[2].payload == 777,
          "reused Record field 1 nested young Record survived minor+major GC");
    CHECK(r_after->fields[2].tag == KEEL_VAL_INT && r_after->fields[2].payload == 100,
          "unmodified Record field 2 preserved");

    KeelObjVariant *v_after = (KeelObjVariant *)keel_val_as_obj(f->hdr.slots[3]);
    CHECK(v_after == old_va && v_after->len == 2 && strcmp(v_after->tag, "Pair") == 0,
          "shrunk Variant metadata intact");
    CHECK(v_after->hdr.obj_size == orig_va_obj_size, "Variant hdr.obj_size preserved across minor+major GC");
    KeelObjString *vi0 = (KeelObjString *)keel_val_as_obj(v_after->items[0]);
    KeelObjRecord *vi1 = (KeelObjRecord *)keel_val_as_obj(v_after->items[1]);
    CHECK(vi0 && vi0->hdr.kind == KEEL_OBJ_STRING && strcmp(vi0->data, "fresh-young-var-item0") == 0,
          "reused Variant item 0 survived minor+major GC");
    CHECK(vi1 && vi1->hdr.kind == KEEL_OBJ_RECORD && vi1->fields[2].payload == 777,
          "reused Variant item 1 survived minor+major GC");

    /* Shrink 2 -> 0 (Empty) on the same OLD Variant and run major GC sweep */
    for (size_t c = 0; c < v_after->len; c++) {
        v_after->items[c] = keel_val_unit();
    }
    v_after->tag = "Empty";
    v_after->len = 0;
    keel_gc_minor(rt);
    keel_gc_major(rt);
    CHECK(v_after->hdr.obj_size == orig_va_obj_size && v_after->len == 0, "0-arity shrunk Variant survived");

    /* Drop references and verify major GC sweeps both reused objects cleanly without byte mismatch */
    f->hdr.slots[2] = keel_val_unit();
    f->hdr.slots[3] = keel_val_unit();
    keel_gc_major(rt);

    f->hdr.result = keel_val_int(42);
    return KEEL_STEP_DONE;
}

static void test_fip_reuse_gc_torture(void) {
    static const char *const k_pair_rec_fields[] = { "a", "b", "seq" };
    static const KeelSchema schemas[] = {
        { "PairRec", KEEL_SCHEMA_RECORD, 3, k_pair_rec_fields }
    };
    static const KeelFnDesc fns[] = {
        { "main", fn_fip_reuse_torture, 0, NULL, 8, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 1, schemas, 0, NULL, 1, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 64, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    CHECK(keel_rt_run_entry(rt, "main", &val, &fail), "fip_reuse_torture succeeded");
    CHECK(fail == NULL && val.tag == KEEL_VAL_INT && val.payload == 42, "fip_reuse_torture returned 42");
    keel_rt_destroy(rt);
}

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

static void test_disentangled_par_multicore(void) {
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

static int32_t fn_cli_panic(KeelRt *rt, KeelFrame *f) {
    keel_rt_closure_make(rt, f, 0, 2, NULL, 0);
    keel_rt_defer_push(rt, f, 1, 0);
    keel_rt_lit_str(rt, f, 0, "root boom", 9);
    return keel_rt_panic(rt, f, 0, 0);
}

/* ============================================================================
 * INV-062: Stack-disciplined arena for non-escaping scoped wrappers
 *   fn 0: main                (state machine, 24 slots)
 *   fn 1: leak_scoped()       [unfrozen List builder + live slice, then return]
 *   fn 2: explode_in(b)       [push into parent builder, open child builder, panic]
 *   fn 3: guard_cb(g)         [guard is arena-resident across a minor GC]
 *   fn 4: AKey.eq(a, b)
 *   fn 5: AKey.hash(self, h)  [HashState is arena-resident]
 * ============================================================================ */

static const char *const k_ar_rec_fields[] = { "a", "b", "c" };
static const char *const k_ar_key_fields[] = { "n" };
static const KeelSchema k_ar_schemas[] = {
    { "ARec", KEEL_SCHEMA_RECORD, 3, k_ar_rec_fields },
    { "AKey", KEEL_SCHEMA_RECORD, 1, k_ar_key_fields }
};
static size_t g_ar_slice_mark = 0;
static size_t g_ar_guard_mark = 0;
static size_t g_ar_before_call = 0;
static bool g_ar_hash_in_arena = false;

static bool ar_is_stack_obj(const KeelRt *rt, KeelVal v) {
    KeelObjHdr *o = keel_val_as_obj(v);
    return o && keel_stack_arena_contains(rt, o) &&
           o->flags == (KEEL_GC_OLD | KEEL_GC_REMEMBERED) && o->gc_next == NULL;
}

static void ar_churn_nursery(KeelRt *rt, KeelFrame *f, int32_t slot) {
    for (int i = 0; i < 64; i++) {
        CHECK(keel_rt_lit_str(rt, f, slot, "arena-churn-garbage-0123456789", 30) == KEEL_OK, "churn");
    }
    f->hdr.slots[slot] = keel_val_unit();
}

static bool ar_str_eq(KeelVal v, const char *want) {
    KeelObjString *s = (KeelObjString *)keel_val_as_obj(v);
    return s && s->hdr.kind == KEEL_OBJ_STRING && strcmp(s->data, want) == 0;
}

static void ar_push_str(KeelRt *rt, KeelFrame *f, int32_t b_slot, int32_t tmp_slot, const char *s) {
    CHECK(keel_rt_lit_str(rt, f, tmp_slot, s, (int32_t)strlen(s)) == KEEL_OK, "push lit");
    int32_t pargs[2] = { b_slot, tmp_slot };
    CHECK(keel_rt_collection_op(rt, f, tmp_slot, "push", pargs, 2, 0, -1) == KEEL_OK, "builder push");
    f->hdr.slots[tmp_slot] = keel_val_unit();
}

static void ar_make_slice(KeelRt *rt, KeelFrame *f, int32_t dst, int32_t t0, const char *bytes) {
    CHECK(keel_rt_lit_bytes(rt, f, t0, (const uint8_t *)bytes, (int32_t)strlen(bytes)) == KEEL_OK, "lit bytes");
    f->hdr.slots[t0 + 1] = keel_val_int(1);
    f->hdr.slots[t0 + 2] = keel_val_int(4);
    CHECK(keel_rt_binary(rt, f, t0 + 3, "..<", t0 + 1, t0 + 2, 0, -1) == KEEL_OK, "range");
    CHECK(keel_rt_slice_borrow(rt, f, dst, t0, t0 + 3, 0) == KEEL_OK, "slice_borrow");
    f->hdr.slots[t0] = keel_val_unit();
    f->hdr.slots[t0 + 3] = keel_val_unit();
}

static int32_t fn_ar_leak(KeelRt *rt, KeelFrame *f) {
    size_t before = rt->stack_arena_used;
    CHECK(keel_rt_builder_new(rt, f, 0, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "leak builder");
    ar_make_slice(rt, f, 1, 2, "xyzw");
    CHECK(ar_is_stack_obj(rt, f->hdr.slots[0]) && ar_is_stack_obj(rt, f->hdr.slots[1]) &&
          rt->stack_arena_used > before, "callee scoped objects live in the stack arena");
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_ar_explode(KeelRt *rt, KeelFrame *f) {
    ar_push_str(rt, f, 0, 1, "parent-1");
    CHECK(keel_rt_builder_new(rt, f, 2, KEEL_LAYOUT_BYTES, 0, 0) == KEEL_OK, "child bytes builder");
    keel_gc_minor(rt);
    CHECK(keel_rt_lit_str(rt, f, 3, "boom in builder", 15) == KEEL_OK, "panic msg");
    return keel_rt_panic(rt, f, 3, 0);
}

static int32_t fn_ar_guard_cb(KeelRt *rt, KeelFrame *f) {
    CHECK(ar_is_stack_obj(rt, f->hdr.slots[0]), "MutexGuard lives in the stack arena");
    keel_gc_minor(rt);
    keel_gc_major(rt);
    KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(f->hdr.slots[0]);
    CHECK(g->mutex && (g->mutex->hdr.flags & KEEL_GC_OLD) && g->mutex->hdr.kind == KEEL_OBJ_MUTEX,
          "guard->mutex forwarded by the arena root walk");
    f->hdr.slots[1] = keel_val_int(7);
    int32_t sargs[2] = { 0, 1 };
    CHECK(keel_rt_mutex_op(rt, f, 2, "set", sargs, 2, 0, -1) == KEEL_OK, "guard set");
    int32_t gargs[1] = { 0 };
    CHECK(keel_rt_mutex_op(rt, f, 2, "get", gargs, 1, 0, -1) == KEEL_OK, "guard get");
    f->hdr.result = f->hdr.slots[2];
    return KEEL_STEP_DONE;
}

static int32_t fn_ar_key_eq(KeelRt *rt, KeelFrame *f) {
    keel_rt_field_get(rt, f, 2, 0, "n", 0);
    keel_rt_field_get(rt, f, 3, 1, "n", 0);
    keel_rt_binary(rt, f, 4, "==", 2, 3, 0, -1);
    f->hdr.result = f->hdr.slots[4];
    return KEEL_STEP_DONE;
}

static int32_t fn_ar_key_hash(KeelRt *rt, KeelFrame *f) {
    g_ar_hash_in_arena = ar_is_stack_obj(rt, f->hdr.slots[1]);
    keel_gc_minor(rt);
    keel_rt_field_get(rt, f, 2, 0, "n", 0);
    int32_t wargs[2] = { 1, 2 };
    keel_rt_slice_op(rt, f, 3, "write_int", wargs, 2, 0);
    f->hdr.result = keel_val_unit();
    return KEEL_STEP_DONE;
}

static int32_t fn_ar_main(KeelRt *rt, KeelFrame *f) {
    int32_t st;
    switch (f->hdr.pc) {
    case 0: {
        size_t base_mark = rt->stack_arena_used;
        CHECK(base_mark == 0, "stack arena starts empty for the root task");

        /* A. Bytes.build: both wrappers in the arena, zero nursery allocations. */
        uint64_t y0 = rt->gc_stats.young_allocs, a0 = rt->gc_stats.stack_arena_allocs;
        CHECK(keel_rt_builder_new(rt, f, 0, KEEL_LAYOUT_BYTES, 0, 0) == KEEL_OK, "bytes builder");
        CHECK(rt->gc_stats.young_allocs == y0 && rt->gc_stats.stack_arena_allocs == a0 + 2,
              "Bytes.build wrappers allocate zero nursery objects");
        KeelObjBuilder *bb = (KeelObjBuilder *)keel_val_as_obj(f->hdr.slots[0]);
        CHECK(ar_is_stack_obj(rt, f->hdr.slots[0]) && ar_is_stack_obj(rt, bb->inner),
              "Builder + ByteBuilder carry OLD|REMEMBERED stack headers");
        CHECK(keel_rt_lit_str(rt, f, 1, "hello", 5) == KEEL_OK, "young str");
        int32_t pargs[2] = { 0, 1 };
        CHECK(keel_rt_collection_op(rt, f, 2, "push_string", pargs, 2, 0, -1) == KEEL_OK, "push_string");
        f->hdr.slots[1] = keel_val_unit();
        uint64_t wb0 = rt->gc_stats.write_barriers;
        keel_gc_minor(rt);
        ar_churn_nursery(rt, f, 1);
        keel_gc_major(rt);
        CHECK(rt->gc_stats.write_barriers == wb0 && rt->remset_count == 0,
              "stack-arena owners never enter the remembered set");
        CHECK(keel_rt_builder_freeze(rt, f, 3, 0) == KEEL_OK, "freeze bytes");
        KeelObjBytes *by = (KeelObjBytes *)keel_val_as_obj(f->hdr.slots[3]);
        CHECK(by && by->hdr.kind == KEEL_OBJ_BYTES && !keel_stack_arena_contains(rt, by) && by->len == 5 &&
              memcmp(by->buf->data + by->start, "hello", 5) == 0, "Bytes.build survived minor+major GC");
        keel_gc_minor(rt);
        CHECK(rt->stack_arena_used == base_mark, "compaction releases frozen Builder + ByteBuilder");

        /* B. List.build: young items reachable only via an arena builder survive. */
        CHECK(keel_rt_builder_new(rt, f, 0, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "list builder");
        for (int i = 0; i < 50; i++) {
            char buf[32];
            snprintf(buf, sizeof(buf), "item-%d", i);
            ar_push_str(rt, f, 0, 1, buf);
        }
        keel_gc_minor(rt);
        KeelObjBuilder *lb = (KeelObjBuilder *)keel_val_as_obj(f->hdr.slots[0]);
        CHECK((keel_val_as_obj(lb->inner)->flags & KEEL_GC_OLD) && !keel_stack_arena_contains(rt, keel_val_as_obj(lb->inner)),
              "builder inner list promoted to the heap via the arena root walk");
        ar_churn_nursery(rt, f, 1);
        keel_gc_major(rt);
        CHECK(keel_rt_builder_freeze(rt, f, 3, 0) == KEEL_OK, "freeze list");
        KeelObjList *lst = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
        CHECK(lst && lst->len == 50 && ar_str_eq(keel_list_get(lst, 7), "item-7") &&
              ar_str_eq(keel_list_get(lst, 49), "item-49"), "List.build items intact after minor+major GC");
        keel_gc_minor(rt);
        CHECK(rt->stack_arena_used == base_mark, "compaction releases frozen list builder");

        /* C. Record.build: alias, clone once on first write, then mutate in place. */
        f->hdr.slots[5] = keel_val_int(1);
        f->hdr.slots[6] = keel_val_int(2);
        f->hdr.slots[7] = keel_val_int(3);
        int32_t cargs[3] = { 5, 6, 7 };
        CHECK(keel_rt_construct(rt, f, 4, 0, cargs, 3) == KEEL_OK, "construct base");
        uint64_t yr = rt->gc_stats.young_allocs;
        CHECK(keel_rt_builder_new(rt, f, 0, KEEL_LAYOUT_RECORD, 1, 4) == KEEL_OK, "record builder");
        CHECK(rt->gc_stats.young_allocs == yr, "Record.build(base) allocates nothing up front");
        CHECK(keel_rt_lit_str(rt, f, 1, "A", 1) == KEEL_OK, "A");
        yr = rt->gc_stats.young_allocs;
        CHECK(keel_rt_field_set(rt, f, 2, 0, 1, "a", 0) == KEEL_OK, "set a");
        CHECK(rt->gc_stats.young_allocs == yr + 1, "first field write clones base exactly once");
        CHECK(keel_rt_lit_str(rt, f, 1, "B", 1) == KEEL_OK, "B");
        yr = rt->gc_stats.young_allocs;
        CHECK(keel_rt_field_set(rt, f, 2, 0, 1, "b", 0) == KEEL_OK, "set b");
        CHECK(rt->gc_stats.young_allocs == yr, "second field write is in place");
        keel_gc_minor(rt);
        CHECK(keel_rt_lit_str(rt, f, 1, "C", 1) == KEEL_OK, "C");
        uint64_t wbr = rt->gc_stats.write_barriers;
        CHECK(keel_rt_field_set(rt, f, 2, 0, 1, "c", 0) == KEEL_OK, "set c");
        CHECK(rt->gc_stats.write_barriers == wbr + 1, "in-place write into promoted copy hits the barrier");
        f->hdr.slots[1] = keel_val_unit();
        keel_gc_minor(rt);
        ar_churn_nursery(rt, f, 1);
        CHECK(keel_rt_builder_freeze(rt, f, 3, 0) == KEEL_OK, "freeze record");
        KeelObjRecord *nr = (KeelObjRecord *)keel_val_as_obj(f->hdr.slots[3]);
        KeelObjRecord *orig = (KeelObjRecord *)keel_val_as_obj(f->hdr.slots[4]);
        CHECK(nr != orig && ar_str_eq(nr->fields[0], "A") && ar_str_eq(nr->fields[1], "B") &&
              ar_str_eq(nr->fields[2], "C"), "Record.build result has all three writes");
        CHECK(orig->fields[0].payload == 1 && orig->fields[1].payload == 2 && orig->fields[2].payload == 3,
              "Record.build base stays immutable");
        keel_gc_minor(rt);
        CHECK(rt->stack_arena_used == base_mark, "compaction releases frozen record builder");
        f->hdr.slots[4] = keel_val_unit();

        /* D. with_slice: an arena slice keeps its young buffer alive. */
        ar_make_slice(rt, f, 10, 6, "abcdef");
        CHECK(ar_is_stack_obj(rt, f->hdr.slots[10]), "slice lives in the stack arena");
        keel_gc_minor(rt);
        ar_churn_nursery(rt, f, 1);
        keel_gc_major(rt);
        KeelObjSlice *sl = (KeelObjSlice *)keel_val_as_obj(f->hdr.slots[10]);
        CHECK((sl->buf->hdr.flags & KEEL_GC_OLD) && sl->start == 1 && sl->len == 3 &&
              memcmp(sl->buf->data + sl->start, "bcd", 3) == 0, "slice buffer rewritten by the arena walk");
        g_ar_slice_mark = rt->stack_arena_used;

        /* E. Frame pop rewinds whatever a callee left behind. */
        g_ar_before_call = rt->stack_arena_used;
        st = keel_rt_call_direct(rt, f, 11, 1, NULL, 0, 0, 1);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 1: {
        CHECK(rt->stack_arena_used == g_ar_before_call, "callee frame pop rewinds the stack arena");

        /* F. panic inside a child builder, caught by recover: rewind + parent survives. */
        CHECK(keel_rt_builder_new(rt, f, 11, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "parent builder");
        ar_push_str(rt, f, 11, 1, "parent-0");
        g_ar_guard_mark = rt->stack_arena_used;
        CHECK(keel_rt_recover_enter(rt, f, 12, 3, 13) == KEEL_OK, "recover_enter");
        CHECK(keel_rt_builder_new(rt, f, 14, KEEL_LAYOUT_MAP, 0, 0) == KEEL_OK, "child builder in body");
        int32_t eargs[1] = { 11 };
        st = keel_rt_call_direct(rt, f, 15, 2, eargs, 1, 0, 2);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 2:
        CHECK(false, "explode_in should not return normally");
        return KEEL_STEP_DONE;
    case 3: {
        CHECK(rt->stack_arena_used == g_ar_guard_mark, "recover handler rewinds to the guard watermark");
        keel_rt_field_get(rt, f, 16, 13, "primary", 0);
        CHECK(ar_str_eq(f->hdr.slots[16], "boom in builder"), "recovered builder panic");
        keel_gc_minor(rt);
        ar_push_str(rt, f, 11, 1, "parent-2");
        CHECK(keel_rt_builder_freeze(rt, f, 16, 11) == KEEL_OK, "freeze parent");
        KeelObjList *pl = (KeelObjList *)keel_val_as_obj(f->hdr.slots[16]);
        CHECK(pl && pl->len == 3 && ar_str_eq(keel_list_get(pl, 0), "parent-0") &&
              ar_str_eq(keel_list_get(pl, 1), "parent-1") && ar_str_eq(keel_list_get(pl, 2), "parent-2"),
              "live parent builder survives the child panic");
        keel_gc_minor(rt);
        CHECK(rt->stack_arena_used == g_ar_slice_mark, "compaction releases parent down to the live slice");

        /* G. Mutex.with_lock: the guard is released with its continuation frame. */
        f->hdr.slots[17] = keel_val_int(0);
        int32_t mnew[1] = { 17 };
        CHECK(keel_rt_mutex_op(rt, f, 18, "new", mnew, 1, 0, -1) == KEEL_OK, "mutex new");
        CHECK(keel_rt_closure_make(rt, f, 19, 3, NULL, 0) == KEEL_OK, "guard closure");
        int32_t wargs[2] = { 18, 19 };
        st = keel_rt_mutex_op(rt, f, 20, "with_lock", wargs, 2, 0, 4);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 4: {
        CHECK(f->hdr.slots[20].tag == KEEL_VAL_INT && f->hdr.slots[20].payload == 7, "with_lock == 7");
        CHECK(rt->stack_arena_used == g_ar_slice_mark, "with_lock releases its guard");

        /* H. Custom Hashable: HashState lives in the arena for the hash continuation. */
        CHECK(keel_rt_collection_new(rt, f, 21, KEEL_LAYOUT_MUT_MAP) == KEEL_OK, "mut map");
        f->hdr.slots[22] = keel_val_int(5);
        int32_t kargs[1] = { 22 };
        CHECK(keel_rt_construct(rt, f, 23, 1, kargs, 1) == KEEL_OK, "construct key");
        int32_t iargs[3] = { 21, 23, 22 };
        st = keel_rt_collection_op(rt, f, 16, "insert", iargs, 3, 0, 5);
        if (st != KEEL_OK) return st;
        /* fallthrough */
    }
    case 5: {
        CHECK(g_ar_hash_in_arena, "HashState passed to Hashable.hash lives in the stack arena");
        CHECK(rt->stack_arena_used == g_ar_slice_mark, "hash continuation pop releases the HashState");
        f->hdr.result = keel_val_bool(true);
        return KEEL_STEP_DONE;
    }
    }
    return KEEL_STEP_DONE;
}

static void test_scoped_stack_arena(void) {
    static const KeelFnDesc fns[] = {
        { "main",       fn_ar_main,     0, NULL, 24, 0 },
        { "leak",       fn_ar_leak,     0, NULL,  6, 0 },
        { "explode_in", fn_ar_explode,  1, k_p1,  4, 0 },
        { "guard_cb",   fn_ar_guard_cb, 1, k_p1,  3, 0 },
        { "AKey.eq",    fn_ar_key_eq,   2, k_p2,  5, 0 },
        { "AKey.hash",  fn_ar_key_hash, 2, k_p2,  4, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 2, k_ar_schemas, 0, NULL, 6, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, true);
    CHECK(rt->stack_arena_base != NULL && rt->stack_arena_cap > 0, "stack arena enabled by default");
    if (rt->nursery_cap > 8192) {
        free(rt->nursery_base);
        rt->nursery_cap = 8192;
        rt->nursery_base = (uint8_t *)malloc(rt->nursery_cap);
        rt->hdr.nursery_cur = rt->nursery_base;
        keel_rt_sync_nursery_limit(rt);
    }
#ifdef KEEL_DEBUG_GC
    uint64_t shadow0 = rt->gc_shadow_checks;
#endif
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_rt_run_entry(rt, "main", &val, &fail);
    if (!ok) {
        fprintf(stderr, "FAIL stack arena test panicked: %s\n",
                (fail && fail->primary) ? fail->primary->data : "unknown");
        exit(1);
    }
    CHECK(val.tag == KEEL_VAL_BOOL && val.payload == 1, "stack arena suite returned true");
    CHECK(rt->stack_arena_used == 0, "task exit releases every stack-arena object (no watermark leak)");
    CHECK(rt->gc_stats.stack_arena_allocs >= 12 && rt->gc_stats.stack_arena_fallbacks == 0,
          "scoped wrappers hit the stack arena");
#ifdef KEEL_DEBUG_GC
    if (rt->gc_shadow_check_enabled) {
        CHECK(rt->gc_shadow_checks > shadow0, "shadow checker covered stack-arena roots");
    }
#endif
    keel_rt_destroy(rt);

    /* Full arena: clean nursery fallback, LIFO release of the arena-resident part. */
    rt = keel_rt_create(&mod, 512, true);
    free(rt->stack_arena_base);
    rt->stack_arena_cap = 64; /* exactly one KeelObjBuilder (48 bytes) fits */
    rt->stack_arena_base = (uint8_t *)malloc(rt->stack_arena_cap);
    KeelVal slots[8];
    for (int i = 0; i < 8; i++) slots[i] = keel_val_unit();
    KeelFrame frame;
    memset(&frame, 0, sizeof(frame));
    frame.hdr.slots = slots;
    frame.hdr.slot_count = 8;
    /* The bare frame is not a GC root: keep the nursery fallbacks rooted. */
    rt->gc_stress_enabled = false;
    keel_rt_sync_nursery_limit(rt);
    for (int32_t i = 0; i < 3; i++) {
        CHECK(keel_rt_builder_new(rt, &frame, i, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "nested builder");
    }
    CHECK(ar_is_stack_obj(rt, slots[0]) && !keel_stack_arena_contains(rt, keel_val_as_obj(slots[1])) &&
          !keel_stack_arena_contains(rt, keel_val_as_obj(slots[2])) && rt->gc_stats.stack_arena_fallbacks == 2,
          "deep nesting falls back to the nursery once the arena is full");
    for (int32_t i = 2; i >= 0; i--) {
        ar_push_str(rt, &frame, i, 4, "x");
        size_t rmark = rt->temp_root_count;
        for (int32_t j = 0; j < 3; j++) keel_gc_root_push(rt, slots[j]);
        keel_gc_minor(rt);
        for (int32_t j = 0; j < 3; j++) slots[j] = rt->temp_roots[rmark + (size_t)j];
        keel_gc_root_pop(rt, rmark);
        CHECK(keel_stack_arena_contains(rt, keel_val_as_obj(slots[0])), "arena builder never moves");
        CHECK(keel_rt_builder_freeze(rt, &frame, 5 + i, i) == KEEL_OK, "freeze nested");
    }
    keel_stack_arena_release(rt, 0);
    CHECK(rt->stack_arena_used == 0, "fallback builders release cleanly on scope exit");
    keel_gc_major(rt);
    keel_rt_destroy(rt);

    /* Disabled arena (KEEL_GC_STACK_ARENA=0 equivalent): pure nursery behaviour. */
    rt = keel_rt_create(&mod, 512, true);
    free(rt->stack_arena_base);
    rt->stack_arena_base = NULL;
    rt->stack_arena_cap = 0;
    rt->gc_stress_enabled = false;
    keel_rt_sync_nursery_limit(rt);
    for (int i = 0; i < 8; i++) slots[i] = keel_val_unit();
    CHECK(keel_rt_builder_new(rt, &frame, 0, KEEL_LAYOUT_BYTES, 0, 0) == KEEL_OK, "disabled bytes builder");
    KeelObjHdr *db = keel_val_as_obj(slots[0]);
    CHECK(!(db->flags & KEEL_GC_OLD) && rt->gc_stats.stack_arena_fallbacks == 2, "disabled arena uses the nursery");
    size_t dmark = keel_gc_root_push(rt, slots[0]);
    keel_gc_minor(rt);
    slots[0] = rt->temp_roots[dmark];
    keel_gc_root_pop(rt, dmark);
    CHECK(keel_rt_builder_freeze(rt, &frame, 1, 0) == KEEL_OK, "disabled freeze");
    keel_rt_destroy(rt);

    /* Forged post-freeze builder access: aliased frozen builder must never be
     * overwritten by a subsequent BuilderNew in the same frame, and must trap. */
    rt = keel_rt_create(&mod, 512, true);
    for (int i = 0; i < 8; i++) slots[i] = keel_val_unit();
    CHECK(keel_rt_builder_new(rt, &frame, 0, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "b0");
    slots[6] = slots[0]; /* retain an alias slot across BuilderFreeze */
    CHECK(keel_rt_builder_freeze(rt, &frame, 2, 0) == KEEL_OK, "freeze b0 with alias");
    CHECK(slots[0].tag == KEEL_VAL_UNIT && rt->stack_arena_used > 0,
          "aliased frozen builder stays pinned in the arena until frame exit");
    CHECK(keel_rt_builder_new(rt, &frame, 1, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "b1");
    CHECK(keel_val_as_obj(slots[1]) != keel_val_as_obj(slots[6]),
          "new builder does not overwrite aliased frozen builder");
    slots[4] = keel_val_int(99);
    int32_t bad_push[2] = { 6, 4 };
    CHECK(keel_rt_collection_op(rt, &frame, 5, "push", bad_push, 2, 0, -1) == KEEL_STEP_PANICKED &&
          rt->has_fatal && rt->fatal_failure &&
          strstr(rt->fatal_failure->primary->data, "frozen builder") != NULL,
          "post-freeze mutation through alias traps with fatal frozen builder");
    KeelObjList *b1_list = (KeelObjList *)keel_val_as_obj(((KeelObjBuilder *)keel_val_as_obj(slots[1]))->inner);
    CHECK(b1_list && b1_list->len == 0, "b1 untouched by trapped post-freeze write");
    keel_rt_destroy(rt);
}

static int32_t fn_abiv2_lists(KeelRt *rt, KeelFrame *f) {
    CHECK(keel_rt_collection_new(rt, f, 0, KEEL_LAYOUT_MUT_LIST_I64) == KEEL_OK, "mut_list_i64 new");
    for (int64_t i = 0; i < 200; i++) {
        f->hdr.slots[1] = keel_val_int(i * 3 - 50);
        int32_t pargs[2] = { 0, 1 };
        CHECK(keel_rt_collection_op(rt, f, 2, "push", pargs, 2, -1, -1) == KEEL_OK, "i64 push");
    }
    KeelObjMutable *mi = (KeelObjMutable *)keel_val_as_obj(f->hdr.slots[0]);
    KeelObjList *li = (KeelObjList *)keel_val_as_obj(mi->inner);
    CHECK(li && li->len == 200 && li->elem_kind == KEEL_LIST_ELEM_I64 &&
          li->arr && li->arr->kind == KEEL_OBJ_I64_ARRAY,
          "MutList[Int] backed by KEEL_OBJ_I64_ARRAY");
    CHECK(li->arr->obj_size < keel_flex_alloc_size(sizeof(KeelObjValArray), offsetof(KeelObjValArray, items),
                                                   keel_list_arr_cap(li), sizeof(KeelVal), 0),
          "KEEL_OBJ_I64_ARRAY uses half the element memory of KeelObjValArray");
    int32_t sargs[1] = { 0 };
    CHECK(keel_rt_collection_op(rt, f, 3, "snapshot", sargs, 1, -1, -1) == KEEL_OK, "i64 snapshot");
    KeelObjList *snap = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
    CHECK(snap->arr->kind == KEEL_OBJ_I64_ARRAY && snap->len == 200, "snapshot preserves I64_ARRAY");
    KeelObjList *boxed = keel_alloc_list(rt, 200);
    f->hdr.slots[13] = keel_val_obj(&boxed->hdr);
    snap = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
    boxed->len = 200;
    for (size_t i = 0; i < 200; i++) {
        ((KeelObjValArray *)boxed->arr)->items[i] = keel_val_int((int64_t)i * 3 - 50);
    }
    CHECK(keel_try_equal_sync(rt, false, f->hdr.slots[3], f->hdr.slots[13], 0) == 1,
          "unboxed I64 list == boxed VAL list");
    int64_t h1 = 0, h2 = 0;
    CHECK(keel_try_hash_sync(KEEL_FNV_OFFSET, f->hdr.slots[3], &h1, 0) &&
          keel_try_hash_sync(KEEL_FNV_OFFSET, f->hdr.slots[13], &h2, 0) && h1 == h2,
          "unboxed I64 list hash == boxed VAL list hash");
    keel_gc_minor(rt);
    keel_gc_major(rt);
    snap = (KeelObjList *)keel_val_as_obj(f->hdr.slots[3]);
    CHECK(snap->arr->kind == KEEL_OBJ_I64_ARRAY && keel_list_get(snap, 199).payload == 199 * 3 - 50,
          "I64_ARRAY survives minor + major GC with exact elements");

    /* 3. Unboxed F64 numeric list: exact -0.0 / +0.0 / NaN bit preservation & IEEE equality */
    f->hdr.slots[4] = keel_val_float_bits(UINT64_C(0x8000000000000000));
    f->hdr.slots[5] = keel_val_float_bits(UINT64_C(0x0000000000000000));
    f->hdr.slots[6] = keel_val_float_bits(UINT64_C(0x7ff8000000000042));
    int32_t fargs[3] = { 4, 5, 6 };
    CHECK(keel_rt_list_make_typed(rt, f, 7, KEEL_LAYOUT_LIST_F64, fargs, 3) == KEEL_OK, "list_make_typed F64");
    keel_gc_minor(rt);
    keel_gc_major(rt);
    KeelObjList *lf = (KeelObjList *)keel_val_as_obj(f->hdr.slots[7]);
    CHECK(lf->arr->kind == KEEL_OBJ_F64_ARRAY && lf->len == 3, "F64_ARRAY kind preserved across GC");
    CHECK((uint64_t)keel_list_get(lf, 0).payload == UINT64_C(0x8000000000000000), "-0.0 sign bit preserved");
    CHECK((uint64_t)keel_list_get(lf, 2).payload == UINT64_C(0x7ff8000000000042), "NaN payload preserved");
    CHECK(keel_try_equal_sync(rt, false, f->hdr.slots[7], f->hdr.slots[7], 0) == 0,
          "F64 list with NaN != itself");
    f->hdr.slots[9] = keel_val_float_bits(UINT64_C(0x8000000000000000));
    f->hdr.slots[10] = keel_val_float_bits(UINT64_C(0x0000000000000000));
    int32_t z1[2] = { 9, 10 };
    int32_t z2[2] = { 10, 9 };
    CHECK(keel_rt_list_make_typed(rt, f, 11, KEEL_LAYOUT_LIST_F64, z1, 2) == KEEL_OK, "z1");
    CHECK(keel_rt_list_make_typed(rt, f, 12, KEEL_LAYOUT_LIST_F64, z2, 2) == KEEL_OK, "z2");
    CHECK(keel_try_equal_sync(rt, false, f->hdr.slots[11], f->hdr.slots[12], 0) == 1,
          "F64_ARRAY [-0.0, +0.0] == [+0.0, -0.0]");
    f->hdr.result = keel_val_int(1);
    return KEEL_STEP_DONE;
}

static void test_abi_v2_inline_nursery_and_unboxed_arrays(void) {
    /* 1. KeelRtHeader inline bump-pointer fast mode vs slow/instrumented trap */
    KeelRt *rt = keel_rt_create(NULL, 512, false);
    if (!rt->gc_stress_enabled) {
        CHECK(rt->hdr.nursery_cur == rt->nursery_base, "fast mode nursery_cur starts at base");
        CHECK(rt->hdr.nursery_limit == rt->nursery_base + rt->nursery_cap, "fast mode nursery_limit == end");
        size_t sz = (offsetof(KeelObjTuple, items) + 2 * sizeof(KeelVal) + 7u) & ~(size_t)7u;
        uintptr_t rem = (uintptr_t)rt->hdr.nursery_limit - (uintptr_t)rt->hdr.nursery_cur;
        CHECK(rem >= sz, "fast mode has inline nursery room");
        KeelObjTuple *t = (KeelObjTuple *)(void *)rt->hdr.nursery_cur;
        rt->hdr.nursery_cur += sz;
        memset(t, 0, sz);
        t->hdr.kind = KEEL_OBJ_TUPLE;
        t->hdr.obj_size = sz;
        t->len = 2;
        t->items[0] = keel_val_int(42);
        t->items[1] = keel_val_int(99);
        CHECK(keel_rt_nursery_used(rt) == sz, "inline bump advances keel_rt_nursery_used");
        size_t r = keel_gc_root_push(rt, keel_val_obj(&t->hdr));
        keel_gc_minor(rt);
        KeelObjTuple *promoted = (KeelObjTuple *)keel_val_as_obj(rt->temp_roots[r]);
        CHECK(promoted && (promoted->hdr.flags & KEEL_GC_OLD) &&
              promoted->items[0].payload == 42 && promoted->items[1].payload == 99,
              "inline-bumped tuple survives minor GC promotion");
        CHECK(rt->hdr.nursery_cur == rt->nursery_base &&
              rt->hdr.nursery_limit == rt->nursery_base + rt->nursery_cap,
              "minor GC resets nursery_cur and nursery_limit in fast mode");
        keel_gc_root_pop(rt, r);
    } else {
        CHECK(rt->hdr.nursery_limit == rt->hdr.nursery_cur,
              "stress mode traps inline bump via nursery_limit == nursery_cur");
    }
    keel_rt_destroy(rt);

    KeelRt *rt_stats = keel_rt_create(NULL, 512, true);
    CHECK(rt_stats->hdr.nursery_limit == rt_stats->hdr.nursery_cur,
          "gc_stats mode traps inline bump via nursery_limit == nursery_cur");
    size_t cell_sz = (sizeof(KeelObjCell) + 7u) & ~(size_t)7u;
    KeelObjCell *c = (KeelObjCell *)keel_rt_alloc_young_slow(rt_stats, KEEL_OBJ_CELL, (int32_t)cell_sz);
    CHECK(c && c->hdr.kind == KEEL_OBJ_CELL && rt_stats->gc_stats.young_allocs == 1,
          "keel_rt_alloc_young_slow allocates and updates gc_stats");
    CHECK(rt_stats->hdr.nursery_limit == rt_stats->hdr.nursery_cur,
          "stats mode keeps nursery_limit == nursery_cur after slow alloc");
    keel_rt_destroy(rt_stats);

    /* 2. Run unboxed I64/F64 list torture inside a rooted KeelFrame */
    static const KeelFnDesc fns[] = {
        { "main", fn_abiv2_lists, 0, NULL, 16, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, fns
    };
    KeelRt *rt_list = keel_rt_create(&mod, 512, false);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    CHECK(keel_rt_run_entry(rt_list, "main", &val, &fail) && val.payload == 1,
          "unboxed I64/F64 list suite succeeded under rooted frame");
    keel_rt_destroy(rt_list);
}

static int32_t fn_w10_scoped_closure(KeelRt *rt, KeelFrame *frame) {
    KeelObjString *s_cap = keel_alloc_string(rt, "scoped-cap", 10);
    frame->hdr.slots[0] = keel_val_obj(&s_cap->hdr);
    CHECK(keel_rt_builder_new(rt, frame, 1, KEEL_LAYOUT_LIST, 0, 0) == KEEL_OK, "builder cap");
    uint64_t young_before = rt->gc_stats.young_allocs;
    uint64_t arena_before = rt->gc_stats.stack_arena_allocs;
    int32_t caps[2] = { 0, 1 };
    CHECK(keel_fast_closure_make_scoped(rt, frame, 2, 0, caps, 2) == KEEL_OK, "closure_make_scoped");
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[2]);
    CHECK(cl && cl->hdr.kind == KEEL_OBJ_CLOSURE && cl->len == 2, "scoped closure header");
    CHECK(keel_stack_arena_contains(rt, cl), "scoped closure allocated in stack arena");
    CHECK(rt->gc_stats.young_allocs == young_before &&
          rt->gc_stats.stack_arena_allocs == arena_before + 1,
          "scoped closure does zero young allocations");
    /* Minor GC must trace & forward captured young string inside the stack-arena closure. */
    frame->hdr.slots[0] = keel_val_unit();
    keel_gc_minor(rt);
    KeelObjClosure *cl_after = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[2]);
    CHECK(cl_after == cl && keel_stack_arena_contains(rt, cl_after), "stack-arena closure never moves");
    KeelObjString *s_after = (KeelObjString *)keel_val_as_obj(cl_after->captures[0]);
    CHECK(s_after && s_after->hdr.kind == KEEL_OBJ_STRING && (s_after->hdr.flags & KEEL_GC_OLD) &&
          s_after->len == 10 && memcmp(s_after->data, "scoped-cap", 10) == 0,
          "captured young string forwarded through stack-arena closure root walk");
    /* Compaction preserves live closure & its arena builder, then reclaims once dead. */
    size_t used_live = rt->stack_arena_used;
    keel_gc_compact_top_frame_arena(rt);
    CHECK(rt->stack_arena_used == used_live, "compaction preserves live scoped closure + builder");
    frame->hdr.slots[1] = keel_val_unit();
    frame->hdr.slots[2] = keel_val_unit();
    keel_gc_compact_top_frame_arena(rt);
    CHECK(rt->stack_arena_used == frame->arena_mark, "compaction reclaims dead scoped closure + builder");
    frame->hdr.result = keel_val_int(1);
    return KEEL_STEP_DONE;
}

static void test_w10_arena_policy_and_scoped_closures(void) {
    /* 1. Scoped closure stack-arena allocation (INV-062 Phase 1b) */
    static const KeelFnDesc fns[] = {
        { "main", fn_w10_scoped_closure, 0, NULL, 8, 0 }
    };
    static const KeelModule mod = {
        KEEL_NATIVE_ABI_VERSION, 0, NULL, 0, NULL, 0, NULL, 1, fns
    };
    KeelRt *rt = keel_rt_create(&mod, 512, true);
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    CHECK(keel_rt_run_entry(rt, "main", &val, &fail) && val.payload == 1,
          "scoped closure stack-arena suite succeeded");
    CHECK(rt->stack_arena_used == 0, "task exit rewinds scoped closure arena");
    keel_rt_destroy(rt);

    /* 2. Policy-based monotonic bump-chunk heap arena (KEEL_GC_POLICY=arena) */
    KeelRt *art = keel_rt_create(&mod, 512, true);
    if (!art->gc_stress_enabled) {
        free(art->nursery_base);
        art->nursery_cap = 4096u;
        art->nursery_base = (uint8_t *)malloc(art->nursery_cap);
        CHECK(art->nursery_base != NULL, "small arena nursery");
        art->hdr.nursery_cur = art->nursery_base;
        keel_rt_sync_nursery_limit(art);
        art->gc_policy_arena = true;
        art->arena_total_bytes = art->nursery_cap;
        art->arena_max_bytes = 0;

        KeelObjString *first = keel_alloc_string(art, "first-chunk", 11);
        size_t r_first = keel_gc_root_push(art, keel_val_obj(&first->hdr));
        /* Allocate > 32 KB across multiple retired chunks without triggering minor GC. */
        for (int i = 0; i < 400; i++) {
            KeelObjString *tmp = keel_alloc_string(art, "0123456789abcdef0123456789abcdef", 32);
            CHECK(tmp != NULL, "arena alloc");
        }
        CHECK(art->gc_stats.minor_gcs == 0 && art->gc_stats.major_gcs == 0,
              "arena policy runs zero minor/major GCs while growing chunks");
        CHECK(art->gc_stats.arena_chunks_allocated >= 2 && art->arena_chunks != NULL,
              "arena policy retired and grew multiple chunks");
        KeelObjString *first_now = (KeelObjString *)keel_val_as_obj(art->temp_roots[r_first]);
        CHECK(first_now == first && first_now->len == 11 &&
              memcmp(first_now->data, "first-chunk", 11) == 0,
              "object in retired chunk remains intact without moving");
        /* Explicit minor GC (e.g. par.map quiescence) evacuates live objects and frees retired chunks. */
        keel_gc_minor(art);
        CHECK(art->arena_chunks == NULL && art->arena_chunk_count == 0,
              "minor GC frees retired arena chunks after evacuating live objects");
        KeelObjString *first_prom = (KeelObjString *)keel_val_as_obj(art->temp_roots[r_first]);
        CHECK(first_prom && (first_prom->hdr.flags & KEEL_GC_OLD) &&
              first_prom->len == 11 && memcmp(first_prom->data, "first-chunk", 11) == 0,
              "live object from retired chunk promoted cleanly on minor GC");
        keel_gc_root_pop(art, r_first);

        /* Soft cap KEEL_GC_ARENA_MAX_BYTES triggers clean GC fallback instead of exceeding cap. */
        art->arena_max_bytes = art->nursery_cap;
        uint64_t m_before = art->gc_stats.minor_gcs;
        for (int i = 0; i < 2000; i++) {
            KeelObjString *tmp = keel_alloc_string(art, "cap-fallback-test-string-payload", 32);
            CHECK(tmp != NULL, "capped arena alloc");
        }
        CHECK(art->gc_stats.minor_gcs > m_before,
              "arena soft cap falls back cleanly to minor GC");
    }
    keel_rt_destroy(art);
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
        keel_rt_closure_make(rt, f, 2, 0, NULL, 0);
        f->hdr.slots[1] = keel_val_int(7);
        keel_atomic_store_i64(&g_bail_probe_ran, 1);
        f->hdr.slots[0] = keel_val_int(42);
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

static void test_concurrency_bugfixes(void) {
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

static void test_gamma_phase2(void) {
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

#endif /* !__wasi__ */

static void test_gamma_phase3(void) {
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
#endif
}

int main(int argc, char **argv) {
    /* If invoked with --cli-test, exercise keel_rt_main directly with remaining flags */
    if (argc >= 2 && strcmp(argv[1], "--cli-test") == 0) {
        static const KeelFnDesc fns[] = {
            { "main",      fn_gc_stress, 0, NULL, 8, 0 },
            { "explode",   fn_cli_panic, 0, NULL, 2, 0 },
            { "defer_two", fn_defer_two, 0, NULL, 2, 0 }
        };
        static const KeelModule mod = {
            KEEL_NATIVE_ABI_VERSION, 2, k_sched_spans, 1, k_gc_schemas, 0, NULL, 3, fns
        };
        return keel_rt_main(&mod, argc - 1, argv + 1);
    }

    test_abi_symbol_completeness();
    test_float_formatting();
    test_gc_core();
    test_gc_safepoints();
    test_gc_generations();
    test_scoped_stack_arena();
    test_scheduler_and_runtime();
    test_ctfe_errors();
    test_extra_edge_cases();
    test_wait_token_teardown();
    test_gc_size_and_overflow();
    test_flex_arrays_ubsan();
    test_long_nominal_keys();
    test_embedded_nul_panic_text();
    test_cli_max_call_depth_validation();
    test_cabi_module_validation();
    test_fip_reuse_gc_torture();
    test_disentangled_par_multicore();
    test_abi_v2_inline_nursery_and_unboxed_arrays();
    test_w10_arena_policy_and_scoped_closures();
    test_concurrency_bugfixes();
    test_gamma_phase2();
    test_gamma_phase3();

    printf("test_gc_smoke: %" PRIu32 " checks passed\n", keel_atomic_load_u32(&g_checks));
    return 0;
}
