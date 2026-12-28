#include "keel_test_smoke.h"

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

void test_fip_reuse_gc_torture(void) {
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

void test_scoped_stack_arena(void) {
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

void test_abi_v2_inline_nursery_and_unboxed_arrays(void) {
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

void test_w10_arena_policy_and_scoped_closures(void) {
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
