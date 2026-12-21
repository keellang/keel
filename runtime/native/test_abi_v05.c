/* Standalone C11 ABI Stability Contract Suite for Keel Native Runtime v2.
 * Intentionally includes ONLY the public header "keel_rt.h" plus standard C11 headers
 * to verify self-containedness and exact binary layout/signature guarantees. */

#include "keel_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* ============================================================================
 * 1. Compile-Time ABI Version & Enum Discriminant Locks
 * ============================================================================ */

_Static_assert(KEEL_NATIVE_ABI_VERSION == 2, "KEEL_NATIVE_ABI_VERSION must be 2");

_Static_assert(KEEL_OK == 0, "KEEL_OK must be 0");
_Static_assert(KEEL_STEP_DONE == 0, "KEEL_STEP_DONE must be 0");
_Static_assert(KEEL_STEP_SUSPENDED == 1, "KEEL_STEP_SUSPENDED must be 1");
_Static_assert(KEEL_STEP_PANICKED == 2, "KEEL_STEP_PANICKED must be 2");

_Static_assert(KEEL_VAL_UNIT == 0, "KEEL_VAL_UNIT must be 0");
_Static_assert(KEEL_VAL_BOOL == 1, "KEEL_VAL_BOOL must be 1");
_Static_assert(KEEL_VAL_INT == 2, "KEEL_VAL_INT must be 2");
_Static_assert(KEEL_VAL_FLOAT == 3, "KEEL_VAL_FLOAT must be 3");
_Static_assert(KEEL_VAL_RUNE == 4, "KEEL_VAL_RUNE must be 4");
_Static_assert(KEEL_VAL_OBJ == 5, "KEEL_VAL_OBJ must be 5");

_Static_assert(KEEL_LAYOUT_LIST == 0, "KEEL_LAYOUT_LIST must be 0");
_Static_assert(KEEL_LAYOUT_SET == 1, "KEEL_LAYOUT_SET must be 1");
_Static_assert(KEEL_LAYOUT_MAP == 2, "KEEL_LAYOUT_MAP must be 2");
_Static_assert(KEEL_LAYOUT_MUT_LIST == 3, "KEEL_LAYOUT_MUT_LIST must be 3");
_Static_assert(KEEL_LAYOUT_MUT_SET == 4, "KEEL_LAYOUT_MUT_SET must be 4");
_Static_assert(KEEL_LAYOUT_MUT_MAP == 5, "KEEL_LAYOUT_MUT_MAP must be 5");
_Static_assert(KEEL_LAYOUT_BYTES == 6, "KEEL_LAYOUT_BYTES must be 6");
_Static_assert(KEEL_LAYOUT_RECORD == 7, "KEEL_LAYOUT_RECORD must be 7");
_Static_assert(KEEL_LAYOUT_LIST_I64 == 8, "KEEL_LAYOUT_LIST_I64 must be 8");
_Static_assert(KEEL_LAYOUT_LIST_F64 == 9, "KEEL_LAYOUT_LIST_F64 must be 9");
_Static_assert(KEEL_LAYOUT_MUT_LIST_I64 == 10, "KEEL_LAYOUT_MUT_LIST_I64 must be 10");
_Static_assert(KEEL_LAYOUT_MUT_LIST_F64 == 11, "KEEL_LAYOUT_MUT_LIST_F64 must be 11");

_Static_assert(KEEL_SCHEMA_RECORD == 0, "KEEL_SCHEMA_RECORD must be 0");
_Static_assert(KEEL_SCHEMA_CLASS == 1, "KEEL_SCHEMA_CLASS must be 1");
_Static_assert(KEEL_SCHEMA_ENUM == 2, "KEEL_SCHEMA_ENUM must be 2");

_Static_assert(KEEL_CLI_RET_EVAL == 0, "KEEL_CLI_RET_EVAL must be 0");
_Static_assert(KEEL_CLI_RET_UNIT == 1, "KEEL_CLI_RET_UNIT must be 1");
_Static_assert(KEEL_CLI_RET_INT == 2, "KEEL_CLI_RET_INT must be 2");
_Static_assert(KEEL_CLI_RET_RESULT == 3, "KEEL_CLI_RET_RESULT must be 3");
_Static_assert(KEEL_CLI_RET_MASK == 0xFF, "KEEL_CLI_RET_MASK must be 0xFF");
_Static_assert(KEEL_CLI_FLAG_ACCEPTS_ARGS == 0x100, "KEEL_CLI_FLAG_ACCEPTS_ARGS must be 0x100");

/* ============================================================================
 * 2. Compile-Time Struct Layout Locks (sizeof, _Alignof, offsetof)
 * ============================================================================ */

_Static_assert(sizeof(KeelVal) == 16, "KeelVal size must be 16");
_Static_assert(_Alignof(KeelVal) == 8, "KeelVal align must be 8");
_Static_assert(offsetof(KeelVal, tag) == 0, "KeelVal.tag offset must be 0");
_Static_assert(offsetof(KeelVal, payload) == 8, "KeelVal.payload offset must be 8");

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(KeelRtHeader) == 16, "KeelRtHeader size must be 16 on 64-bit");
_Static_assert(_Alignof(KeelRtHeader) == 8, "KeelRtHeader align must be 8");
_Static_assert(offsetof(KeelRtHeader, nursery_cur) == 0, "KeelRtHeader.nursery_cur @ 0");
_Static_assert(offsetof(KeelRtHeader, nursery_limit) == 8, "KeelRtHeader.nursery_limit @ 8");

_Static_assert(sizeof(KeelFrameHeader) == 32, "KeelFrameHeader size must be 32 on 64-bit");
_Static_assert(_Alignof(KeelFrameHeader) == 8, "KeelFrameHeader align must be 8");
_Static_assert(offsetof(KeelFrameHeader, pc) == 0, "KeelFrameHeader.pc @ 0");
_Static_assert(offsetof(KeelFrameHeader, slot_count) == 4, "KeelFrameHeader.slot_count @ 4");
_Static_assert(offsetof(KeelFrameHeader, slots) == 8, "KeelFrameHeader.slots @ 8");
_Static_assert(offsetof(KeelFrameHeader, result) == 16, "KeelFrameHeader.result @ 16");

_Static_assert(sizeof(KeelSpan) == 24, "KeelSpan size must be 24 on 64-bit");
_Static_assert(_Alignof(KeelSpan) == 8, "KeelSpan align must be 8");
_Static_assert(offsetof(KeelSpan, source) == 0, "KeelSpan.source @ 0");
_Static_assert(offsetof(KeelSpan, start) == 8, "KeelSpan.start @ 8");
_Static_assert(offsetof(KeelSpan, stop) == 12, "KeelSpan.stop @ 12");
_Static_assert(offsetof(KeelSpan, line) == 16, "KeelSpan.line @ 16");
_Static_assert(offsetof(KeelSpan, col) == 20, "KeelSpan.col @ 20");

_Static_assert(sizeof(KeelSchema) == 24, "KeelSchema size must be 24 on 64-bit");
_Static_assert(_Alignof(KeelSchema) == 8, "KeelSchema align must be 8");
_Static_assert(offsetof(KeelSchema, name) == 0, "KeelSchema.name @ 0");
_Static_assert(offsetof(KeelSchema, kind) == 8, "KeelSchema.kind @ 8");
_Static_assert(offsetof(KeelSchema, field_count) == 12, "KeelSchema.field_count @ 12");
_Static_assert(offsetof(KeelSchema, fields) == 16, "KeelSchema.fields @ 16");

_Static_assert(sizeof(KeelConstInit) == 16, "KeelConstInit size must be 16 on 64-bit");
_Static_assert(_Alignof(KeelConstInit) == 8, "KeelConstInit align must be 8");
_Static_assert(offsetof(KeelConstInit, name) == 0, "KeelConstInit.name @ 0");
_Static_assert(offsetof(KeelConstInit, fn_id) == 8, "KeelConstInit.fn_id @ 8");

_Static_assert(sizeof(KeelFnDesc) == 40, "KeelFnDesc size must be 40 on 64-bit");
_Static_assert(_Alignof(KeelFnDesc) == 8, "KeelFnDesc align must be 8");
_Static_assert(offsetof(KeelFnDesc, name) == 0, "KeelFnDesc.name @ 0");
_Static_assert(offsetof(KeelFnDesc, step) == 8, "KeelFnDesc.step @ 8");
_Static_assert(offsetof(KeelFnDesc, param_count) == 16, "KeelFnDesc.param_count @ 16");
_Static_assert(offsetof(KeelFnDesc, param_slots) == 24, "KeelFnDesc.param_slots @ 24");
_Static_assert(offsetof(KeelFnDesc, slot_count) == 32, "KeelFnDesc.slot_count @ 32");
_Static_assert(offsetof(KeelFnDesc, entry_pc) == 36, "KeelFnDesc.entry_pc @ 36");

_Static_assert(sizeof(KeelModule) == 64, "KeelModule size must be 64 on 64-bit");
_Static_assert(_Alignof(KeelModule) == 8, "KeelModule align must be 8");
_Static_assert(offsetof(KeelModule, abi_version) == 0, "KeelModule.abi_version @ 0");
_Static_assert(offsetof(KeelModule, span_count) == 4, "KeelModule.span_count @ 4");
_Static_assert(offsetof(KeelModule, spans) == 8, "KeelModule.spans @ 8");
_Static_assert(offsetof(KeelModule, schema_count) == 16, "KeelModule.schema_count @ 16");
_Static_assert(offsetof(KeelModule, schemas) == 24, "KeelModule.schemas @ 24");
_Static_assert(offsetof(KeelModule, const_count) == 32, "KeelModule.const_count @ 32");
_Static_assert(offsetof(KeelModule, consts) == 40, "KeelModule.consts @ 40");
_Static_assert(offsetof(KeelModule, fn_count) == 48, "KeelModule.fn_count @ 48");
_Static_assert(offsetof(KeelModule, fns) == 56, "KeelModule.fns @ 56");
#elif UINTPTR_MAX == UINT32_MAX
_Static_assert(sizeof(KeelRtHeader) == 8, "KeelRtHeader size must be 8 on 32-bit");
_Static_assert(_Alignof(KeelRtHeader) == 4, "KeelRtHeader align must be 4");
_Static_assert(offsetof(KeelRtHeader, nursery_cur) == 0, "KeelRtHeader.nursery_cur @ 0");
_Static_assert(offsetof(KeelRtHeader, nursery_limit) == 4, "KeelRtHeader.nursery_limit @ 4");
#endif

/* ============================================================================
 * 3. Typed Function-Pointer Linkage Locks (Exact C Prototype Verification)
 * ============================================================================ */

static int g_checks = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "ABI FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        exit(1); \
    } \
    g_checks++; \
} while (0)

#define CHECK_FN_PROTO(ret, params, fn) do { \
    ret (*volatile _fp) params = (fn); \
    CHECK(_fp != NULL, #fn " must be linked with exact prototype"); \
} while (0)

static void verify_public_prototypes_and_linkage(void) {
    CHECK_FN_PROTO(int, (const KeelModule *, int, char **), keel_rt_main);
    CHECK_FN_PROTO(int, (const KeelModule *, const char *, int32_t, int, char **), keel_rt_main_cli);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t), keel_rt_tick);
    CHECK_FN_PROTO(void, (KeelFrame *, const int32_t *, const int32_t *, int32_t), keel_rt_edge);
    CHECK_FN_PROTO(int32_t, (KeelFrame *, int32_t, const char *), keel_rt_tag_eq);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, int32_t), keel_rt_lit_str);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const uint8_t *, int32_t), keel_rt_lit_bytes);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_const_get);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, int32_t, int32_t), keel_rt_unary);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, int32_t, int32_t, int32_t, int32_t), keel_rt_binary);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t), keel_rt_int_op);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t), keel_rt_str_op);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const int32_t *, int32_t), keel_rt_tuple_make);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_tuple_get);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const int32_t *, int32_t), keel_rt_construct);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const char *, int32_t), keel_rt_field_get);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, const char *, int32_t), keel_rt_field_set);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const char *const *, const int32_t *, int32_t), keel_rt_copy);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const char *, const int32_t *, int32_t), keel_rt_variant);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const char *), keel_rt_tag_is);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_payload);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const int32_t *, int32_t), keel_rt_list_make);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const int32_t *, int32_t), keel_rt_list_make_typed);
    CHECK_FN_PROTO(void *, (KeelRt *, int32_t, int32_t), keel_rt_alloc_young_slow);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_index);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_collection_new);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t, int32_t), keel_rt_collection_op);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_builder_new);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_builder_freeze);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_slice_borrow);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t), keel_rt_slice_op);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_cell_new);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_cell_get);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_cell_set);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const int32_t *, int32_t), keel_rt_closure_make);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, const int32_t *, int32_t, int32_t, int32_t), keel_rt_call_direct);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const int32_t *, int32_t, int32_t, int32_t), keel_rt_call_indirect);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t), keel_rt_evidence_make);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t, int32_t), keel_rt_call_witness);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_defer_push);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_defer_run);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_recover_enter);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t), keel_rt_recover_exit);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_panic);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t), keel_rt_trace);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_ref_eq);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t), keel_rt_io_op);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t), keel_rt_atomic_op);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t, int32_t), keel_rt_mutex_op);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t, int32_t), keel_rt_channel_op);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, const char *, const int32_t *, int32_t, int32_t, int32_t), keel_rt_task_op);

    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t), keel_rt_async_spawn);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_async_await);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t), keel_rt_async_scope);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t, int32_t), keel_rt_par_map);
    CHECK_FN_PROTO(int32_t, (KeelRt *, KeelFrame *, int32_t, int32_t, int32_t, int32_t, int32_t), keel_rt_par_reduce);
}

/* ============================================================================
 * 4. Runtime ABI Version Mismatch Rejection
 * ============================================================================ */

static void verify_abi_version_rejection(void) {
    char *argv[] = { "test_abi_v05", NULL };
    CHECK(keel_rt_main(NULL, 1, argv) == 2, "NULL module must exit with code 2");

    KeelSpan sp0 = { "", 0, 0, 0, 0 };
    KeelModule mod_v0 = { 0, 1, &sp0, 0, NULL, 0, NULL, 0, NULL };
    CHECK(keel_rt_main(&mod_v0, 1, argv) == 2, "abi_version=0 must exit with code 2");

    KeelModule mod_v1 = { 1, 1, &sp0, 0, NULL, 0, NULL, 0, NULL };
    CHECK(keel_rt_main(&mod_v1, 1, argv) == 2, "abi_version=1 (ABI v1) must exit with code 2");

    KeelModule mod_v3 = { 3, 1, &sp0, 0, NULL, 0, NULL, 0, NULL };
    CHECK(keel_rt_main(&mod_v3, 1, argv) == 2, "abi_version=3 must exit with code 2");

    KeelModule mod_v999 = { 999, 1, &sp0, 0, NULL, 0, NULL, 0, NULL };
    CHECK(keel_rt_main_cli(&mod_v999, "main", KEEL_CLI_RET_UNIT, 1, argv) == 2,
          "abi_version=999 in keel_rt_main_cli must exit with code 2");
}

int main(void) {
    verify_public_prototypes_and_linkage();
    verify_abi_version_rejection();
    printf("test_abi_v05_c: %d checks passed\n", g_checks);
    return 0;
}
