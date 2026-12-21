#ifndef KEEL_RT_H
#define KEEL_RT_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Keel Core v0.3 Native/LLVM ABI Contract (Frozen for Stage 5)
 *
 * Shared by:
 *   - OCaml LLVM IR emitter (lib/llvm/)
 *   - C11 generational-GC native runtime (runtime/native/)
 * ============================================================================ */

#define KEEL_NATIVE_ABI_VERSION 2

/* Step return codes for compiled LLVM functions and runtime helpers. */
#define KEEL_OK             0 /* Instruction completed synchronously; fall through */
#define KEEL_STEP_DONE      0 /* Function returned normally (frame->result holds value) */
#define KEEL_STEP_SUSPENDED 1 /* Frame suspended (child call / async yield / channel / join) */
#define KEEL_STEP_PANICKED  2 /* Frame panicked (frame->failure / rt diagnostic active) */

/* Value tags for 16-byte KeelVal ({ i64 tag, i64 payload }). */
typedef enum KeelValTag {
    KEEL_VAL_UNIT  = 0,
    KEEL_VAL_BOOL  = 1, /* payload: 0 or 1 */
    KEEL_VAL_INT   = 2, /* payload: signed 64-bit integer */
    KEEL_VAL_FLOAT = 3, /* payload: IEEE 754 binary64 bit pattern */
    KEEL_VAL_RUNE  = 4, /* payload: Unicode scalar 0..0x10FFFF */
    KEEL_VAL_OBJ   = 5  /* payload: (int64_t)(uintptr_t)(KeelObjHdr *) */
} KeelValTag;

/* Layout kinds for Collection_new and Builder_new. */
typedef enum KeelLayoutKind {
    KEEL_LAYOUT_LIST         = 0,
    KEEL_LAYOUT_SET          = 1,
    KEEL_LAYOUT_MAP          = 2,
    KEEL_LAYOUT_MUT_LIST     = 3,
    KEEL_LAYOUT_MUT_SET      = 4,
    KEEL_LAYOUT_MUT_MAP      = 5,
    KEEL_LAYOUT_BYTES        = 6,
    KEEL_LAYOUT_RECORD       = 7,
    KEEL_LAYOUT_LIST_I64     = 8,
    KEEL_LAYOUT_LIST_F64     = 9,
    KEEL_LAYOUT_MUT_LIST_I64 = 10,
    KEEL_LAYOUT_MUT_LIST_F64 = 11
} KeelLayoutKind;

typedef enum KeelSchemaKind {
    KEEL_SCHEMA_RECORD = 0,
    KEEL_SCHEMA_CLASS  = 1,
    KEEL_SCHEMA_ENUM   = 2
} KeelSchemaKind;

/* 16-byte tagged value; LLVM type: %KeelVal = type { i64, i64 } */
typedef struct KeelVal {
    int64_t tag;
    int64_t payload;
} KeelVal;

typedef struct KeelRt KeelRt;
typedef struct KeelFrame KeelFrame;

/* Public prefix of KeelRt accessed directly by LLVM IR (ABI v2, ADR-0001 Option A).
 * LLVM type: %KeelRtHdr = type { ptr, ptr }
 *   field 0 (offset 0): nursery_cur   (uint8_t *)
 *   field 1 (offset 8 on 64-bit / 4 on 32-bit): nursery_limit (uint8_t *)
 * Invariant: nursery_base <= nursery_cur <= nursery_limit <= nursery_base + nursery_cap.
 * In slow/instrumented/worker modes nursery_limit == nursery_cur so inline bump checks
 * always trap to keel_rt_alloc_young_slow. */
typedef struct KeelRtHeader {
    uint8_t *nursery_cur;
    uint8_t *nursery_limit;
} KeelRtHeader;

/* Public prefix of KeelFrame accessed directly by LLVM IR.
 * LLVM type: %KeelFrame = type { i32, i32, ptr, %KeelVal }
 *   field 0 (offset  0): pc          (int32_t)
 *   field 1 (offset  4): slot_count  (int32_t)
 *   field 2 (offset  8): slots       (KeelVal *)
 *   field 3 (offset 16): result      (KeelVal)
 * Runtime-private fields follow in keel_rt_internal.h / keel_rt.c. */
typedef struct KeelFrameHeader {
    int32_t pc;
    int32_t slot_count;
    KeelVal *slots;
    KeelVal result;
} KeelFrameHeader;

typedef struct KeelSpan {
    const char *source;
    int32_t start;
    int32_t stop;
    int32_t line;
    int32_t col;
} KeelSpan;

typedef struct KeelSchema {
    const char *name;
    int32_t kind;
    int32_t field_count;
    const char *const *fields;
} KeelSchema;

typedef struct KeelConstInit {
    const char *name;
    int32_t fn_id;
} KeelConstInit;

typedef int32_t (*KeelStepFn)(KeelRt *rt, KeelFrame *frame);

typedef struct KeelFnDesc {
    const char *name;
    KeelStepFn step;
    int32_t param_count;
    const int32_t *param_slots;
    int32_t slot_count;
    int32_t entry_pc;
} KeelFnDesc;

typedef struct KeelModule {
    int32_t abi_version;
    int32_t span_count;
    const KeelSpan *spans;
    int32_t schema_count;
    const KeelSchema *schemas;
    int32_t const_count;
    const KeelConstInit *consts;
    int32_t fn_count;
    const KeelFnDesc *fns;
} KeelModule;

/* ============================================================================
 * Program entrypoint (called from LLVM-emitted @main)
 * Harness options are configured strictly via environment variables so user
 * CLI arguments (argv[1..argc-1]) never collide with runtime options:
 *   KEEL_RT_JSON=1              Emit canonical differential JSON on stdout
 *   KEEL_RT_ENTRY=<fn_name>     Override entry function (default: module entry)
 *   KEEL_RT_MAX_CALL_DEPTH=<N>  Override non-CTFE call depth limit (default: 512)
 *   KEEL_RT_GC_STATS=1          Emit generational GC counters on stderr
 *   KEEL_RT_BACKTRACE=0|1       Enable/disable panic call-stack traces (default: 1)
 *   KEEL_RT_PROFILE=<path|-|fd:N> Write runtime profile (Chrome Trace / folded / summary);
 *                               use a file path, fd:N (POSIX, N>=3), or KEEL_RT_JSON=1 for
 *                               strict stream isolation from program stderr/panics
 *   KEEL_RT_PROFILE_FORMAT=...  chrome | folded | summary (default: inferred from path)
 *   KEEL_RT_PROFILE_METRIC=...  time | alloc_bytes | alloc_objs (folded weight, default: time)
 *   KEEL_RT_PROFILE_MAX_EVENTS  Max Chrome Trace events (default: 100000)
 * ============================================================================ */
#define KEEL_CLI_RET_EVAL   0
#define KEEL_CLI_RET_UNIT   1
#define KEEL_CLI_RET_INT    2
#define KEEL_CLI_RET_RESULT 3
#define KEEL_CLI_RET_MASK   0xFF
#define KEEL_CLI_FLAG_ACCEPTS_ARGS 0x100

int keel_rt_main(const KeelModule *mod, int argc, char **argv);
int keel_rt_main_cli(const KeelModule *mod, const char *default_entry, int32_t cli_ret_kind,
                     int argc, char **argv);

/* ============================================================================
 * Frame & CFG helpers called by compiled LLVM IR
 * ============================================================================ */
int32_t keel_rt_tick(KeelRt *rt, KeelFrame *frame, int32_t span_id);
void    keel_rt_edge(KeelFrame *frame, const int32_t *dst_slots, const int32_t *src_slots, int32_t count);
int32_t keel_rt_tag_eq(KeelFrame *frame, int32_t slot, const char *tag);

/* ============================================================================
 * IR opcode helpers (every int32_t return is KEEL_OK / SUSPENDED / PANICKED)
 * ============================================================================ */
int32_t keel_rt_lit_str(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *data, int32_t len);
int32_t keel_rt_lit_bytes(KeelRt *rt, KeelFrame *frame, int32_t dst, const uint8_t *data, int32_t len);
int32_t keel_rt_const_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t const_idx, int32_t span_id, int32_t next_pc);

int32_t keel_rt_unary(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, int32_t arg0, int32_t span_id);
int32_t keel_rt_binary(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, int32_t arg0, int32_t arg1, int32_t span_id, int32_t next_pc);
int32_t keel_rt_int_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id);
int32_t keel_rt_str_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id);

int32_t keel_rt_tuple_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const int32_t *args, int32_t argc);
int32_t keel_rt_tuple_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, int32_t index);
int32_t keel_rt_construct(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t schema_id, const int32_t *args, int32_t argc);
int32_t keel_rt_field_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, const char *field_name, int32_t span_id);
int32_t keel_rt_field_set(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot, int32_t val_slot, const char *field_name, int32_t span_id);
int32_t keel_rt_copy(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot, const char *const *field_names, const int32_t *val_slots, int32_t count);

int32_t keel_rt_variant(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *owner, const char *tag, const int32_t *args, int32_t argc);
int32_t keel_rt_tag_is(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, const char *tag);
int32_t keel_rt_payload(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, int32_t index);

int32_t keel_rt_list_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const int32_t *args, int32_t argc);
int32_t keel_rt_list_make_typed(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind, const int32_t *args, int32_t argc);
void * keel_rt_alloc_young_slow(KeelRt *rt, int32_t kind, int32_t size);
int32_t keel_rt_index(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot, int32_t idx_slot, int32_t span_id);
int32_t keel_rt_collection_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind);
int32_t keel_rt_collection_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);

int32_t keel_rt_builder_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind, int32_t has_base, int32_t base_slot);
int32_t keel_rt_builder_freeze(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t builder_slot);
int32_t keel_rt_slice_borrow(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot, int32_t range_slot, int32_t span_id);
int32_t keel_rt_slice_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id);

int32_t keel_rt_cell_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t val_slot);
int32_t keel_rt_cell_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cell_slot);
int32_t keel_rt_cell_set(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cell_slot, int32_t val_slot);

int32_t keel_rt_closure_make(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t fn_id, const int32_t *args, int32_t argc);
int32_t keel_rt_call_direct(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t fn_id, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);
int32_t keel_rt_call_indirect(KeelRt *rt, KeelFrame *frame, int32_t dst, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);
int32_t keel_rt_evidence_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *owner, const int32_t *args, int32_t argc);
int32_t keel_rt_call_witness(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *method_name, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);

int32_t keel_rt_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot);
int32_t keel_rt_defer_run(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t span_id, int32_t next_pc);
int32_t keel_rt_recover_enter(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t handler_pc, int32_t handler_slot);
int32_t keel_rt_recover_exit(KeelRt *rt, KeelFrame *frame, int32_t dst);
int32_t keel_rt_panic(KeelRt *rt, KeelFrame *frame, int32_t msg_slot, int32_t span_id);
int32_t keel_rt_trace(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t msg_slot);
int32_t keel_rt_ref_eq(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t a_slot, int32_t b_slot);

int32_t keel_rt_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id);
int32_t keel_rt_async_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);
int32_t keel_rt_atomic_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id);
int32_t keel_rt_mutex_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);
int32_t keel_rt_channel_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);
int32_t keel_rt_task_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc);

int32_t keel_rt_async_spawn(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot, int32_t span_id);
int32_t keel_rt_async_await(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t val_slot, int32_t span_id, int32_t next_pc);
int32_t keel_rt_async_scope(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot, int32_t span_id, int32_t next_pc);
int32_t keel_rt_par_map(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t list_slot, int32_t cb_slot, int32_t span_id, int32_t next_pc);
int32_t keel_rt_par_reduce(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t list_slot, int32_t cb_slot, int32_t span_id, int32_t next_pc);

#ifdef __cplusplus
}
#endif

#endif /* KEEL_RT_H */
