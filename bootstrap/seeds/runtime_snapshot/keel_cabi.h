#ifndef KEEL_CABI_H
#define KEEL_CABI_H

#include <stddef.h>
#include <stdint.h>

#include "keel_rt.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Keel Core v0.5b Cross-Platform C ABI Runtime Contract (keel_cabi_v1)
 *
 * Design invariants:
 *   1. Fixed-width types only (LP64 and LLP64 identical layout).
 *   2. Zero structs passed or returned by value across the FFI boundary.
 *   3. Library-owned CRT heap allocation/free via keel_cabi_bytes_free().
 *   4. Opaque per-library handles with module provenance + magic validation.
 *   5. Synchronization contract:
 *      - Single KeelInstance* is NOT thread-safe; callers must externally
 *        synchronize calls, last_error reads, and destroy on the same handle.
 *      - Distinct KeelInstance* handles share zero mutable runtime state and
 *        ARE safe to invoke concurrently on separate OS threads.
 *      - KEEL_CABI_ERR_BUSY is a best-effort misuse detector for concurrent
 *        or reentrant calls, not a lock permitting concurrent destroy.
 *   6. OOM contract:
 *      - KEEL_CABI_ERR_OOM covers C ABI boundary allocations (instance handle,
 *        KeelCabiBytes return buffers, and last_error buffers). Internal Keel
 *        GC nursery/heap exhaustion currently aborts the host process.
 * ============================================================================ */

#ifndef KEEL_CABI_TYPES_DEFINED
#define KEEL_CABI_TYPES_DEFINED

#define KEEL_CABI_VERSION 1u

typedef enum KeelCabiStatus {
    KEEL_CABI_OK                = 0,
    KEEL_CABI_ERR_INVALID_ARG   = 1,
    KEEL_CABI_ERR_NOT_FOUND     = 2,
    KEEL_CABI_ERR_TYPE_MISMATCH = 3,
    KEEL_CABI_ERR_UTF8          = 4,
    KEEL_CABI_ERR_PANIC         = 5,
    KEEL_CABI_ERR_CTFE          = 6,
    KEEL_CABI_ERR_OOM           = 7,
    KEEL_CABI_ERR_ABI_MISMATCH  = 8,
    KEEL_CABI_ERR_BUSY          = 9,
    KEEL_CABI_ERR_RESULT        = 10
} KeelCabiStatus;

typedef struct KeelCabiBytes {
    uint8_t *data;
    uint64_t len;
} KeelCabiBytes;

#endif /* KEEL_CABI_TYPES_DEFINED */

typedef struct KeelInstance KeelInstance;

typedef enum KeelCabiArgKind {
    KEEL_CABI_ARG_BOOL   = 1,
    KEEL_CABI_ARG_INT    = 2,
    KEEL_CABI_ARG_FLOAT  = 3,
    KEEL_CABI_ARG_RUNE   = 4,
    KEEL_CABI_ARG_STRING = 5,
    KEEL_CABI_ARG_BYTES  = 6
} KeelCabiArgKind;

typedef enum KeelCabiRetKind {
    KEEL_CABI_RET_UNIT          = 0,
    KEEL_CABI_RET_BOOL          = 1,
    KEEL_CABI_RET_INT           = 2,
    KEEL_CABI_RET_FLOAT         = 3,
    KEEL_CABI_RET_RUNE          = 4,
    KEEL_CABI_RET_STRING        = 5,
    KEEL_CABI_RET_BYTES         = 6,
    KEEL_CABI_RET_RESULT_UNIT   = 7,
    KEEL_CABI_RET_RESULT_BOOL   = 8,
    KEEL_CABI_RET_RESULT_INT    = 9,
    KEEL_CABI_RET_RESULT_FLOAT  = 10,
    KEEL_CABI_RET_RESULT_RUNE   = 11,
    KEEL_CABI_RET_RESULT_STRING = 12,
    KEEL_CABI_RET_RESULT_BYTES  = 13
} KeelCabiRetKind;

typedef struct KeelCabiArg {
    int32_t kind;
    int32_t reserved;
    union {
        uint8_t b;
        int64_t i;
        double f;
        uint32_t r;
        struct {
            const void *ptr;
            uint64_t len;
        } buf;
    } v;
} KeelCabiArg;

uint32_t keel_cabi_abi_version(void);

int32_t keel_cabi_instance_create(const KeelModule *mod,
                                  KeelInstance **out_inst,
                                  KeelCabiBytes *out_err);

void keel_cabi_instance_destroy(const KeelModule *expected_mod, KeelInstance *inst);

int32_t keel_cabi_last_error(const KeelModule *expected_mod,
                             const KeelInstance *inst,
                             const char **out_ptr,
                             uint64_t *out_len);

void keel_cabi_last_error_clear(const KeelModule *expected_mod, KeelInstance *inst);

void keel_cabi_bytes_free(KeelCabiBytes *buf);

int32_t keel_cabi_call(const KeelModule *expected_mod,
                       KeelInstance *inst,
                       const char *ir_fn_name,
                       const KeelCabiArg *args,
                       int32_t argc,
                       int32_t ret_kind,
                       void *out_result);

#ifdef __cplusplus
}
#endif

#endif /* KEEL_CABI_H */
