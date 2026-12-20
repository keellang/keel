#ifndef KEEL_CABI_CHECK_H
#define KEEL_CABI_CHECK_H

#include <stddef.h>
#include <stdint.h>

#include "keel_rt.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Frozen freestanding strict-C11 ingress-validation perimeter for keel_cabi_v1.
 * Zero OS headers, zero malloc/free/abort, zero variadics, zero external calls.
 * Verified deductively via CompCert 3.17 Clight + VST 3.2beta (`proofs/cabi_check/`). */

#define KEEL_CABI_CHECK_MAX_SPANS   (16 * 1024 * 1024)
#define KEEL_CABI_CHECK_MAX_SCHEMAS (1024 * 1024)
#define KEEL_CABI_CHECK_MAX_CONSTS  (1024 * 1024)
#define KEEL_CABI_CHECK_MAX_FNS     (1024 * 1024)
#define KEEL_CABI_CHECK_MAX_SLOTS   (1024 * 1024)
#define KEEL_CABI_CHECK_MAX_FIELDS  65536

typedef enum KeelCabiModErr {
    KEEL_CABI_MOD_OK                   = 0,
    KEEL_CABI_MOD_ERR_NULL_MODULE      = 1,
    KEEL_CABI_MOD_ERR_ABI_MISMATCH     = 2,
    KEEL_CABI_MOD_ERR_SPAN_COUNT       = 3,
    KEEL_CABI_MOD_ERR_NULL_SPANS       = 4,
    KEEL_CABI_MOD_ERR_SCHEMA_COUNT     = 5,
    KEEL_CABI_MOD_ERR_NULL_SCHEMAS     = 6,
    KEEL_CABI_MOD_ERR_SCHEMA_NAME      = 7,
    KEEL_CABI_MOD_ERR_SCHEMA_KIND      = 8,
    KEEL_CABI_MOD_ERR_FIELD_COUNT      = 9,
    KEEL_CABI_MOD_ERR_NULL_FIELDS      = 10,
    KEEL_CABI_MOD_ERR_FIELD_NAME       = 11,
    KEEL_CABI_MOD_ERR_FN_COUNT         = 12,
    KEEL_CABI_MOD_ERR_NULL_FNS         = 13,
    KEEL_CABI_MOD_ERR_FN_OVERFLOW      = 14,
    KEEL_CABI_MOD_ERR_FN_DESC          = 15,
    KEEL_CABI_MOD_ERR_SLOT_COUNT       = 16,
    KEEL_CABI_MOD_ERR_PARAM_COUNT      = 17,
    KEEL_CABI_MOD_ERR_ENTRY_PC         = 18,
    KEEL_CABI_MOD_ERR_NULL_PARAM_SLOTS = 19,
    KEEL_CABI_MOD_ERR_PARAM_SLOT_RANGE = 20,
    KEEL_CABI_MOD_ERR_CONST_COUNT      = 21,
    KEEL_CABI_MOD_ERR_NULL_CONSTS      = 22,
    KEEL_CABI_MOD_ERR_CONST_NAME       = 23,
    KEEL_CABI_MOD_ERR_CONST_FN_ID      = 24,
    KEEL_CABI_MOD_ERR_CONST_PARAM      = 25
} KeelCabiModErr;

int32_t keel_cabi_check_rune(uint32_t r);
int32_t keel_cabi_check_flex_align8(size_t min_struct_size,
                                    size_t field_offset,
                                    size_t count,
                                    size_t elem_size,
                                    size_t extra_bytes,
                                    size_t *out_aligned);
int32_t keel_cabi_check_utf8(const uint8_t *data, size_t len);
int32_t keel_cabi_check_module(const KeelModule *mod, int32_t *out_err_code);

#ifdef __cplusplus
}
#endif

#endif /* KEEL_CABI_CHECK_H */
