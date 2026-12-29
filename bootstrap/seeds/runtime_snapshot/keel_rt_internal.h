#ifndef KEEL_RT_INTERNAL_H
#define KEEL_RT_INTERNAL_H

#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include "keel_rt.h"
#include "keel_gc_core.h"

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && !defined(__clang__) && !defined(__GNUC__)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif

/* ============================================================================
 * GC Object Header & Flags
 * ============================================================================ */

typedef enum KeelObjKind {
    KEEL_OBJ_STRING       = 1,
    KEEL_OBJ_BYTE_BUF     = 2,
    KEEL_OBJ_BYTES        = 3,
    KEEL_OBJ_SLICE        = 4,
    KEEL_OBJ_BYTE_BUILDER = 5,
    KEEL_OBJ_RANGE        = 6,
    KEEL_OBJ_RAW_BUF      = 7,
    KEEL_OBJ_VAL_ARRAY    = 8,
    KEEL_OBJ_FAILURE      = 9,
    KEEL_OBJ_TUPLE        = 10,
    KEEL_OBJ_VARIANT      = 11,
    KEEL_OBJ_RECORD       = 12,
    KEEL_OBJ_CLASS        = 13,
    KEEL_OBJ_LIST         = 14,
    KEEL_OBJ_TABLE_ENTRY  = 15, /* reserved (legacy linked-entry kind) */
    KEEL_OBJ_TABLE        = 16,
    KEEL_OBJ_MUTABLE      = 17,
    KEEL_OBJ_BUILDER      = 18,
    KEEL_OBJ_CELL         = 19,
    KEEL_OBJ_CLOSURE      = 20,
    KEEL_OBJ_EVIDENCE     = 21,
    KEEL_OBJ_ATOMIC       = 22,
    KEEL_OBJ_MUTEX        = 23,
    KEEL_OBJ_GUARD        = 24,
    KEEL_OBJ_CHANNEL      = 25,
    KEEL_OBJ_SCOPE        = 26,
    KEEL_OBJ_TASK         = 27,
    KEEL_OBJ_HASH_STATE   = 28,
    KEEL_OBJ_SIMD         = 29,
    KEEL_OBJ_I64_ARRAY    = 30,
    KEEL_OBJ_F64_ARRAY    = 31
} KeelObjKind;

typedef enum KeelListElemKind {
    KEEL_LIST_ELEM_VAL = 0,
    KEEL_LIST_ELEM_I64 = 1,
    KEEL_LIST_ELEM_F64 = 2
} KeelListElemKind;

typedef enum KeelSimdKind {
    KEEL_SIMD_U8X16 = 0,
    KEEL_SIMD_I32X4 = 1,
    KEEL_SIMD_I64X2 = 2,
    KEEL_SIMD_F64X2 = 3
} KeelSimdKind;

enum {
    KEEL_GC_OLD        = KEEL_GC_CORE_OLD,
    KEEL_GC_MARKED     = KEEL_GC_CORE_MARKED,
    KEEL_GC_REMEMBERED = KEEL_GC_CORE_REMEMBERED,
    KEEL_GC_FORWARDED  = KEEL_GC_CORE_FORWARDED
};

/* Share the actual C type so the collector can update header links in place. */
typedef KeelGcCoreHdr KeelObjHdr;

_Static_assert(sizeof(KeelObjHdr) == sizeof(KeelGcCoreHdr), "GC core header size");
#define KEEL_HDR_OFFSET(field, offset) \
    _Static_assert(offsetof(KeelObjHdr, field) == offsetof(KeelGcCoreHdr, field) && \
                   offsetof(KeelObjHdr, field) == (offset), "GC header offset: " #field)
KEEL_HDR_OFFSET(kind, 0);
KEEL_HDR_OFFSET(flags, 1);
KEEL_HDR_OFFSET(reserved, 2);
KEEL_HDR_OFFSET(reserved2, 4);
KEEL_HDR_OFFSET(obj_size, 8);
#if UINTPTR_MAX == UINT64_MAX
KEEL_HDR_OFFSET(gc_next, 16);
_Static_assert(sizeof(KeelObjHdr) == 24, "KeelObjHdr must be 24 bytes on 64-bit targets");
#elif UINTPTR_MAX == UINT32_MAX
KEEL_HDR_OFFSET(gc_next, 12);
_Static_assert(sizeof(KeelObjHdr) == 16, "KeelObjHdr must be 16 bytes on 32-bit targets");
#else
#error "Unsupported pointer width for KeelObjHdr"
#endif
#undef KEEL_HDR_OFFSET
_Static_assert(sizeof(KeelObjHdr) % 8 == 0, "KeelObjHdr size must be 8-byte aligned");
_Static_assert(sizeof(KeelVal) == 16, "KeelVal must be 16 bytes");
_Static_assert(offsetof(KeelFrameHeader, pc) == 0 &&
               offsetof(KeelFrameHeader, slot_count) == 4 &&
               offsetof(KeelFrameHeader, slots) == 8 &&
               offsetof(KeelFrameHeader, result) == 16,
               "KeelFrameHeader layout must match %KeelFrame across 32-bit and 64-bit targets");
_Static_assert(_Alignof(KeelObjHdr) <= 8 && _Alignof(KeelVal) <= 8 && _Alignof(KeelSpan) <= 8,
               "GC objects must be at most 8-byte aligned for align8 nursery bump");

static inline bool keel_gc_checked_align8(size_t size, size_t *out) {
    return keel_gc_core_checked_align8(size, out) != 0;
}

static inline bool keel_flex_checked_size(size_t min_struct_size, size_t field_offset,
                                          size_t count, size_t elem_size, size_t extra_bytes,
                                          size_t *out) {
    if (elem_size != 0 && count > (SIZE_MAX - field_offset) / elem_size) return false;
    size_t body = count * elem_size;
    if (field_offset > SIZE_MAX - body) return false;
    size_t sz = field_offset + body;
    if (extra_bytes > SIZE_MAX - sz) return false;
    sz += extra_bytes;
    *out = sz < min_struct_size ? min_struct_size : sz;
    return true;
}

static inline size_t keel_flex_alloc_size(size_t min_struct_size, size_t field_offset,
                                          size_t count, size_t elem_size, size_t extra_bytes) {
    size_t sz = 0;
    if (!keel_flex_checked_size(min_struct_size, field_offset, count, elem_size, extra_bytes, &sz)) {
        abort();
    }
    return sz;
}

static inline int64_t keel_atomic_load_i64(const int64_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (int64_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
#else
#error "keel_atomic_load_i64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline void keel_atomic_store_i64(int64_t *p, int64_t v) {
#if defined(__clang__) || defined(__GNUC__)
    __atomic_store_n(p, v, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    InterlockedExchange64((volatile LONG64 *)p, (LONG64)v);
#else
#error "keel_atomic_store_i64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline bool keel_atomic_cas_i64(int64_t *p, int64_t *expected, int64_t desired) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_compare_exchange_n(p, expected, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    int64_t actual = (int64_t)InterlockedCompareExchange64((volatile LONG64 *)p, (LONG64)desired, (LONG64)*expected);
    bool exchanged = actual == *expected;
    *expected = actual;
    return exchanged;
#else
#error "keel_atomic_cas_i64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uintptr_t keel_atomic_load_ptr(const uintptr_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    return (uintptr_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
#elif defined(_WIN32)
    return (uintptr_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
#else
#error "keel_atomic_load_ptr requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline void keel_atomic_store_ptr(uintptr_t *p, uintptr_t v) {
#if defined(__clang__) || defined(__GNUC__)
    __atomic_store_n(p, v, __ATOMIC_SEQ_CST);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    InterlockedExchange64((volatile LONG64 *)p, (LONG64)v);
#elif defined(_WIN32)
    InterlockedExchange((volatile LONG *)p, (LONG)v);
#else
#error "keel_atomic_store_ptr requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint32_t keel_atomic_load_u32(const uint32_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint32_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
#else
#error "keel_atomic_load_u32 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline void keel_atomic_store_u32(uint32_t *p, uint32_t v) {
#if defined(__clang__) || defined(__GNUC__)
    __atomic_store_n(p, v, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    InterlockedExchange((volatile LONG *)p, (LONG)v);
#else
#error "keel_atomic_store_u32 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline bool keel_atomic_cas_u32(uint32_t *p, uint32_t *expected, uint32_t desired) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_compare_exchange_n(p, expected, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    uint32_t actual = (uint32_t)InterlockedCompareExchange((volatile LONG *)p, (LONG)desired, (LONG)*expected);
    bool exchanged = actual == *expected;
    *expected = actual;
    return exchanged;
#else
#error "keel_atomic_cas_u32 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint32_t keel_atomic_fetch_add_u32(uint32_t *p, uint32_t d) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_fetch_add(p, d, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint32_t)InterlockedExchangeAdd((volatile LONG *)p, (LONG)d);
#else
#error "keel_atomic_fetch_add_u32 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint32_t keel_atomic_fetch_sub_u32(uint32_t *p, uint32_t d) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_fetch_sub(p, d, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint32_t)InterlockedExchangeAdd((volatile LONG *)p, (LONG)(0u - d));
#else
#error "keel_atomic_fetch_sub_u32 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint64_t keel_atomic_load_u64(const uint64_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint64_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
#else
#error "keel_atomic_load_u64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline void keel_atomic_store_u64(uint64_t *p, uint64_t v) {
#if defined(__clang__) || defined(__GNUC__)
    __atomic_store_n(p, v, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    InterlockedExchange64((volatile LONG64 *)p, (LONG64)v);
#else
#error "keel_atomic_store_u64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint64_t keel_atomic_fetch_add_u64(uint64_t *p, uint64_t d) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_fetch_add(p, d, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint64_t)InterlockedExchangeAdd64((volatile LONG64 *)p, (LONG64)d);
#else
#error "keel_atomic_fetch_add_u64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline uint64_t keel_atomic_fetch_sub_u64(uint64_t *p, uint64_t d) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_fetch_sub(p, d, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    return (uint64_t)InterlockedExchangeAdd64((volatile LONG64 *)p, (LONG64)(0ULL - d));
#else
#error "keel_atomic_fetch_sub_u64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline bool keel_atomic_cas_u64(uint64_t *p, uint64_t *expected, uint64_t desired) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_compare_exchange_n(p, expected, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
#elif defined(_WIN32)
    uint64_t actual = (uint64_t)InterlockedCompareExchange64((volatile LONG64 *)p, (LONG64)desired, (LONG64)*expected);
    bool exchanged = actual == *expected;
    *expected = actual;
    return exchanged;
#else
#error "keel_atomic_cas_u64 requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline bool keel_atomic_cas_size(size_t *p, size_t *expected, size_t desired) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_compare_exchange_n(p, expected, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    size_t actual = (size_t)InterlockedCompareExchange64((volatile LONG64 *)p, (LONG64)desired, (LONG64)*expected);
    bool exchanged = actual == *expected;
    *expected = actual;
    return exchanged;
#elif defined(_WIN32)
    size_t actual = (size_t)InterlockedCompareExchange((volatile LONG *)p, (LONG)desired, (LONG)*expected);
    bool exchanged = actual == *expected;
    *expected = actual;
    return exchanged;
#else
#error "keel_atomic_cas_size requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

static inline size_t keel_atomic_load_size(const size_t *p) {
#if defined(__clang__) || defined(__GNUC__)
    return __atomic_load_n(p, __ATOMIC_SEQ_CST);
#elif defined(_WIN32) && UINTPTR_MAX == UINT64_MAX
    return (size_t)InterlockedCompareExchange64((volatile LONG64 *)p, 0, 0);
#elif defined(_WIN32)
    return (size_t)InterlockedCompareExchange((volatile LONG *)p, 0, 0);
#else
#error "keel_atomic_load_size requires GCC/Clang __atomic builtins or MSVC Interlocked intrinsics"
#endif
}

/* ============================================================================
 * Value Constructors & Predicates
 * ============================================================================ */

static inline KeelVal keel_val_unit(void) {
    KeelVal v;
    v.tag = KEEL_VAL_UNIT;
    v.payload = 0;
    return v;
}

static inline KeelVal keel_val_bool(bool b) {
    KeelVal v;
    v.tag = KEEL_VAL_BOOL;
    v.payload = b ? 1 : 0;
    return v;
}

static inline KeelVal keel_val_int(int64_t n) {
    KeelVal v;
    v.tag = KEEL_VAL_INT;
    v.payload = n;
    return v;
}

static inline KeelVal keel_val_float(double d) {
    KeelVal v;
    v.tag = KEEL_VAL_FLOAT;
    v.payload = 0;
    memcpy(&v.payload, &d, sizeof(double));
    return v;
}

static inline KeelVal keel_val_float_bits(uint64_t bits) {
    KeelVal v;
    v.tag = KEEL_VAL_FLOAT;
    v.payload = (int64_t)bits;
    return v;
}

static inline double keel_val_as_float(KeelVal v) {
    double d = 0.0;
    memcpy(&d, &v.payload, sizeof(double));
    return d;
}

static inline KeelVal keel_val_rune(int64_t r) {
    KeelVal v;
    v.tag = KEEL_VAL_RUNE;
    v.payload = r;
    return v;
}

static inline KeelVal keel_val_obj(KeelObjHdr *obj) {
    KeelVal v;
    v.tag = KEEL_VAL_OBJ;
    v.payload = (int64_t)(uintptr_t)obj;
    return v;
}

static inline KeelObjHdr *keel_val_as_obj(KeelVal v) {
    if (v.tag != KEEL_VAL_OBJ || v.payload == 0) return NULL;
    return (KeelObjHdr *)(uintptr_t)v.payload;
}

/* ============================================================================
 * GC Heap Object Structs
 * ============================================================================ */

typedef struct KeelObjString {
    KeelObjHdr hdr;
    size_t len;
    char data[]; /* flexible: len + 1 bytes, null-terminated */
} KeelObjString;

typedef struct KeelObjByteBuf {
    KeelObjHdr hdr;
    size_t cap;
    uint8_t data[]; /* flexible: cap bytes */
} KeelObjByteBuf;

typedef struct KeelObjBytes {
    KeelObjHdr hdr;
    KeelObjByteBuf *buf;
    size_t start;
    size_t len;
} KeelObjBytes;

typedef struct KeelObjSlice {
    KeelObjHdr hdr;
    KeelObjByteBuf *buf;
    size_t start;
    size_t len;
} KeelObjSlice;

_Static_assert(offsetof(KeelObjSlice, buf) == sizeof(KeelObjHdr) + offsetof(KeelGcCoreFatHandle, base_obj) &&
               offsetof(KeelObjSlice, start) == sizeof(KeelObjHdr) + offsetof(KeelGcCoreFatHandle, offset) &&
               offsetof(KeelObjSlice, len) == sizeof(KeelObjHdr) + offsetof(KeelGcCoreFatHandle, len) &&
               sizeof(KeelObjSlice) == sizeof(KeelObjHdr) + sizeof(KeelGcCoreFatHandle),
               "Slice payload must match GC core fat handle");

typedef struct KeelObjByteBuilder {
    KeelObjHdr hdr;
    KeelObjByteBuf *buf;
    size_t used;
} KeelObjByteBuilder;

typedef struct KeelObjRange {
    KeelObjHdr hdr;
    int64_t start;
    int64_t stop;
    uint8_t inclusive;
} KeelObjRange;

typedef struct KeelObjSimd {
    KeelObjHdr hdr;
    uint8_t simd_kind;
    uint64_t lo;
    uint64_t hi;
} KeelObjSimd;

_Static_assert(_Alignof(KeelObjSimd) <= 8, "KeelObjSimd alignment must be at most 8 bytes");

typedef struct KeelObjRawBuf {
    KeelObjHdr hdr;
    size_t byte_len;
    uint8_t data[]; /* flexible: byte_len bytes */
} KeelObjRawBuf;

_Static_assert(offsetof(KeelObjRawBuf, data) % _Alignof(KeelSpan) == 0,
               "KeelObjRawBuf.data must be aligned for KeelSpan");

typedef struct KeelObjValArray {
    KeelObjHdr hdr;
    size_t cap;
    KeelVal items[]; /* flexible: cap elements */
} KeelObjValArray;

typedef struct KeelObjI64Array {
    KeelObjHdr hdr;
    size_t cap;
    int64_t items[]; /* flexible: cap elements, 8 bytes/elem, zero GC pointers */
} KeelObjI64Array;

typedef struct KeelObjF64Array {
    KeelObjHdr hdr;
    size_t cap;
    uint64_t items[]; /* flexible: cap elements, IEEE-754 binary64 bits, zero GC pointers */
} KeelObjF64Array;

typedef struct KeelBtFrame {
    const char *fn_name; /* Static pointer into KeelModule->fns[i].name (non-GC) */
    KeelSpan at;         /* Call site or panic site span (at.source is static, non-GC) */
} KeelBtFrame;

#define KEEL_BT_HEAD       64u
#define KEEL_BT_TAIL       16u
#define KEEL_BT_MAX        (KEEL_BT_HEAD + KEEL_BT_TAIL)
#define KEEL_BT_WALK_LIMIT 1024u

_Static_assert(offsetof(KeelObjRawBuf, data) % _Alignof(KeelBtFrame) == 0,
               "KeelObjRawBuf.data must be aligned for KeelBtFrame");

typedef struct KeelObjFailure {
    KeelObjHdr hdr;
    KeelObjString *primary;
    KeelSpan at;
    size_t sup_len;
    KeelObjValArray *sup_msgs;  /* elements are KEEL_OBJ_STRING */
    KeelObjRawBuf *sup_spans;   /* array of KeelSpan */
    KeelObjRawBuf *bt_frames;   /* array of KeelBtFrame (or NULL if empty) */
    uint32_t bt_len;            /* number of KeelBtFrame entries stored in bt_frames */
    uint32_t bt_omitted;        /* > 0 if middle frames were omitted */
} KeelObjFailure;

typedef struct KeelObjTuple {
    KeelObjHdr hdr;
    size_t len;
    KeelVal items[];
} KeelObjTuple;

typedef struct KeelObjVariant {
    KeelObjHdr hdr;
    const char *owner;
    const char *tag;
    size_t len;
    KeelVal items[];
} KeelObjVariant;

typedef struct KeelObjRecord {
    KeelObjHdr hdr;
    int32_t schema_id;
    size_t len;
    KeelVal fields[];
} KeelObjRecord;

typedef struct KeelObjClass {
    KeelObjHdr hdr;
    int32_t schema_id;
    size_t len;
    KeelVal fields[];
} KeelObjClass;

typedef struct KeelObjList {
    KeelObjHdr hdr;
    size_t len;
    KeelObjHdr *arr; /* NULL, KEEL_OBJ_VAL_ARRAY, KEEL_OBJ_I64_ARRAY, or KEEL_OBJ_F64_ARRAY */
    uint8_t elem_kind; /* KeelListElemKind */
} KeelObjList;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(offsetof(KeelObjTuple, items) == 32, "KeelObjTuple.items @ 32 (64-bit)");
_Static_assert(offsetof(KeelObjVariant, items) == 48, "KeelObjVariant.items @ 48 (64-bit)");
_Static_assert(offsetof(KeelObjRecord, fields) == 40, "KeelObjRecord.fields @ 40 (64-bit)");
_Static_assert(offsetof(KeelObjI64Array, items) == 32, "KeelObjI64Array.items @ 32 (64-bit)");
_Static_assert(offsetof(KeelObjF64Array, items) == 32, "KeelObjF64Array.items @ 32 (64-bit)");
#elif UINTPTR_MAX == UINT32_MAX
_Static_assert(offsetof(KeelObjTuple, items) == 24, "KeelObjTuple.items @ 24 (32-bit)");
_Static_assert(offsetof(KeelObjVariant, items) == 32, "KeelObjVariant.items @ 32 (32-bit)");
_Static_assert(offsetof(KeelObjRecord, fields) == 24, "KeelObjRecord.fields @ 24 (32-bit)");
_Static_assert(offsetof(KeelObjI64Array, items) == 24, "KeelObjI64Array.items @ 24 (32-bit)");
_Static_assert(offsetof(KeelObjF64Array, items) == 24, "KeelObjF64Array.items @ 24 (32-bit)");
#endif

static inline size_t keel_list_arr_cap(const KeelObjList *l) {
    if (!l || !l->arr) return 0;
    if (l->arr->kind == KEEL_OBJ_I64_ARRAY) return ((const KeelObjI64Array *)l->arr)->cap;
    if (l->arr->kind == KEEL_OBJ_F64_ARRAY) return ((const KeelObjF64Array *)l->arr)->cap;
    return ((const KeelObjValArray *)l->arr)->cap;
}

static inline KeelVal keel_list_get(const KeelObjList *l, size_t idx) {
    if (l->arr->kind == KEEL_OBJ_I64_ARRAY) {
        return keel_val_int(((const KeelObjI64Array *)l->arr)->items[idx]);
    }
    if (l->arr->kind == KEEL_OBJ_F64_ARRAY) {
        return keel_val_float_bits(((const KeelObjF64Array *)l->arr)->items[idx]);
    }
    return ((const KeelObjValArray *)l->arr)->items[idx];
}

#define KEEL_TABLE_EMPTY_IDX    UINT32_MAX
#define KEEL_TABLE_CTRL_EMPTY   0x00u
#define KEEL_TABLE_CTRL_TOMB    0x01u
#define KEEL_TABLE_CTRL_FULL    0x80u

#define KEEL_TABLE_SHARED_META  0x01u
#define KEEL_TABLE_SHARED_KEYS  0x02u
#define KEEL_TABLE_SHARED_ITEMS 0x04u
#define KEEL_TABLE_SHARED_ALL   (KEEL_TABLE_SHARED_META | KEEL_TABLE_SHARED_KEYS | KEEL_TABLE_SHARED_ITEMS)

typedef struct KeelTableSlotMeta {
    int64_t hash;
    uint32_t ord_prev;
    uint32_t ord_next;
} KeelTableSlotMeta;

_Static_assert(sizeof(KeelTableSlotMeta) == 16 &&
               offsetof(KeelTableSlotMeta, hash) == 0 &&
               offsetof(KeelTableSlotMeta, ord_prev) == 8 &&
               offsetof(KeelTableSlotMeta, ord_next) == 12,
               "KeelTableSlotMeta must be 16 bytes");

typedef struct KeelObjTable {
    KeelObjHdr hdr;
    uint8_t is_map;
    uint8_t shared;        /* Bitmask: SHARED_META | SHARED_KEYS | SHARED_ITEMS */
    uint8_t key_kind;      /* KEEL_LIST_ELEM_VAL (0) or KEEL_LIST_ELEM_I64 (1) */
    uint8_t item_kind;     /* KEEL_LIST_ELEM_VAL (0) or KEEL_LIST_ELEM_I64 (1) */
    uint32_t bcap;         /* Hash bucket count: 0 or power of 2 >= 8 */
    uint32_t bused;        /* Occupied + tombstone buckets (strictly < bcap when bcap > 0) */
    uint32_t ecap;         /* Entry array capacity (0 when empty; >= 6 once allocated) */
    uint32_t eused;        /* High-water mark of dense entry slots [0, eused) */
    uint32_t free_head;    /* Head of intrusive free-entry list via slot_meta.ord_next, or EMPTY_IDX */
    uint32_t ord_head;     /* Insertion-order head entry index, or EMPTY_IDX */
    uint32_t ord_tail;     /* Insertion-order tail entry index, or EMPTY_IDX */
    uint32_t len;          /* Live entry count */
    KeelObjRawBuf *meta;   /* Packed: slot_meta[ecap](16B), bslots[bcap](4B), ctrls[bcap](1B) */
    KeelObjHdr *keys;      /* NULL, KEEL_OBJ_VAL_ARRAY, or KEEL_OBJ_I64_ARRAY (cap == ecap) */
    KeelObjHdr *items;     /* NULL (Set or empty), KEEL_OBJ_VAL_ARRAY, or KEEL_OBJ_I64_ARRAY (cap == ecap) */
} KeelObjTable;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(offsetof(KeelObjTable, is_map) == 24 &&
               offsetof(KeelObjTable, shared) == 25 &&
               offsetof(KeelObjTable, key_kind) == 26 &&
               offsetof(KeelObjTable, item_kind) == 27 &&
               offsetof(KeelObjTable, bcap) == 28 &&
               offsetof(KeelObjTable, bused) == 32 &&
               offsetof(KeelObjTable, ecap) == 36 &&
               offsetof(KeelObjTable, eused) == 40 &&
               offsetof(KeelObjTable, free_head) == 44 &&
               offsetof(KeelObjTable, ord_head) == 48 &&
               offsetof(KeelObjTable, ord_tail) == 52 &&
               offsetof(KeelObjTable, len) == 56 &&
               offsetof(KeelObjTable, meta) == 64 &&
               offsetof(KeelObjTable, keys) == 72 &&
               offsetof(KeelObjTable, items) == 80 &&
               sizeof(KeelObjTable) == 88,
               "KeelObjTable compact indexed layout (64-bit)");
_Static_assert(offsetof(KeelObjRawBuf, data) == 32, "KeelObjRawBuf.data @ 32 (64-bit)");
_Static_assert(offsetof(KeelObjValArray, items) == 32, "KeelObjValArray.items @ 32 (64-bit)");
#elif UINTPTR_MAX == UINT32_MAX
_Static_assert(offsetof(KeelObjTable, is_map) == 16 &&
               offsetof(KeelObjTable, shared) == 17 &&
               offsetof(KeelObjTable, key_kind) == 18 &&
               offsetof(KeelObjTable, item_kind) == 19 &&
               offsetof(KeelObjTable, bcap) == 20 &&
               offsetof(KeelObjTable, bused) == 24 &&
               offsetof(KeelObjTable, ecap) == 28 &&
               offsetof(KeelObjTable, eused) == 32 &&
               offsetof(KeelObjTable, free_head) == 36 &&
               offsetof(KeelObjTable, ord_head) == 40 &&
               offsetof(KeelObjTable, ord_tail) == 44 &&
               offsetof(KeelObjTable, len) == 48 &&
               offsetof(KeelObjTable, meta) == 52 &&
               offsetof(KeelObjTable, keys) == 56 &&
               offsetof(KeelObjTable, items) == 60 &&
               sizeof(KeelObjTable) == 64,
               "KeelObjTable compact indexed layout (32-bit)");
_Static_assert(offsetof(KeelObjRawBuf, data) == 20, "KeelObjRawBuf.data @ 20 (32-bit)");
_Static_assert(offsetof(KeelObjValArray, items) == 24, "KeelObjValArray.items @ 24 (32-bit)");
#endif

static inline size_t keel_table_meta_bytes(uint32_t ecap, uint32_t bcap) {
    return (size_t)ecap * 16u + (size_t)bcap * 5u;
}

static inline uint32_t *keel_table_bslots(const KeelObjTable *t) {
    return (uint32_t *)(void *)(t->meta->data + (size_t)t->ecap * 16u);
}

static inline uint8_t *keel_table_ctrls(const KeelObjTable *t) {
    return t->meta->data + (size_t)t->ecap * 16u + (size_t)t->bcap * 4u;
}

static inline int64_t keel_table_hash_get(const KeelObjTable *t, uint32_t slot) {
    int64_t h = 0;
    memcpy(&h, t->meta->data + (size_t)slot * 16u, sizeof(int64_t));
    return h;
}

static inline void keel_table_hash_set(const KeelObjTable *t, uint32_t slot, int64_t h) {
    memcpy(t->meta->data + (size_t)slot * 16u, &h, sizeof(int64_t));
}

static inline uint32_t keel_table_ord_prev_get(const KeelObjTable *t, uint32_t slot) {
    return *(const uint32_t *)(const void *)(t->meta->data + (size_t)slot * 16u + 8u);
}

static inline void keel_table_ord_prev_set(const KeelObjTable *t, uint32_t slot, uint32_t v) {
    *(uint32_t *)(void *)(t->meta->data + (size_t)slot * 16u + 8u) = v;
}

static inline uint32_t keel_table_ord_next_get(const KeelObjTable *t, uint32_t slot) {
    return *(const uint32_t *)(const void *)(t->meta->data + (size_t)slot * 16u + 12u);
}

static inline void keel_table_ord_next_set(const KeelObjTable *t, uint32_t slot, uint32_t v) {
    *(uint32_t *)(void *)(t->meta->data + (size_t)slot * 16u + 12u) = v;
}

static inline KeelVal keel_table_key_get(const KeelObjTable *t, uint32_t slot) {
    if (t->key_kind == KEEL_LIST_ELEM_I64) {
        return keel_val_int(((const KeelObjI64Array *)t->keys)->items[slot]);
    }
    return ((const KeelObjValArray *)t->keys)->items[slot];
}

static inline KeelVal keel_table_item_get(const KeelObjTable *t, uint32_t slot) {
    if (t->item_kind == KEEL_LIST_ELEM_I64) {
        return keel_val_int(((const KeelObjI64Array *)t->items)->items[slot]);
    }
    return ((const KeelObjValArray *)t->items)->items[slot];
}

static inline uint64_t keel_table_mix_hash(int64_t h) {
    uint64_t x = (uint64_t)h;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return x;
}

static inline uint8_t keel_table_ctrl_tag(uint64_t mixed) {
    return (uint8_t)(KEEL_TABLE_CTRL_FULL | (uint8_t)(mixed >> 57));
}

typedef struct KeelObjMutable {
    KeelObjHdr hdr;
    KeelVal inner;
    int64_t version;
} KeelObjMutable;

typedef struct KeelObjBuilder {
    KeelObjHdr hdr;
    uint8_t frozen;
    uint8_t owns_inner; /* 1 once `inner` is a private copy safe to mutate in place (INV-062) */
    KeelVal inner;
} KeelObjBuilder;

_Static_assert(offsetof(KeelObjBuilder, owns_inner) == offsetof(KeelObjBuilder, frozen) + 1 &&
               offsetof(KeelObjBuilder, inner) == sizeof(KeelObjHdr) + 8,
               "owns_inner reuses KeelObjBuilder padding; inner offset and size are unchanged");

typedef struct KeelObjCell {
    KeelObjHdr hdr;
    KeelVal val;
} KeelObjCell;

typedef struct KeelObjClosure {
    KeelObjHdr hdr;
    int32_t fn_id;
    size_t len;
    KeelVal captures[];
} KeelObjClosure;

#if UINTPTR_MAX == UINT64_MAX
_Static_assert(offsetof(KeelObjClosure, fn_id) == 24 &&
               offsetof(KeelObjClosure, len) == 32 &&
               offsetof(KeelObjClosure, captures) == 40,
               "KeelObjClosure layout (64-bit)");
#elif UINTPTR_MAX == UINT32_MAX
_Static_assert(offsetof(KeelObjClosure, fn_id) == 16 &&
               offsetof(KeelObjClosure, len) == 20 &&
               offsetof(KeelObjClosure, captures) == 24,
               "KeelObjClosure layout (32-bit)");
#endif

#define KEEL_FAST_II_I_MAX_DEPTH 16

typedef struct KeelFastFnTable {
    int32_t count;     /* == rt->mod->fn_count (immutable once allocated) */
    int32_t reserved;  /* 0; keeps fns[] 8-byte aligned on 64-bit and 32-bit */
    void *fns[];       /* opaque fastcc { i32, i64 }(*)(i64, i64) pointers */
} KeelFastFnTable;

_Static_assert(offsetof(KeelFastFnTable, count) == 0 &&
               offsetof(KeelFastFnTable, fns) == 8,
               "KeelFastFnTable layout must match LLVM { i32, i32, [0 x ptr] }");

typedef struct KeelObjEvidence {
    KeelObjHdr hdr;
    const char *owner;
    size_t len;
    KeelVal deps[];
} KeelObjEvidence;

/* Forward declarations for Gamma shared handles, MPSC inbox, scheduler waiters, tasks & profiler */
typedef struct KeelExecState KeelExecState;
typedef struct KeelSharedHdr KeelSharedHdr;
typedef struct KeelSharedAtomic KeelSharedAtomic;
typedef struct KeelSharedMutex KeelSharedMutex;
typedef struct KeelSharedChannel KeelSharedChannel;
typedef struct KeelSharedTask KeelSharedTask;
typedef struct KeelSharedScope KeelSharedScope;
typedef struct KeelSendBlob KeelSendBlob;
typedef struct KeelMpscMsg KeelMpscMsg;
typedef struct KeelMpscInbox KeelMpscInbox;
typedef struct KeelShardWake KeelShardWake;
typedef struct KeelPoolGroup KeelPoolGroup;
typedef struct KeelExecTraceEntry KeelExecTraceEntry;
typedef struct KeelOutputEvent KeelOutputEvent;
typedef struct KeelObjChannel KeelObjChannel;
typedef struct KeelObjTask KeelObjTask;
typedef struct KeelWaitToken KeelWaitToken;
typedef struct KeelWaitNode KeelWaitNode;
typedef struct KeelProfiler KeelProfiler;
typedef struct KeelProfDepthMap KeelProfDepthMap;
typedef struct KeelReactor KeelReactor;

#define KEEL_ASYNC_MAX_THREADS           32u
#define KEEL_ASYNC_POOL_MAX_TOTAL_SHARDS 64u

struct KeelShardWake {
    uint32_t refs;            /* Atomic refcount (SeqCst): KeelRt + inbox->wake_ctx */
    uint8_t pending;          /* Protected by wake_lock */
    uint8_t stopped;          /* Protected by wake_lock */
    uint8_t pad[2];
    void *wake_lock;          /* Opaque OS lock (level 7 in lock hierarchy) */
    void *wake_cv;            /* Opaque OS condvar paired with wake_lock */
};

struct KeelPoolGroup {
    uint32_t refs;            /* Atomic refcount (SeqCst) */
    uint32_t closed;          /* Atomic 0/1: stops new spawn admission on scope exit */
    uint32_t shard_count;     /* Total capacity: 1 (caller) + worker_count */
    uint32_t worker_count;    /* Requested dedicated worker shards (0..N-1) */
    uint32_t started_workers; /* Spawned OS worker threads */
    uint32_t next_rr;         /* Atomic round-robin cursor */
    KeelExecState *exec;      /* Shared owning executor (lifetime strictly encloses pool) */
    KeelRt *owner_rt;         /* Caller shard rt (slot 0) */
    KeelRt **workers;         /* worker_count KeelRt* */
    void *worker_threads;     /* Opaque OS thread handle array owned by keel_sched.c */
};

struct KeelExecTraceEntry {
    char *data;
    size_t len;
};

typedef enum KeelSharedKind {
    KEEL_SHARED_ATOMIC  = 1,
    KEEL_SHARED_MUTEX   = 2,
    KEEL_SHARED_CHANNEL = 3,
    KEEL_SHARED_TASK    = 4
} KeelSharedKind;

struct KeelSharedHdr {
    uint32_t kind;            /* KeelSharedKind (immutable) */
    uint32_t refs;            /* Atomic refcount (SeqCst) */
    KeelExecState *exec;      /* Owning executor (immutable) */
    KeelSharedHdr *all_prev;  /* Intrusive teardown list (guarded by exec->shared_lock) */
    KeelSharedHdr *all_next;
    uint8_t torn_down;        /* 1 once force-broken during executor teardown */
    uint8_t detached;         /* 1 once unlinked from exec->shared_head */
    uint8_t pad[6];
};

struct KeelExecState {
    void *shared_lock;        /* Level 2: shared_head/shared_tail & teardown handoff */
    KeelSharedHdr *shared_head;
    KeelSharedHdr *shared_tail;
    uint32_t rt_refs;         /* Atomic count of attached KeelRts + optional owner ref */
    uint32_t tearing_down;    /* Atomic 0/1 */
    size_t arena_total_bytes; /* Atomic shared reservation for KEEL_GC_POLICY=arena */
    size_t arena_max_bytes;   /* Shared arena cap across shards (0 = unlimited) */

    /* Astra #11: executor-wide shared-handle memory accounting */
    uint64_t shared_live_count; /* Atomic live KeelSharedHdr count */
    uint64_t shared_est_bytes;  /* Atomic estimated bytes (headers + shared blobs) */
    uint64_t shared_max_bytes;  /* Optional KEEL_ASYNC_SHARED_MAX_BYTES cap (0 = unlimited) */

    /* Level 1 (outermost): scheduler & two-phase global quiescence accounting */
    void *sched_lock;
    uint64_t q_active;            /* Shards currently executing scheduler turns */
    uint64_t q_pending_work;      /* Reserved/queued work (ready_buf + in-flight MPSC msgs) */
    uint64_t q_external;          /* Live reactor waiters (sockets + timers) */
    uint64_t q_epoch;             /* Monotonic activity epoch */
    uint64_t q_candidate_epoch;   /* 0 = none; else phase-1 quiescence candidate epoch */
    uint32_t q_ack_count;         /* Participants that acked q_candidate_epoch */
    uint32_t q_participant_count; /* Live shards + (reactor_running ? 1 : 0) */
    uint8_t q_root_done;          /* 1 once root task finished */
    uint8_t q_deadlock_committed; /* 1 once global deadlock delivery reserved */
    uint8_t mt_active;            /* Atomic/locked 0/1: multi-thread or reactor thread active */
    uint8_t reactor_running;      /* 1 while dedicated reactor thread is alive */
    uint8_t reactor_stop;         /* 1 to ask reactor thread to exit */
    uint8_t workers_stop;         /* 1 to ask root worker shards to exit */
    uint8_t pad_q[2];

    /* Root executor shard roster (shards[0] == root_rt) */
    uint32_t configured_threads;  /* Default HW cores (<= 32) or KEEL_ASYNC_THREADS override */
    uint32_t shard_count;         /* Active root shards (1 initially; up to configured_threads) */
    uint32_t total_live_shards;   /* Root shards + active async.pool worker shards (<= 64) */
    uint32_t spawn_rr;            /* Atomic round-robin index for root shard dispatch */
    uint32_t next_shard_id;       /* Atomic unique shard ID generator (0 = root) */
    uint32_t next_task_id;        /* Atomic globally unique task ID generator */
    uint32_t fatal_seen;          /* Protected by sched_lock: worker fatal propagation */
    char *fatal_msg;              /* Protected by sched_lock: owned copy of worker fatal message */
    KeelRt *root_rt;              /* Boot/root shard (shard_id == 0) */
    KeelRt **shards;              /* Root shard array */
    void *worker_threads;         /* Opaque OS thread handle array owned by keel_sched.c */
    uint32_t started_workers;     /* Spawned root worker threads */

    /* Registry of all live shards (root + pool workers) for quiescence wakes (sched_lock) */
    KeelRt **all_shards;
    size_t all_shards_len;
    size_t all_shards_cap;

    /* Dedicated executor-owned I/O reactor (thread spawned in keel_sched.c per LG-007) */
    KeelReactor *reactor;
    void *reactor_thread;
    uint64_t reactor_ack_epoch;   /* Protected by sched_lock */

    /* Standalone leaf lock (never nested) for cross-shard traces & captured outputs */
    void *log_lock;
    KeelExecTraceEntry *trace_logs;
    size_t trace_log_count;
    size_t trace_log_cap;
    KeelOutputEvent *output_logs;
    size_t output_log_count;
    size_t output_log_cap;
    size_t output_log_bytes;
};

struct KeelSharedAtomic {
    KeelSharedHdr hdr;
    uint8_t val_kind;         /* Immutable: KEEL_VAL_INT or KEEL_VAL_BOOL */
    uint8_t pad[7];
    int64_t payload;          /* Accessed exclusively via SeqCst keel_atomic_* helpers */
};

typedef enum KeelMtxValMode {
    KEEL_MTX_VAL_SCALAR = 0,
    KEEL_MTX_VAL_BLOB   = 1
} KeelMtxValMode;

struct KeelSharedMutex {
    KeelSharedHdr hdr;
    void *os_lock;
    uintptr_t owner_rt;       /* Atomic: (uintptr_t)KeelRt* holding lock, or 0 */
    uint8_t locked;           /* Protected by os_lock */
    uint8_t poisoned;         /* Protected by os_lock */
    uint8_t mode;             /* KeelMtxValMode (protected by os_lock) */
    uint8_t pad[5];
    KeelVal scalar_val;       /* Authoritative when mode == KEEL_MTX_VAL_SCALAR */
    KeelSendBlob *blob;       /* Authoritative when mode == KEEL_MTX_VAL_BLOB */
};

typedef struct KeelChanMsg {
    uint8_t is_blob;          /* 0 = scalar KeelVal, 1 = KeelSendBlob* */
    uint8_t pad[7];
    union {
        KeelVal scalar;
        KeelSendBlob *blob;
    } u;
} KeelChanMsg;

struct KeelSharedChannel {
    KeelSharedHdr hdr;
    void *os_lock;
    uint8_t closed;           /* Protected by os_lock */
    uint8_t pad[7];
    size_t msg_head;
    size_t msg_len;
    size_t msg_cap;
    KeelChanMsg *msgs;        /* Ring buffer; wraparound strictly via % msg_cap */
    KeelWaitNode *readers_head;
    KeelWaitNode *readers_tail;
};

struct KeelSharedTask {
    KeelSharedHdr hdr;
    void *os_lock;
    uint32_t task_id;
    uint32_t done;            /* Atomic 0/1 */
    uint32_t has_failure;     /* Atomic 0/1 (published before done = 1) */
    uint32_t joined;          /* Atomic 0/1 */
    uint32_t exported;        /* Atomic 0/1: set when encoded across shards */
    uint32_t outcome_encoded; /* Protected by os_lock: 0=idle, 1=encoding, 2=done */
    uint8_t outcome_is_blob;  /* Protected by os_lock */
    uint8_t cancel_pending;   /* Protected by os_lock: cancel arrived before spawn materialized */
    uint8_t pad[6];
    KeelSpan cancel_pending_span; /* Protected by os_lock */
    KeelRt *owner_rt;         /* Shard executing this task (immutable) */
    KeelMpscInbox *owner_inbox; /* Owner shard inbox for cross-shard cancel */
    KeelObjTask *owner_local_task; /* Protected by os_lock; cleared on finish/destroy */
    uint64_t cancel_gen;      /* Monotonic generation matching owner_local_task */
    uint64_t scope_reg_seq;   /* Atomic scope registration order for strict global LIFO */
    KeelVal outcome_scalar;   /* Protected by os_lock */
    KeelSendBlob *outcome_blob; /* Protected by os_lock */
    KeelSendBlob *failure_blob; /* Protected by os_lock */
    KeelWaitNode *waiters_head; /* Protected by os_lock */
    KeelWaitNode *waiters_tail; /* Protected by os_lock */
};

typedef struct KeelObjAtomic {
    KeelObjHdr hdr;
    KeelSharedAtomic *shared; /* Always non-NULL, old-gen wrapper */
} KeelObjAtomic;

typedef struct KeelObjMutex {
    KeelObjHdr hdr;
    KeelSharedMutex *shared;  /* Always non-NULL, old-gen wrapper */
} KeelObjMutex;

typedef struct KeelObjGuard {
    KeelObjHdr hdr;
    KeelObjMutex *mutex;
    KeelVal val;              /* Working value for this lock acquisition */
    uint8_t local_dirty;
    uint8_t pad[7];
} KeelObjGuard;

typedef struct KeelObjHashState {
    KeelObjHdr hdr;
    int64_t state;
} KeelObjHashState;

struct KeelSharedScope {
    uint32_t refs;            /* Atomic refcount (SeqCst) */
    void *os_lock;
    uint64_t next_seq;        /* Atomic sequence for global LIFO ordering across shards */
    KeelSharedTask **tasks;   /* Cross-shard tasks appended into this scope */
    size_t len;
    size_t cap;
};

typedef struct KeelObjScope {
    KeelObjHdr hdr;
    size_t len;
    KeelObjValArray *tasks;
    KeelSharedScope *shared;  /* Out-of-GC shared scope for cross-shard child registration */
    uint8_t is_imported;      /* 1 for materialized remote wrapper; always register via shared */
} KeelObjScope;

typedef enum KeelMpscMsgKind {
    KEEL_MPSC_CHAN_MSG    = 1,
    KEEL_MPSC_CHAN_CLOSE  = 2,
    KEEL_MPSC_TASK_DONE   = 3,
    KEEL_MPSC_TASK_CANCEL = 4,
    KEEL_MPSC_TASK_SPAWN  = 5,
    KEEL_MPSC_NET_WAKE    = 6,
    KEEL_MPSC_DEADLOCK    = 7
} KeelMpscMsgKind;

struct KeelMpscMsg {
    KeelMpscMsgKind kind;
    uint8_t is_blob;          /* 0 = scalar, 1 = payload_blob */
    uint8_t is_none;          /* 1 = Option.None (channel close) */
    uint8_t counted_work;     /* 1 if credited against exec->q_pending_work */
    uint8_t pad;
    uint64_t expected_gen;    /* Token or task cancel_gen (anti-ABA / stale wake) */
    KeelWaitToken *tok;       /* Retained ref for CHAN_MSG/CLOSE/TASK_DONE/NET_WAKE */
    KeelSharedTask *shared_task; /* Retained ref for TASK_CANCEL/TASK_SPAWN */
    KeelSharedScope *shared_scope; /* Optional retained parent scope for TASK_SPAWN */
    KeelPoolGroup *pool_group;   /* Optional retained pool for TASK_SPAWN */
    KeelVal scalar_val;       /* When is_blob == 0 && !is_none */
    KeelSendBlob *payload_blob; /* When is_blob == 1 */
    KeelSpan cancel_span;     /* For TASK_CANCEL / TASK_SPAWN */
    KeelMpscMsg *next;
};

struct KeelMpscInbox {
    uint32_t refs;            /* Atomic refcount (SeqCst): KeelRt + tokens + shared tasks */
    void *os_lock;
    KeelMpscMsg *head;
    KeelMpscMsg *tail;
    uint32_t approx_len;      /* Atomic hint */
    uint32_t closed;          /* Protected by os_lock */
    uint64_t stale_dropped;   /* Diagnostic counter (owner thread) */
    void (*wake_fn)(void *ctx); /* Optional wakeup hook (Phase 3 shard/reactor bell) */
    void *wake_ctx;           /* Retained KeelShardWake* when wake_is_shard_wake == 1 */
    uint8_t wake_is_shard_wake;
    uint8_t pad_w[7];
};

KeelMpscInbox *keel_mpsc_retain(KeelMpscInbox *inbox);
void keel_mpsc_release(KeelMpscInbox *inbox);
KeelShardWake *keel_shard_wake_create(void);
KeelShardWake *keel_shard_wake_retain(KeelShardWake *w);
void keel_shard_wake_release(KeelShardWake *w);
void keel_shard_wake_signal(KeelShardWake *w);
void keel_shard_wake_wait(KeelShardWake *w);
void keel_shard_wake_stop(KeelShardWake *w);
void keel_shared_task_abandon(KeelSharedTask *st);

typedef enum KeelWaitKind {
    KEEL_WAIT_NONE      = 0,
    KEEL_WAIT_LAUNCH    = 1,
    KEEL_WAIT_YIELD     = 2,
    KEEL_WAIT_CHANNEL   = 3,
    KEEL_WAIT_TASK      = 4,
    KEEL_WAIT_NET_READ  = 5,
    KEEL_WAIT_NET_WRITE = 6,
    KEEL_WAIT_TIMER     = 7
} KeelWaitKind;

typedef enum KeelWaitState {
    KEEL_WAIT_STATE_INIT      = 0,
    KEEL_WAIT_STATE_WAITING   = 1,
    KEEL_WAIT_STATE_WOKEN     = 2,
    KEEL_WAIT_STATE_CANCELLED = 3
} KeelWaitState;

struct KeelWaitNode {
    KeelWaitToken *token;
    struct KeelWaitNode *prev;
    struct KeelWaitNode *next;
    KeelRt *owner_rt;
};

struct KeelWaitToken {
    KeelWaitKind kind;
    uint32_t refs;            /* Atomic refcount (SeqCst) */
    uint32_t state;           /* Atomic KeelWaitState: WAITING -> WOKEN | CANCELLED */
    uint32_t runnable;        /* Atomic 0/1 */
    bool linked;              /* Reactor-local linked flag (Phase 3 will lock) */
    uint64_t gen;             /* Monotonic generation (anti-ABA / stale wake) */
    KeelObjTask *task;        /* Owner shard local task (deref only on owner_rt) */
    KeelSharedChannel *shared_channel; /* Retained when kind == KEEL_WAIT_CHANNEL */
    KeelSharedTask *shared_target_task; /* Retained when kind == KEEL_WAIT_TASK */
    KeelReactor *reactor;     /* when kind == KEEL_WAIT_NET_* or KEEL_WAIT_TIMER */
    uint32_t reactor_slot;
    uint32_t reactor_slot_gen;
    uint64_t call_gen;        /* owner_rt->call_gen when parked (for scoped reset) */
    uint64_t timer_deadline_ms;
    uint64_t timer_seq;
    size_t timer_heap_idx;
    KeelWaitNode *node;       /* intrusive node in channel/task/reactor waiter list */
    void *reactor_op;         /* backend-owned async op (Windows IOCP OVERLAPPED op) */
    KeelRt *owner_rt;         /* owner shard KeelRt (pool reuse only on owner_rt) */
    KeelMpscInbox *inbox;     /* owner shard MPSC inbox (non-NULL on shard-backed rt) */
    struct KeelWaitToken *pool_next;
};

static inline void keel_token_retain(KeelWaitToken *tok) {
    if (tok) (void)keel_atomic_fetch_add_u32(&tok->refs, 1u);
}

static inline bool keel_token_try_claim(KeelWaitToken *tok, uint32_t new_state) {
    if (!tok) return false;
    uint32_t expected = (uint32_t)KEEL_WAIT_STATE_WAITING;
    return keel_atomic_cas_u32(&tok->state, &expected, new_state);
}

static inline void keel_token_release_on(KeelRt *caller_rt, KeelWaitToken *tok);
static inline void keel_token_release(KeelWaitToken *tok);
static inline KeelWaitToken *keel_token_alloc(KeelRt *rt);
static inline KeelWaitNode *keel_wait_node_alloc(KeelRt *rt);
static inline void keel_wait_node_free_on(KeelRt *caller_rt, KeelWaitNode *n);
static inline void keel_wait_node_free(KeelWaitNode *n);
void keel_wait_pool_destroy(KeelRt *rt);

struct KeelObjChannel {
    KeelObjHdr hdr;
    KeelSharedChannel *shared; /* Always non-NULL, old-gen wrapper */
};

struct KeelObjTask {
    KeelObjHdr hdr;
    KeelSharedTask *shared;    /* Always non-NULL, old-gen wrapper */
    uint8_t done;
    uint8_t has_failure;
    uint8_t launched;
    uint8_t in_active_list;
    uint8_t is_remote_proxy;
    uint32_t task_id;
    KeelObjScope *scope;
    KeelVal outcome_val;
    KeelObjFailure *outcome_failure;
    KeelObjFailure *pending_cancel;
    KeelVal resume_val;
    KeelObjFailure *pending_panic;
    KeelFrame *top_frame;
    KeelWaitToken *active_wait;
    struct KeelObjTask *active_prev;
    struct KeelObjTask *active_next;
    KeelProfDepthMap *prof_depths;
    KeelPoolGroup *active_pool; /* Retained local async.pool group, or NULL */
};

/* ============================================================================
 * Frame, Guard, and Continuation Definitions
 * ============================================================================ */

typedef enum KeelFrameKind {
    KEEL_FRAME_LLVM            = 0,
    KEEL_FRAME_CONT_HASH       = 1,
    KEEL_FRAME_CONT_EQUAL      = 2,
    KEEL_FRAME_CONT_TABLE_OP   = 3,
    KEEL_FRAME_CONT_LIST_ITER  = 4,
    KEEL_FRAME_CONT_PAR_REDUCE = 5,
    KEEL_FRAME_CONT_MUTEX_LOCK = 6,
    KEEL_FRAME_CONT_CONST_INIT = 7,
    KEEL_FRAME_CONT_ASYNC_SCOPE = 8,
    KEEL_FRAME_CONT_TASK_JOIN  = 9,
    KEEL_FRAME_CONT_NET_IO     = 10
} KeelFrameKind;

typedef enum KeelGuardKind {
    KEEL_GUARD_CLEANUP = 0,
    KEEL_GUARD_HANDLER = 1
} KeelGuardKind;

typedef enum KeelCleanupMode {
    KEEL_CLEANUP_CLOSURE          = 0, /* g.cleanup is KeelObjClosure* */
    KEEL_CLEANUP_DIRECT_0         = 1, /* g.handler_pc = fn_id, 0 caps */
    KEEL_CLEANUP_DIRECT_1         = 2, /* g.handler_pc = fn_id, 1 cap in g.cleanup */
    KEEL_CLEANUP_ATOMIC_FETCH_ADD = 3  /* 1 cap Atomic[Int] in g.cleanup, delta in g.fast_imm */
} KeelCleanupMode;

#define KEEL_FRAME_INLINE_GUARDS 2

typedef struct KeelGuard {
    KeelGuardKind kind;
    int32_t handler_pc;
    int32_t handler_slot;
    KeelVal cleanup;
    /* Stack-arena watermark at recover entry; epoch 0 = no rewind (INV-062). */
    size_t arena_mark;
    uint64_t arena_epoch;
    int64_t fast_imm;
} KeelGuard;

struct KeelFrame {
    KeelFrameHeader hdr; /* MUST BE OFFSET 0 (ABI contract with LLVM IR) */
    KeelFrameKind kind;
    int32_t fn_id;
    int32_t depth;
    int32_t last_span;
    int32_t resume_dst;
    int32_t cont_state;
    int32_t cont_aux0;
    int32_t cont_aux1;
    int64_t cont_i64;
    const char *cont_op;
    KeelPoolGroup *cont_pool_prev; /* Saved active_pool for KEEL_FRAME_CONT_ASYNC_SCOPE */
    KeelPoolGroup *cont_pool_owned; /* Owned pool created by async.pool (shutdown on exit) */
    KeelStepFn step_fn;
    struct KeelFrame *parent;
    KeelGuard *guards;
    int32_t guard_count;
    int32_t guard_cap;
    KeelObjFailure *unwinding_failure;
    uint8_t prof_started;
    uint8_t prof_finalized;
    uint32_t prof_stack_depth;
    uint64_t prof_enter_ns;
    uint64_t prof_active_start;
    uint64_t prof_self_ns;
    uint64_t prof_alloc_objs;
    uint64_t prof_alloc_bytes;
    int32_t pool_bucket;
    /* Stack-arena watermark at frame push; epoch 0 = no rewind on pop (INV-062). */
    size_t arena_mark;
    uint64_t arena_epoch;
    /* Inline guard buffer avoids malloc/free for <= 2 defer/recover guards. */
    KeelGuard inline_guards[KEEL_FRAME_INLINE_GUARDS];
};

_Static_assert(offsetof(KeelFrame, hdr) == 0, "KeelFrame.hdr must be at offset 0");
_Static_assert(offsetof(KeelFrameHeader, pc) == 0, "KeelFrameHeader.pc must be at offset 0");
_Static_assert(offsetof(KeelFrameHeader, slot_count) == 4, "KeelFrameHeader.slot_count must be at offset 4");
_Static_assert(offsetof(KeelFrameHeader, slots) == 8, "KeelFrameHeader.slots must be at offset 8");
_Static_assert(offsetof(KeelFrameHeader, result) == 16, "KeelFrameHeader.result must be at offset 16");

/* ============================================================================
 * Ready Queue Actions
 * ============================================================================ */

typedef enum KeelActionKind {
    KEEL_ACT_LAUNCH    = 0,
    KEEL_ACT_RESUME    = 1,
    KEEL_ACT_INTERRUPT = 2
} KeelActionKind;

typedef struct KeelReadyAction {
    KeelActionKind kind;
    uint8_t counted_work;       /* 1 if credited against exec->q_pending_work */
    uint8_t pad[3];
    KeelObjTask *task;
    KeelWaitToken *token;      /* for ACT_LAUNCH / ACT_RESUME: checks token->runnable */
    KeelVal resume_val;        /* for ACT_RESUME */
    KeelObjFailure *cancel_err; /* for ACT_INTERRUPT */
} KeelReadyAction;

/* ============================================================================
 * GC Statistics & Runtime Struct
 * ============================================================================ */

typedef struct KeelGcStats {
    uint64_t minor_gcs;
    uint64_t major_gcs;
    uint64_t young_allocs;
    uint64_t young_bytes;
    uint64_t old_direct_allocs;
    uint64_t promoted_objs;
    uint64_t promoted_bytes;
    uint64_t major_swept_objs;
    uint64_t major_swept_bytes;
    uint64_t write_barriers;
    uint64_t peak_old_bytes;
    uint64_t peak_nursery_bytes;
    uint64_t stack_arena_allocs;
    uint64_t stack_arena_bytes;
    uint64_t stack_arena_fallbacks;
    uint64_t peak_stack_arena_bytes;
    uint64_t arena_chunks_allocated;
    uint64_t arena_bytes_reserved;
} KeelGcStats;

typedef struct KeelArenaChunk {
    struct KeelArenaChunk *next;
    uint8_t *base;
    size_t cap;
} KeelArenaChunk;

typedef enum KeelConstState {
    KEEL_CONST_UNINIT = 0,
    KEEL_CONST_ACTIVE = 1,
    KEEL_CONST_DONE   = 2
} KeelConstState;

typedef struct KeelFnHashEntry {
    const char *name;
    int32_t fn_id;
} KeelFnHashEntry;

struct KeelOutputEvent {
    bool is_stderr;
    bool is_binary;
    char *data;
    size_t len;
};

#define KEEL_DEFAULT_WORKER_NURSERY_BYTES (256u * 1024u)
#define KEEL_OLD_SLAB_MAX_BYTES           256u
#define KEEL_OLD_SLAB_CLASSES             33u
#define KEEL_OLD_SLAB_CHUNK_SZ            (64u * 1024u)
#define KEEL_OLD_SLAB_TAG                 0x51AB0001u
#define KEEL_OLD_LARGE_BUCKETS            15u
#define KEEL_OLD_LARGE_MAX_BYTES          ((4u * 1024u * 1024u) + 4096u)
#define KEEL_OLD_LARGE_POOL_CAP           (128u * 1024u * 1024u)

struct KeelRt {
    KeelRtHeader hdr; /* MUST BE OFFSET 0 (ABI v2 contract with LLVM IR) */
    uint8_t ticks_needed; /* 1 iff gc_stress_enabled || ctfe_budget != NULL (offset sizeof(KeelRtHeader)) */
#if UINTPTR_MAX == UINT64_MAX
    uint8_t ticks_pad[7];
#elif UINTPTR_MAX == UINT32_MAX
    uint8_t ticks_pad[3];
#endif
    const KeelModule *mod;
    int32_t max_call_depth;
    int32_t *ctfe_budget; /* NULL outside CTFE */
    bool gc_stats_enabled;
    bool gc_stress_enabled;
#ifdef KEEL_DEBUG_GC
    bool gc_shadow_check_enabled;
    uint64_t gc_shadow_checks;
#endif
    bool backtrace_enabled;
    bool json_backtrace;
    bool capture_output;
    bool embedded_mode;
    /* Host resources live outside the moving heap. */
    bool stdin_eof;
    char *stdin_buf;
    size_t stdin_pos;
    size_t stdin_len;
    struct KeelFileLock *file_locks;
    int64_t next_lock_token;
    uint32_t next_task_id;
    KeelProfiler *prof;
    KeelReactor *reactor;

    /* Function name -> fn_id hash table */
    KeelFnHashEntry *fn_table;
    size_t fn_table_cap;

    /* Constants */
    KeelVal *consts;
    uint8_t *const_states;
    int32_t const_count;

    /* Trace messages (each is KEEL_VAL_OBJ -> KeelObjString*) */
    KeelVal *traces;
    size_t trace_count;
    size_t trace_cap;

    /* Captured stdout/stderr output events (non-GC heap, freed on keel_rt_destroy) */
    KeelOutputEvent *outputs;
    size_t output_count;
    size_t output_cap;
    size_t output_bytes;

    /* Temporary GC root stack (indices remain stable across realloc) */
    KeelVal *temp_roots;
    size_t temp_root_count;
    size_t temp_root_cap;

    /* Generational GC state (hdr.nursery_cur is the single bump-pointer source of truth) */
    uint8_t *nursery_base;
    size_t nursery_cap;
    size_t worker_nursery_max;

    KeelObjHdr *old_head;
    size_t old_bytes;
    size_t old_count;
    size_t major_threshold;
    size_t major_min_threshold;

    KeelObjHdr **remset;
    size_t remset_count;
    size_t remset_cap;

    KeelObjHdr **worklist;
    size_t worklist_cap;

    KeelGcStats gc_stats;

    /* Scheduler state */
    KeelObjTask *root_task;
    KeelObjTask *current_task;
    KeelObjTask *active_tasks_head;
    KeelObjTask *active_tasks_tail;

    KeelReadyAction *ready_buf;
    size_t ready_head;
    size_t ready_len;
    size_t ready_cap;

    /* Fatal diagnostic (E_CTFE / E_RUNTIME: bypasses recover & defer) */
    bool has_fatal;
    KeelObjFailure *fatal_failure;

    /* Frame slab pool & bounded synchronous direct-call fast-path (zero ABI change) */
    KeelFrame *frame_pool[6];
    uint32_t frame_pool_count[6];
    uint32_t sync_call_depth;
    uintptr_t sync_stack_base;
    bool step_yielded;

    /* Disentangled parallel worker isolation & mutex tracking (worker_id == 0 on parent) */
    uint16_t worker_id;
    uint16_t par_depth;
    uint32_t held_mutex_count;
    const KeelFrame *bt_parent_frame;

    /* Stack-disciplined bump arena for non-escaping `scoped` wrappers (INV-062).
     * Objects carry KEEL_GC_OLD | KEEL_GC_REMEMBERED, never join old_head, are
     * scanned linearly as roots over [0, used) and are never traced through by
     * pointer. Rewinds only happen to marks taken in the current epoch, which
     * advances on every task entry/exit (scoped Law 3: no handle crosses a
     * suspension). */
    uint8_t *stack_arena_base;
    size_t stack_arena_used;
    size_t stack_arena_cap;
    uint64_t stack_arena_epoch;

    /* Per-KeelRt old-gen small slab (<= 256B) & bounded large-block pool (worker_id == 0 only) */
    KeelObjHdr *old_freelist[KEEL_OLD_SLAB_CLASSES];
    struct KeelOldSlabChunk *old_slabs;
    KeelObjHdr *old_large_freelist[KEEL_OLD_LARGE_BUCKETS];
    size_t old_large_pool_bytes;
    uint32_t old_large_bucket_hits[KEEL_OLD_LARGE_BUCKETS];

    /* Per-KeelRt WaitToken / WaitNode freelists (single-threaded owner only) */
    KeelWaitToken *wait_token_pool;
    uint32_t wait_token_pool_count;
    KeelWaitNode *wait_node_pool;
    uint32_t wait_node_pool_count;

    /* Per-KeelRt fast indirect dispatch side table (owned when fast_ii_i_owned) */
    KeelFastFnTable *fast_ii_i_tbl;
    bool fast_ii_i_owned;

    /* Per-KeelRt reusable scratch buffer for Bytes.build (C-heap, non-GC, isolated per worker). */
    KeelObjByteBuf *bb_scratch;
    size_t bb_scratch_cap;
    KeelObjByteBuilder *bb_scratch_owner;
    size_t bb_scratch_owner_arena_off; /* offset in stack_arena_base, or SIZE_MAX if none */

    /* Policy-based monotonic bump-chunk heap arena (KEEL_GC_POLICY=arena). */
    bool gc_policy_arena;
    KeelArenaChunk *arena_chunks;
    size_t arena_chunk_count;
    size_t arena_total_bytes;
    size_t arena_max_bytes;

    /* Gamma Phase 2/3: executor shared-handle registry, per-shard inbox & quiescence state */
    KeelExecState *exec;
    KeelMpscInbox *inbox;
    KeelShardWake *wake;
    KeelPoolGroup *owner_pool;
    uint64_t next_wait_gen;
    uint64_t call_gen;
    uint64_t q_ack_epoch;
    uint32_t shard_id;          /* 0 = root shard, 1..N = worker shards (distinct from worker_id!) */
    uint8_t is_worker_shard;
    uint8_t q_in_active;
    uint8_t q_participating;
    uint8_t tearing_down;
};

void keel_shared_release(KeelSharedHdr *sh);

static inline uint64_t keel_rt_next_wait_gen(KeelRt *rt) {
    if (!rt) return 1u;
    uint64_t g = keel_atomic_fetch_add_u64(&rt->next_wait_gen, 1u) + 1u;
    if (g == 0u) g = keel_atomic_fetch_add_u64(&rt->next_wait_gen, 1u) + 1u;
    return g;
}

static inline KeelWaitToken *keel_token_alloc(KeelRt *rt) {
    KeelWaitToken *tok = NULL;
    if (rt && rt->wait_token_pool) {
        tok = rt->wait_token_pool;
        rt->wait_token_pool = tok->pool_next;
        rt->wait_token_pool_count--;
        memset(tok, 0, sizeof(*tok));
    } else {
        tok = (KeelWaitToken *)calloc(1, sizeof(KeelWaitToken));
    }
    if (tok) {
        tok->owner_rt = rt;
        tok->inbox = (rt && rt->inbox) ? keel_mpsc_retain(rt->inbox) : NULL;
        keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_INIT);
        if (rt) {
            tok->gen = keel_rt_next_wait_gen(rt);
            tok->call_gen = rt->call_gen;
        } else {
            tok->gen = 1u;
            tok->call_gen = 1u;
        }
    }
    return tok;
}

static inline void keel_token_release_on(KeelRt *caller_rt, KeelWaitToken *tok) {
    if (!tok) return;
    if (keel_atomic_fetch_sub_u32(&tok->refs, 1u) == 1u) {
        if (tok->shared_channel) {
            KeelSharedChannel *ch = tok->shared_channel;
            tok->shared_channel = NULL;
            keel_shared_release(&ch->hdr);
        }
        if (tok->shared_target_task) {
            KeelSharedTask *st = tok->shared_target_task;
            tok->shared_target_task = NULL;
            keel_shared_release(&st->hdr);
        }
        if (tok->inbox) {
            KeelMpscInbox *in = tok->inbox;
            tok->inbox = NULL;
            keel_mpsc_release(in);
        }
        if (caller_rt && caller_rt == tok->owner_rt && !caller_rt->tearing_down &&
            caller_rt->wait_token_pool_count < 1024u) {
            tok->pool_next = caller_rt->wait_token_pool;
            caller_rt->wait_token_pool = tok;
            caller_rt->wait_token_pool_count++;
            return;
        }
        free(tok);
    }
}

static inline void keel_token_release(KeelWaitToken *tok) {
    keel_token_release_on(NULL, tok);
}

static inline KeelWaitNode *keel_wait_node_alloc(KeelRt *rt) {
    if (rt && rt->wait_node_pool) {
        KeelWaitNode *n = rt->wait_node_pool;
        rt->wait_node_pool = n->next;
        rt->wait_node_pool_count--;
        n->token = NULL;
        n->prev = NULL;
        n->next = NULL;
        n->owner_rt = rt;
        return n;
    }
    KeelWaitNode *n = (KeelWaitNode *)calloc(1, sizeof(KeelWaitNode));
    if (n) n->owner_rt = rt;
    return n;
}

static inline void keel_wait_node_free_on(KeelRt *caller_rt, KeelWaitNode *n) {
    if (!n) return;
    if (caller_rt && caller_rt == n->owner_rt && !caller_rt->tearing_down &&
        caller_rt->wait_node_pool_count < 1024u) {
        n->token = NULL;
        n->prev = NULL;
        n->next = caller_rt->wait_node_pool;
        caller_rt->wait_node_pool = n;
        caller_rt->wait_node_pool_count++;
        return;
    }
    free(n);
}

static inline void keel_wait_node_free(KeelWaitNode *n) {
    keel_wait_node_free_on(NULL, n);
}

typedef struct KeelOldSlabChunk {
    struct KeelOldSlabChunk *next;
    size_t used;
    size_t cap;
    uint64_t align_pad;
} KeelOldSlabChunk;

_Static_assert(offsetof(KeelRt, hdr) == 0, "KeelRt.hdr must be at offset 0");
_Static_assert(offsetof(KeelRtHeader, nursery_cur) == 0, "KeelRtHeader.nursery_cur must be at offset 0");
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(KeelRtHeader) == 16 && offsetof(KeelRtHeader, nursery_limit) == 8,
               "KeelRtHeader layout on 64-bit");
_Static_assert(offsetof(KeelRt, ticks_needed) == 16,
               "KeelRt.ticks_needed must be at offset 16 on 64-bit");
#elif UINTPTR_MAX == UINT32_MAX
_Static_assert(sizeof(KeelRtHeader) == 8 && offsetof(KeelRtHeader, nursery_limit) == 4,
               "KeelRtHeader layout on 32-bit");
_Static_assert(offsetof(KeelRt, ticks_needed) == 8,
               "KeelRt.ticks_needed must be at offset 8 on 32-bit");
#endif

static inline void keel_rt_sync_ticks_needed(KeelRt *rt) {
    rt->ticks_needed = (uint8_t)((rt->gc_stress_enabled || rt->ctfe_budget != NULL) ? 1u : 0u);
}

static inline size_t keel_rt_nursery_used(const KeelRt *rt) {
    return rt->nursery_base ? (size_t)(rt->hdr.nursery_cur - rt->nursery_base) : 0;
}

static inline void keel_rt_sync_nursery_limit(KeelRt *rt) {
    keel_rt_sync_ticks_needed(rt);
    bool fast = rt->nursery_base != NULL &&
                !rt->gc_stress_enabled &&
                !rt->gc_stats_enabled &&
                rt->prof == NULL &&
                rt->worker_id == 0;
    rt->hdr.nursery_limit = fast ? (rt->nursery_base + rt->nursery_cap) : rt->hdr.nursery_cur;
}

/* ============================================================================
 * Internal Cross-Module Prototypes
 * ============================================================================ */

/* keel_host_os.c */
void keel_host_release_locks(KeelRt *rt);
int32_t keel_host_os_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                        const int32_t *args, int32_t argc, int32_t span_id, bool *handled);

/* keel_float.c */
void keel_format_float(double f, char *buf, size_t buf_cap);

/* keel_gc.c */
KeelRt *keel_rt_create(const KeelModule *mod, int32_t max_call_depth, bool gc_stats);
void keel_rt_destroy(KeelRt *rt);
void keel_gc_print_stats(const KeelRt *rt, FILE *out);

KeelObjHdr *keel_gc_alloc_young(KeelRt *rt, KeelObjKind kind, size_t size);
/* Non-escaping scoped wrapper (Builder, ByteBuilder, Slice, Guard, HashState only;
 * never a value that can escape such as a builder's inner collection). Falls back
 * to the nursery when the stack arena is disabled or full. */
KeelObjHdr *keel_gc_alloc_scoped_slow(KeelRt *rt, KeelObjKind kind, size_t size);
void keel_gc_compact_top_frame_arena(KeelRt *rt);
KeelObjHdr *keel_gc_alloc_old(KeelRt *rt, KeelObjKind kind, size_t size);
void keel_gc_minor(KeelRt *rt);
void keel_gc_evacuate_nursery(KeelRt *rt);
bool keel_gc_arena_grow(KeelRt *rt, size_t min_bytes);
void keel_gc_major(KeelRt *rt);
void keel_gc_write_barrier_obj(KeelRt *rt, KeelObjHdr *owner, KeelObjHdr *child);
void keel_gc_free_task_aux(KeelObjTask *task);
void keel_gc_free_channel_aux(KeelObjChannel *ch);
void keel_gc_free_mutex_aux(KeelObjMutex *m);
void keel_gc_free_atomic_aux(KeelObjAtomic *a);
void keel_gc_free_scope_aux(KeelObjScope *sc);
void keel_mutex_unlock_abandoned(KeelObjMutex *m);

static inline size_t keel_gc_root_push(KeelRt *rt, KeelVal v) {
    if (rt->temp_root_count == rt->temp_root_cap) {
        size_t new_cap = rt->temp_root_cap ? rt->temp_root_cap * 2 : 64;
        KeelVal *nb = (KeelVal *)realloc(rt->temp_roots, new_cap * sizeof(KeelVal));
        if (!nb) abort();
        rt->temp_roots = nb;
        rt->temp_root_cap = new_cap;
    }
    size_t idx = rt->temp_root_count++;
    rt->temp_roots[idx] = v;
    return idx;
}

static inline void keel_gc_root_pop(KeelRt *rt, size_t mark) {
    rt->temp_root_count = mark;
}

static inline bool keel_stack_arena_contains(const KeelRt *rt, const void *p) {
    return (uintptr_t)p - (uintptr_t)rt->stack_arena_base < rt->stack_arena_cap;
}

/* Drop every stack-arena object at or above `mark`. Stress mode poisons the
 * released bytes so a use-after-rewind fails loudly. */
static inline void keel_stack_arena_release(KeelRt *rt, size_t mark) {
    if (mark >= rt->stack_arena_used) return;
    if (rt->bb_scratch_owner != NULL && mark <= rt->bb_scratch_owner_arena_off) {
        rt->bb_scratch_owner = NULL;
        rt->bb_scratch_owner_arena_off = SIZE_MAX;
    }
    if (rt->gc_stress_enabled) {
        memset(rt->stack_arena_base + mark, 0xDE, rt->stack_arena_used - mark);
    }
    rt->stack_arena_used = mark;
}

static inline void keel_stack_arena_rewind(KeelRt *rt, size_t mark, uint64_t epoch) {
    if (epoch != 0 && epoch == rt->stack_arena_epoch) keel_stack_arena_release(rt, mark);
}

static inline void keel_stack_arena_mark_frame(const KeelRt *rt, KeelFrame *f, size_t mark) {
    f->arena_mark = mark;
    f->arena_epoch = rt->stack_arena_epoch;
}

static inline KeelObjHdr *keel_gc_alloc_scoped(KeelRt *rt, KeelObjKind kind, size_t size) {
    size_t sz = (size < sizeof(KeelObjHdr)) ? sizeof(KeelObjHdr) : ((size + 7u) & ~(size_t)7u);
    if (!rt->gc_stress_enabled && rt->prof == NULL && rt->stack_arena_base != NULL &&
        sz <= rt->stack_arena_cap - rt->stack_arena_used) {
        uint8_t *bytes = rt->stack_arena_base + rt->stack_arena_used;
        memset(bytes, 0, sz);
        KeelObjHdr *obj = (KeelObjHdr *)bytes;
        obj->kind = (uint8_t)kind;
        obj->flags = KEEL_GC_OLD | KEEL_GC_REMEMBERED;
        obj->reserved = rt->worker_id;
        obj->obj_size = sz;
        rt->stack_arena_used += sz;
        if (rt->stack_arena_used > rt->gc_stats.peak_stack_arena_bytes) {
            rt->gc_stats.peak_stack_arena_bytes = rt->stack_arena_used;
        }
        rt->gc_stats.stack_arena_allocs++;
        rt->gc_stats.stack_arena_bytes += sz;
        return obj;
    }
    return keel_gc_alloc_scoped_slow(rt, kind, size);
}

/* Inline fast-path equivalent to keel_gc_write_barrier_obj (keel_gc.c) and
 * keel_gc_core_write_barrier (keel_gc_core.c). Always delegates for workers
 * (preserving worker ownership abort) and old->young unremembered edges. */
static inline void keel_gc_wb_obj(KeelRt *rt, KeelObjHdr *owner, KeelObjHdr *child) {
    if (rt->worker_id != 0 ||
        (owner != NULL && child != NULL &&
         (owner->flags & (KEEL_GC_OLD | KEEL_GC_REMEMBERED)) == KEEL_GC_OLD &&
         !(child->flags & KEEL_GC_OLD))) {
        keel_gc_write_barrier_obj(rt, owner, child);
    }
}

static inline bool keel_gc_owner_needs_wb(const KeelRt *rt, const KeelObjHdr *owner) {
    return rt->worker_id != 0 ||
           (owner != NULL && (owner->flags & (KEEL_GC_OLD | KEEL_GC_REMEMBERED)) == KEEL_GC_OLD);
}

static inline void keel_gc_write_barrier(KeelRt *rt, KeelObjHdr *owner, KeelVal child_val) {
    if (child_val.tag == KEEL_VAL_OBJ && child_val.payload != 0) {
        keel_gc_wb_obj(rt, owner, (KeelObjHdr *)(uintptr_t)child_val.payload);
    }
}

/* keel_alloc.c — Spans & heap object allocators */
KeelSpan keel_get_span(const KeelRt *rt, int32_t span_id);
KeelSpan keel_no_span(void);

KeelObjString *keel_alloc_string(KeelRt *rt, const char *data, size_t len);
KeelObjByteBuf *keel_alloc_byte_buf(KeelRt *rt, size_t cap);
KeelObjBytes *keel_alloc_bytes_copy(KeelRt *rt, const uint8_t *data, size_t len);
KeelObjBytes *keel_alloc_bytes_view(KeelRt *rt, size_t buf_root, size_t start, size_t len);
KeelObjSlice *keel_alloc_slice_view(KeelRt *rt, size_t buf_root, size_t start, size_t len);
KeelObjByteBuilder *keel_alloc_byte_builder(KeelRt *rt);
KeelObjRawBuf *keel_alloc_raw_buf(KeelRt *rt, size_t byte_len);
KeelObjValArray *keel_alloc_val_array(KeelRt *rt, size_t cap);
KeelObjI64Array *keel_alloc_i64_array(KeelRt *rt, size_t cap);
KeelObjF64Array *keel_alloc_f64_array(KeelRt *rt, size_t cap);
KeelObjList *keel_alloc_list(KeelRt *rt, size_t initial_cap);
KeelObjList *keel_alloc_list_typed(KeelRt *rt, size_t initial_cap, KeelListElemKind elem_kind);
KeelObjTable *keel_alloc_table(KeelRt *rt, bool is_map);
KeelObjVariant *keel_alloc_variant0(KeelRt *rt, const char *owner, const char *tag);
/* Populate items[0] with a barrier before the next safepoint. */
KeelObjVariant *keel_ops_alloc_unary(KeelRt *rt, const char *owner, const char *tag);
KeelObjVariant *keel_alloc_variant1(KeelRt *rt, const char *owner, const char *tag, size_t val_root);
KeelVal keel_ops_box_slot(KeelRt *rt, KeelVal *slot, const char *owner, const char *tag, KeelVal item);
KeelObjFailure *keel_alloc_failure(KeelRt *rt, const char *primary, size_t primary_len, KeelSpan at);
KeelObjFailure *keel_failure_append(KeelRt *rt, size_t base_root, size_t extra_root);
KeelObjFailure *keel_failure_from_messages(KeelRt *rt, size_t base_root, bool has_base, size_t child_fail_root);

/* keel_hash_col.c — List & hash table ops, FNV-1a hashing, sync equality */
void keel_list_widen_to_val_rooted(KeelRt *rt, size_t list_root, size_t min_cap);
void keel_list_set_rooted(KeelRt *rt, size_t list_root, size_t idx, size_t val_root);
void keel_list_push_rooted(KeelRt *rt, size_t list_root, size_t val_root);
static inline void keel_bump_mut_version(KeelVal recv) {
    KeelObjHdr *o = keel_val_as_obj(recv);
    if (o && o->kind == KEEL_OBJ_MUTABLE) {
        ((KeelObjMutable *)o)->version++;
    }
}

void keel_table_share(KeelRt *rt, KeelObjTable *dst, KeelObjTable *src);
KeelObjTable *keel_table_detach_parts(KeelRt *rt, KeelObjTable *t, uint8_t parts);
void keel_table_set_item_rooted(KeelRt *rt, size_t table_root, uint32_t slot, size_t val_root);
void keel_table_insert_new_rooted(KeelRt *rt, size_t table_root, int64_t hash,
                                  size_t key_root, size_t item_root, uint32_t hint_bidx);
void keel_table_remove_entry(KeelObjTable *t, uint32_t bidx, uint32_t slot);
int64_t keel_table_canonical_key_hash(const KeelObjTable *t, uint32_t slot);
int keel_table_find_sync(const KeelRt *rt, const KeelObjTable *t, int64_t hash, KeelVal key,
                         uint32_t *out_bidx, uint32_t *out_slot, uint32_t *out_ins_bidx);
int32_t keel_table_collection_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                                 const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc,
                                 KeelObjTable *t, bool *handled);

#define KEEL_FNV_OFFSET ((int64_t)0xcbf29ce484222325ULL)
#define KEEL_FNV_PRIME  ((int64_t)0x100000001b3ULL)

int64_t keel_fnv_byte(int64_t h, uint8_t b);
int64_t keel_fnv_word(int64_t h, int64_t n);
int64_t keel_fnv_write_int(int64_t h, int64_t n);
int64_t keel_fnv_write_bytes(int64_t h, uint8_t tag, const uint8_t *data, size_t len);
bool keel_try_hash_sync(int64_t h, KeelVal v, int64_t *out_h, int depth);
int keel_try_equal_sync(const KeelRt *rt, bool key_mode, KeelVal a, KeelVal b, int depth);

/* keel_ops.c — Checked Int64 arithmetic & fast-mut panic */
bool keel_int_checked_add(int64_t a, int64_t b, int64_t *out);
bool keel_int_checked_sub(int64_t a, int64_t b, int64_t *out);
bool keel_int_checked_mul(int64_t a, int64_t b, int64_t *out);

/* keel_fmt.c & keel_str_ops.c — UTF-8, string builder, formatting, byte views */
static inline size_t keel_ascii_prefix_len(const uint8_t *data, size_t len) {
    if (!data || len == 0) return 0;
    size_t i = 0;
    while (i + 8 <= len) {
        uint64_t w = 0;
        memcpy(&w, data + i, 8);
        if ((w & 0x8080808080808080ULL) != 0ULL) break;
        i += 8;
    }
    while (i < len && data[i] < 0x80u) {
        i++;
    }
    return i;
}

static inline size_t keel_utf8_rune_count(const uint8_t *data, size_t len) {
    /* Every KeelObjString ingress boundary enforces strict RFC 3629 UTF-8, so
     * rune count equals the count of non-continuation bytes ((b & 0xC0) != 0x80). */
    if (!data || len == 0) return 0;
    size_t i = 0;
    size_t count = 0;
    while (len - i >= 8) {
        uint64_t w = 0;
        memcpy(&w, data + i, 8);
        uint64_t non_cont = (~w | (w << 1)) & 0x8080808080808080ULL;
        count += (size_t)(((non_cont >> 7) * 0x0101010101010101ULL) >> 56);
        i += 8;
    }
    while (i < len) {
        if ((data[i] & 0xC0u) != 0x80u) count++;
        i++;
    }
    return count;
}

bool keel_utf8_is_valid(const uint8_t *data, size_t len);
KeelVal keel_scalar_string_val(KeelRt *rt, KeelVal v, bool *ok_out);
KeelVal keel_unwrap_contents(KeelVal v, bool *frozen_err);
bool keel_get_byte_view(KeelVal raw, KeelObjByteBuf **out_buf, size_t *out_start, size_t *out_len);
bool keel_ops_obj_length(KeelVal unwrapped, size_t *out_len);
bool keel_ops_check_bounds(size_t length, int64_t first, int64_t last, bool inclusive,
                           size_t *out_start, size_t *out_len);
void keel_byte_builder_reserve_rooted(KeelRt *rt, size_t bb_root, size_t count, size_t *out_off);
KeelObjByteBuf *keel_bb_scratch_acquire(KeelRt *rt, KeelObjByteBuilder *bb);
KeelObjByteBuf *keel_bb_scratch_grow(KeelRt *rt, KeelObjByteBuilder *bb, size_t new_cap);
KeelObjByteBuf *keel_bb_scratch_detach(KeelRt *rt, KeelObjByteBuilder *bb);

/* String builder for show_value and JSON */
typedef struct KeelStrBuf {
    char *data;
    size_t len;
    size_t cap;
} KeelStrBuf;

void keel_sb_init(KeelStrBuf *sb);
void keel_sb_free(KeelStrBuf *sb);
void keel_sb_append_mem(KeelStrBuf *sb, const char *s, size_t n);
void keel_sb_append_str(KeelStrBuf *sb, const char *s);
void keel_sb_append_char(KeelStrBuf *sb, char c);
void keel_sb_append_ocaml_escaped(KeelStrBuf *sb, const uint8_t *bytes, size_t len);
void keel_sb_append_json_str(KeelStrBuf *sb, const char *s, size_t len);
void keel_sb_append_json_latin1(KeelStrBuf *sb, const char *s, size_t len);
void keel_sb_show_value(const KeelRt *rt, KeelStrBuf *sb, KeelVal v);

/* keel_frame.c — Panics, backtraces, frame pool, synchronous call helpers */
int32_t keel_find_fn_by_name(const KeelRt *rt, const char *name);
void keel_capture_backtrace_from(KeelRt *rt, size_t fail_root, const KeelFrame *top_frame, KeelSpan top_span);
int32_t keel_raise_panic(KeelRt *rt, KeelFrame *frame, const char *msg, int32_t span_id);
int32_t keel_raise_panic_span(KeelRt *rt, const char *msg, KeelSpan at);
int32_t keel_raise_fatal(KeelRt *rt, const char *msg, KeelSpan at);
int32_t keel_raise_fatal_span_id(KeelRt *rt, const char *msg, int32_t span_id);
int32_t keel_raise_fatal_fmt2(KeelRt *rt, const char *prefix, const char *name, KeelSpan at);
char *keel_format_owner_method(const char *owner, const char *method,
                               char *stack_buf, size_t stack_cap);

/* keel_prof.c — Symbol display & low-overhead runtime profiler */
typedef enum KeelProfFormat {
    KEEL_PROF_FMT_CHROME  = 0,
    KEEL_PROF_FMT_FOLDED  = 1,
    KEEL_PROF_FMT_SUMMARY = 2
} KeelProfFormat;

typedef enum KeelProfMetric {
    KEEL_PROF_METRIC_TIME        = 0,
    KEEL_PROF_METRIC_ALLOC_BYTES = 1,
    KEEL_PROF_METRIC_ALLOC_OBJS  = 2
} KeelProfMetric;

void keel_format_symbol_name(const char *raw, KeelStrBuf *out);
KeelProfiler *keel_prof_create(const KeelModule *mod, const char *out_path,
                               KeelProfFormat fmt, KeelProfMetric metric,
                               uint64_t max_events, char *err_buf, size_t err_cap);
void keel_prof_destroy(KeelProfiler *p);
void keel_prof_stop(KeelRt *rt);
bool keel_prof_finish(KeelRt *rt, char *err_buf, size_t err_cap);
void keel_prof_finalize_all(KeelRt *rt);
void keel_prof_task_resume(KeelRt *rt, KeelObjTask *task);
void keel_prof_task_pause(KeelRt *rt);
void keel_prof_frame_enter(KeelRt *rt, KeelObjTask *task, KeelFrame *callee);
void keel_prof_frame_exit(KeelRt *rt, KeelObjTask *task, KeelFrame *frame);
void keel_prof_detach_frame(KeelRt *rt, KeelFrame *frame);
void keel_prof_free_task_depths(KeelProfDepthMap *m);
uint64_t keel_prof_gc_begin(KeelRt *rt, KeelFrame **saved_active);
void keel_prof_gc_end(KeelRt *rt, KeelFrame *saved_active, bool is_major, uint64_t start_ns,
                      uint64_t metric_objs, uint64_t metric_bytes);
void keel_prof_record_alloc(KeelRt *rt, size_t bytes);

static inline void keel_frame_free_guards(KeelFrame *f) {
    if (f->guards && f->guards != f->inline_guards) {
        free(f->guards);
    }
    f->guards = NULL;
    f->guard_cap = 0;
}

KeelFrame *keel_frame_alloc(KeelFrameKind kind, int32_t slot_count, int32_t depth, int32_t last_span);
void keel_frame_free(KeelFrame *f);
KeelFrame *keel_frame_alloc_rt(KeelRt *rt, KeelFrameKind kind, int32_t slot_count, int32_t depth, int32_t last_span);
void keel_frame_free_rt(KeelRt *rt, KeelFrame *f);
void keel_frame_pool_destroy(KeelRt *rt);
int32_t keel_fast_call_ok(const KeelRt *rt, const KeelFrame *frame, int32_t max_dag_depth);
int32_t keel_fast_mut_panic(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                            int32_t call_span_id, const char *msg, int32_t panic_span_id);
int32_t keel_fast_minor_gc_retry(KeelRt *rt);
KeelFrame *keel_fast_enter_sync(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                                int32_t slot_count, int32_t entry_pc,
                                KeelStepFn step_fn, int32_t span_id,
                                int32_t max_fast_depth);
int32_t keel_fast_exit_sync(KeelRt *rt, KeelFrame *caller, KeelFrame *callee,
                            int32_t st, int32_t resume_dst, int32_t next_pc);
int32_t keel_fast_closure_make_ii_i(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                    int32_t fn_id, void *fast_fn);
int32_t keel_fast_closure_make_scoped(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                      int32_t fn_id, const int32_t *args, int32_t argc);
const void *keel_fast_ii_i_table(const KeelRt *rt, const KeelFrame *frame);
int32_t keel_fast_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst,
                             int32_t fn_id, int32_t mode, int32_t cap_slot, int64_t imm);
void keel_task_push_frame(KeelObjTask *task, KeelFrame *f);
int32_t keel_push_llvm_call(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                            const KeelVal *arg_vals, int32_t argc,
                            int32_t call_depth, int32_t span_id,
                            int32_t resume_dst, int32_t next_pc);
int32_t keel_push_closure_call(KeelRt *rt, KeelFrame *caller, KeelObjClosure *cl,
                               const KeelVal *extra_args, int32_t extra_argc,
                               int32_t call_depth, int32_t span_id,
                               int32_t resume_dst, int32_t next_pc);
int32_t keel_run_cleanup_guard(KeelRt *rt, KeelFrame *frame, KeelGuard g,
                               int32_t span_id, int32_t next_pc);

/* keel_cont.c — Continuation starters & step implementations */
int32_t keel_start_cont_equal(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                              int32_t span_id, bool key_mode, bool negate,
                              size_t a_root, size_t b_root);
int32_t keel_start_cont_hash(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                             int32_t span_id, size_t val_root, int64_t init_h,
                             size_t out_hs_root, bool has_out_hs);
int32_t keel_start_cont_table_op(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                 int32_t span_id, const char *op,
                                 size_t recv_root, size_t key_root, size_t val_root, bool has_val);
int32_t keel_start_cont_list_iter(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                  int32_t span_id, bool collect_map,
                                  size_t recv_root, size_t cb_root);
int32_t keel_start_cont_par_reduce(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                   int32_t span_id, size_t list_root, size_t cb_root);
int32_t keel_cont_step_hash(KeelRt *rt, KeelFrame *f);
int32_t keel_cont_step_equal(KeelRt *rt, KeelFrame *f);
int32_t keel_cont_step_table_op(KeelRt *rt, KeelFrame *f);
int32_t keel_cont_step_list_iter(KeelRt *rt, KeelFrame *f);
int32_t keel_cont_step_par_reduce(KeelRt *rt, KeelFrame *f);

/* keel_sched.c — Portable OS lock/condvar wrappers (zero platform headers in keel_rt_internal.h) */
void *keel_os_lock_alloc(void);
void keel_os_lock_free(void *ptr);
void keel_os_lock_acquire(void *ptr);
void keel_os_lock_release(void *ptr);
void *keel_os_cv_alloc(void);
void keel_os_cv_free(void *ptr);
void keel_os_cv_wait(void *cv, void *lock);
void keel_os_cv_signal(void *cv);
void keel_os_cv_broadcast(void *cv);

/* keel_sched.c — Cooperative & Gamma Phase 3 sharded executor, shared handles, codec & MPSC inbox */
KeelExecState *keel_exec_create(void);
void keel_exec_attach_rt(KeelExecState *exec, KeelRt *rt);
void keel_exec_detach_rt(KeelExecState *exec);
bool keel_exec_ensure_mt(KeelRt *rt, bool need_workers, bool need_reactor);
void keel_exec_shutdown_workers(KeelExecState *exec);
void keel_exec_record_trace(KeelExecState *exec, const char *data, size_t len);
bool keel_exec_record_output(KeelExecState *exec, bool is_stderr, bool is_binary,
                             const char *data, size_t len, bool newline);
void keel_exec_flush_logs_to_root(KeelRt *root_rt);
void keel_exec_reset_logs(KeelExecState *exec);

/* Two-phase quiescence accounting hooks (used by keel_sched.c and keel_reactor.c) */
void keel_sched_q_external_inc(KeelExecState *exec);
void keel_sched_q_external_dec(KeelExecState *exec, uint64_t n);
void keel_sched_q_reactor_wake_token(KeelExecState *exec, KeelWaitToken *tok, bool had_external_credit);
void keel_sched_q_reactor_idle_check(KeelExecState *exec);

KeelPoolGroup *keel_pool_retain(KeelPoolGroup *pool);
void keel_pool_release(KeelPoolGroup *pool);
void keel_pool_shutdown(KeelPoolGroup *pool);
int32_t keel_sched_async_pool(KeelRt *rt, KeelFrame *frame, int32_t dst,
                              int32_t threads_slot, int32_t cb_slot,
                              int32_t span_id, int32_t next_pc);

KeelSharedHdr *keel_shared_retain(KeelSharedHdr *sh);
KeelSharedAtomic *keel_shared_atomic_new(KeelExecState *exec, uint8_t val_kind, int64_t payload);
KeelSharedMutex *keel_shared_mutex_new(KeelExecState *exec);
KeelSharedChannel *keel_shared_channel_new(KeelExecState *exec);
KeelSharedTask *keel_shared_task_new(KeelExecState *exec, KeelRt *owner_rt, uint32_t task_id,
                                     KeelObjTask *local_task);
KeelObjAtomic *keel_wrap_shared_atomic(KeelRt *rt, KeelSharedAtomic *sa);
KeelObjMutex *keel_wrap_shared_mutex(KeelRt *rt, KeelSharedMutex *sm);
KeelObjChannel *keel_wrap_shared_channel(KeelRt *rt, KeelSharedChannel *sc);
KeelObjTask *keel_wrap_shared_task(KeelRt *rt, KeelSharedTask *st);

KeelMpscInbox *keel_mpsc_create(void);
void keel_mpsc_set_wake(KeelMpscInbox *inbox, KeelShardWake *wake);
void keel_mpsc_close_and_drain(KeelMpscInbox *inbox);
bool keel_mpsc_push_msg(KeelMpscInbox *inbox, KeelMpscMsg *msg);
size_t keel_sched_drain_inbox(KeelRt *rt);

KeelSendBlob *keel_send_encode_val(KeelRt *rt, KeelVal v, bool allow_sendable,
                                   char *err_buf, size_t err_cap);
KeelVal keel_send_decode_val(KeelRt *rt, const KeelSendBlob *blob);
void keel_send_blob_free(KeelSendBlob *blob);
size_t keel_send_blob_est_bytes(const KeelSendBlob *blob);
bool keel_sched_clone_consts_from(KeelRt *dst_rt, KeelRt *src_rt, char *err_buf, size_t err_cap);
KeelRt *keel_shard_rt_create(KeelExecState *exec, KeelRt *boot_rt, char *err_buf, size_t err_cap);

void keel_token_unlink_waiter(KeelWaitToken *tok);
void keel_sched_task_active_add(KeelRt *rt, KeelObjTask *t);
void keel_sched_task_active_remove(KeelRt *rt, KeelObjTask *t);
KeelObjScope *keel_sched_alloc_scope(KeelRt *rt);
KeelObjTask *keel_sched_task_create_rooted(KeelRt *rt, size_t scope_root);
void keel_sched_task_schedule_launch(KeelRt *rt, KeelObjTask *task);
int32_t keel_sched_cont_step(KeelRt *rt, KeelFrame *f);
bool keel_sched_cont_on_panic(KeelRt *rt, KeelObjTask *task, KeelFrame *f, size_t r_cur_fail);
void keel_sched_drive_task(KeelRt *rt, KeelObjTask *task, bool has_resume,
                           KeelVal resume_val, KeelObjFailure *interrupt_err);
void keel_sched_run_until_done(KeelRt *rt);

/* keel_main.c — Public test hooks for test_gc_smoke.c */
bool keel_rt_run_entry(KeelRt *rt, const char *entry_name, KeelVal *out_val, KeelObjFailure **out_fail);
bool keel_rt_run_entry_args(KeelRt *rt, const char *entry_name, int user_argc, char **user_argv,
                            KeelVal *out_val, KeelObjFailure **out_fail);
void keel_emit_text_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail, FILE *out, FILE *err);

/* keel_reactor.c — Cross-platform OS reactor (kqueue / epoll / Windows IOCP, executor-owned) */
KeelReactor *keel_reactor_create(KeelExecState *exec);
void keel_reactor_destroy_exec(KeelExecState *exec);
void keel_reactor_destroy(KeelRt *rt);
void keel_reactor_reset_call_state(KeelRt *rt);
bool keel_reactor_has_waiters(const KeelRt *rt);
bool keel_reactor_has_waiters_exec(const KeelExecState *exec);
size_t keel_reactor_active_waiters_exec(const KeelExecState *exec);
void keel_reactor_wake(KeelReactor *r);
void keel_reactor_poll(KeelRt *rt, int timeout_ms);
void keel_reactor_thread_main(KeelExecState *exec);
void keel_reactor_unlink_waiter(KeelWaitToken *tok);
int32_t keel_reactor_step_cont(KeelRt *rt, KeelFrame *f);
void keel_reactor_cont_on_panic(KeelRt *rt, KeelFrame *f);
int32_t keel_reactor_sync_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                             const int32_t *args, int32_t argc, int32_t span_id, bool *handled);

/* Internal scheduler hooks for keel_reactor.c */
bool keel_sched_token_wake(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val);
void keel_sched_park_token(KeelRt *rt, KeelObjTask *task, KeelWaitToken *tok);
void keel_sched_park_yield(KeelRt *rt, KeelObjTask *task, KeelVal resume_val);

/* Internal C ABI scheduler helpers (keel_sched_ prefix keeps keel_rt_* allowlist untouched) */
bool keel_sched_init_consts(KeelRt *rt, KeelObjFailure **out_fail);
bool keel_sched_call_fn_vals(KeelRt *rt, int32_t fn_id, size_t arg_root_base, int32_t argc,
                             KeelVal *out_val, KeelObjFailure **out_fail);
void keel_sched_reset_call_state(KeelRt *rt);
void keel_sched_format_failure(const KeelRt *rt, const KeelObjFailure *fail, KeelStrBuf *out);

/* keel_simd.c — Portable 128-bit SIMD objects, unboxing/boxing, and fallback ops */
KeelObjSimd *keel_simd_alloc(KeelRt *rt, uint8_t kind, uint64_t lo, uint64_t hi);
void keel_simd_box_slot(KeelRt *rt, KeelFrame *frame, int32_t slot, int32_t kind, uint64_t lo, uint64_t hi);
void keel_simd_unbox(const KeelFrame *frame, int32_t slot, uint64_t *out_words);
const uint8_t *keel_simd_bytes_ptr(const KeelFrame *frame, int32_t bytes_slot, int64_t offset);
void keel_simd_append_show(KeelStrBuf *sb, const KeelObjSimd *s);
KeelVal keel_simd_show_val(KeelRt *rt, const KeelObjSimd *s);
int32_t keel_simd_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                     const int32_t *args, int32_t argc, int32_t span_id);

#endif /* KEEL_RT_INTERNAL_H */
