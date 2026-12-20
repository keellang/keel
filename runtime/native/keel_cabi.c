#include "keel_cabi.h"
#include "keel_cabi_check.h"
#include "keel_rt_internal.h"

#if !defined(__STDC_NO_ATOMICS__)
#include <stdatomic.h>
#define KEEL_CABI_HAS_C11_ATOMICS 1
#elif defined(_WIN32)
#include <windows.h>
#define KEEL_CABI_HAS_C11_ATOMICS 0
#else
#error "keel_cabi.c requires C11 <stdatomic.h> or Windows Interlocked intrinsics"
#endif

#define KEEL_CABI_INSTANCE_MAGIC 0x4B45454C43414231ULL /* "KEELCAB1" */

struct KeelInstance {
    uint64_t magic;
    const KeelModule *owner_mod;
    KeelRt *rt;
#if KEEL_CABI_HAS_C11_ATOMICS
    atomic_int in_call;
#else
    volatile LONG in_call;
#endif
    char *last_err;
    size_t last_err_len;
};

static bool cabi_try_acquire(KeelInstance *inst) {
#if KEEL_CABI_HAS_C11_ATOMICS
    int expected = 0;
    return atomic_compare_exchange_strong_explicit(
        &inst->in_call, &expected, 1, memory_order_acquire, memory_order_relaxed);
#else
    return InterlockedCompareExchange(&inst->in_call, 1, 0) == 0;
#endif
}

static void cabi_release(KeelInstance *inst) {
#if KEEL_CABI_HAS_C11_ATOMICS
    atomic_store_explicit(&inst->in_call, 0, memory_order_release);
#else
    InterlockedExchange(&inst->in_call, 0);
#endif
}

static bool cabi_handle_valid(const KeelModule *expected_mod, const KeelInstance *inst) {
    return inst != NULL && expected_mod != NULL && inst->magic == KEEL_CABI_INSTANCE_MAGIC &&
           inst->owner_mod == expected_mod && inst->rt != NULL;
}

static void cabi_clear_err(KeelInstance *inst) {
    if (!inst) return;
    free(inst->last_err);
    inst->last_err = NULL;
    inst->last_err_len = 0;
}

static bool cabi_alloc_bytes_buf(const uint8_t *src, size_t len, KeelCabiBytes *out) {
    if (!out) return false;
    out->data = NULL;
    out->len = 0;
    if (len == SIZE_MAX) return false;
    uint8_t *buf = (uint8_t *)malloc(len + 1u);
    if (!buf) return false;
    if (len > 0 && src != NULL) {
        memcpy(buf, src, len);
    }
    buf[len] = 0u;
    out->data = buf;
    out->len = (uint64_t)len;
    return true;
}

static bool cabi_set_err_mem(KeelInstance *inst, const char *data, size_t len) {
    if (!inst) return true;
    cabi_clear_err(inst);
    if (len == SIZE_MAX) return false;
    char *copy = (char *)malloc(len + 1u);
    if (!copy) return false;
    if (len > 0 && data != NULL) {
        memcpy(copy, data, len);
    }
    copy[len] = '\0';
    inst->last_err = copy;
    inst->last_err_len = len;
    return true;
}

static bool cabi_set_err_cstr(KeelInstance *inst, const char *msg) {
    if (!msg) {
        cabi_clear_err(inst);
        return true;
    }
    return cabi_set_err_mem(inst, msg, strlen(msg));
}

static int32_t cabi_fail(KeelInstance *inst, int32_t status, const char *msg) {
    return cabi_set_err_cstr(inst, msg) ? status : KEEL_CABI_ERR_OOM;
}

static void cabi_zero_out_result(int32_t ret_kind, void *out_result) {
    if (!out_result) return;
    switch ((KeelCabiRetKind)ret_kind) {
    case KEEL_CABI_RET_UNIT:
    case KEEL_CABI_RET_RESULT_UNIT:
        break;
    case KEEL_CABI_RET_BOOL:
    case KEEL_CABI_RET_RESULT_BOOL:
        *(uint8_t *)out_result = 0u;
        break;
    case KEEL_CABI_RET_INT:
    case KEEL_CABI_RET_RESULT_INT:
        *(int64_t *)out_result = 0;
        break;
    case KEEL_CABI_RET_FLOAT:
    case KEEL_CABI_RET_RESULT_FLOAT:
        *(double *)out_result = 0.0;
        break;
    case KEEL_CABI_RET_RUNE:
    case KEEL_CABI_RET_RESULT_RUNE:
        *(uint32_t *)out_result = 0u;
        break;
    case KEEL_CABI_RET_STRING:
    case KEEL_CABI_RET_BYTES:
    case KEEL_CABI_RET_RESULT_STRING:
    case KEEL_CABI_RET_RESULT_BYTES: {
        KeelCabiBytes *b = (KeelCabiBytes *)out_result;
        b->data = NULL;
        b->len = 0u;
        break;
    }
    }
}

static bool cabi_ret_needs_out(int32_t ret_kind) {
    return ret_kind != KEEL_CABI_RET_UNIT && ret_kind != KEEL_CABI_RET_RESULT_UNIT;
}

static bool cabi_ret_kind_valid(int32_t ret_kind) {
    return ret_kind >= KEEL_CABI_RET_UNIT && ret_kind <= KEEL_CABI_RET_RESULT_BYTES;
}

static int32_t cabi_marshal_scalar_out(KeelInstance *inst, KeelVal val, int32_t scalar_ret_kind,
                                       void *out_result) {
    switch ((KeelCabiRetKind)scalar_ret_kind) {
    case KEEL_CABI_RET_UNIT:
        if (val.tag != KEEL_VAL_UNIT) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Unit return value");
        }
        return KEEL_CABI_OK;
    case KEEL_CABI_RET_BOOL:
        if (val.tag != KEEL_VAL_BOOL) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Bool return value");
        }
        *(uint8_t *)out_result = val.payload ? 1u : 0u;
        return KEEL_CABI_OK;
    case KEEL_CABI_RET_INT:
        if (val.tag != KEEL_VAL_INT) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Int return value");
        }
        *(int64_t *)out_result = val.payload;
        return KEEL_CABI_OK;
    case KEEL_CABI_RET_FLOAT:
        if (val.tag != KEEL_VAL_FLOAT) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Float return value");
        }
        *(double *)out_result = keel_val_as_float(val);
        return KEEL_CABI_OK;
    case KEEL_CABI_RET_RUNE:
        if (val.tag != KEEL_VAL_RUNE) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Rune return value");
        }
        *(uint32_t *)out_result = (uint32_t)val.payload;
        return KEEL_CABI_OK;
    case KEEL_CABI_RET_STRING: {
        KeelObjHdr *h = keel_val_as_obj(val);
        if (!h || h->kind != KEEL_OBJ_STRING) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected String return value");
        }
        KeelObjString *s = (KeelObjString *)h;
        if (!cabi_alloc_bytes_buf((const uint8_t *)s->data, s->len, (KeelCabiBytes *)out_result)) {
            return cabi_fail(inst, KEEL_CABI_ERR_OOM, "out of memory allocating String return buffer");
        }
        return KEEL_CABI_OK;
    }
    case KEEL_CABI_RET_BYTES: {
        KeelObjHdr *h = keel_val_as_obj(val);
        if (!h || h->kind != KEEL_OBJ_BYTES) {
            return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Bytes return value");
        }
        KeelObjBytes *b = (KeelObjBytes *)h;
        /* Empty KeelObjBytes has b->buf == NULL; never evaluate b->buf->data + b->start when len == 0. */
        const uint8_t *src = NULL;
        if (b->len > 0) {
            if (!b->buf) {
                return cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH,
                                 "internal runtime error: non-empty Bytes with NULL buffer");
            }
            src = b->buf->data + b->start;
        }
        if (!cabi_alloc_bytes_buf(src, b->len, (KeelCabiBytes *)out_result)) {
            return cabi_fail(inst, KEEL_CABI_ERR_OOM, "out of memory allocating Bytes return buffer");
        }
        return KEEL_CABI_OK;
    }
    default:
        return cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "invalid scalar return kind");
    }
}

uint32_t keel_cabi_abi_version(void) {
    return KEEL_CABI_VERSION;
}

void keel_cabi_bytes_free(KeelCabiBytes *buf) {
    if (!buf) return;
    free(buf->data);
    buf->data = NULL;
    buf->len = 0u;
}

static const char *cabi_mod_err_msg(int32_t code) {
    switch ((KeelCabiModErr)code) {
    case KEEL_CABI_MOD_OK:                   return NULL;
    case KEEL_CABI_MOD_ERR_NULL_MODULE:      return "null KeelModule descriptor";
    case KEEL_CABI_MOD_ERR_ABI_MISMATCH:     return "KeelModule ABI version mismatch";
    case KEEL_CABI_MOD_ERR_SPAN_COUNT:       return "invalid KeelModule span_count";
    case KEEL_CABI_MOD_ERR_NULL_SPANS:       return "null KeelModule spans array";
    case KEEL_CABI_MOD_ERR_SCHEMA_COUNT:     return "invalid KeelModule schema_count";
    case KEEL_CABI_MOD_ERR_NULL_SCHEMAS:     return "null KeelModule schemas array";
    case KEEL_CABI_MOD_ERR_SCHEMA_NAME:      return "null schema name in KeelModule";
    case KEEL_CABI_MOD_ERR_SCHEMA_KIND:      return "invalid schema kind in KeelModule";
    case KEEL_CABI_MOD_ERR_FIELD_COUNT:      return "invalid schema field_count in KeelModule";
    case KEEL_CABI_MOD_ERR_NULL_FIELDS:      return "null schema fields array in KeelModule";
    case KEEL_CABI_MOD_ERR_FIELD_NAME:       return "null schema field name in KeelModule";
    case KEEL_CABI_MOD_ERR_FN_COUNT:         return "invalid KeelModule fn_count";
    case KEEL_CABI_MOD_ERR_NULL_FNS:         return "null KeelModule fns array";
    case KEEL_CABI_MOD_ERR_FN_OVERFLOW:      return "KeelModule fn_count overflows address space";
    case KEEL_CABI_MOD_ERR_FN_DESC:          return "null function name or step pointer in KeelModule";
    case KEEL_CABI_MOD_ERR_SLOT_COUNT:       return "invalid function slot_count in KeelModule";
    case KEEL_CABI_MOD_ERR_PARAM_COUNT:      return "invalid function param_count in KeelModule";
    case KEEL_CABI_MOD_ERR_ENTRY_PC:         return "invalid function entry_pc in KeelModule";
    case KEEL_CABI_MOD_ERR_NULL_PARAM_SLOTS: return "null function param_slots array in KeelModule";
    case KEEL_CABI_MOD_ERR_PARAM_SLOT_RANGE: return "out-of-range param_slots entry in KeelModule";
    case KEEL_CABI_MOD_ERR_CONST_COUNT:      return "invalid KeelModule const_count";
    case KEEL_CABI_MOD_ERR_NULL_CONSTS:      return "null KeelModule consts array";
    case KEEL_CABI_MOD_ERR_CONST_NAME:       return "null constant name in KeelModule";
    case KEEL_CABI_MOD_ERR_CONST_FN_ID:      return "out-of-range constant initializer fn_id in KeelModule";
    case KEEL_CABI_MOD_ERR_CONST_PARAM:      return "constant initializer function must take 0 parameters";
    }
    return "invalid KeelModule descriptor";
}

int32_t keel_cabi_instance_create(const KeelModule *mod,
                                  KeelInstance **out_inst,
                                  KeelCabiBytes *out_err) {
    if (out_err) {
        out_err->data = NULL;
        out_err->len = 0u;
    }
    if (!out_inst) return KEEL_CABI_ERR_INVALID_ARG;
    *out_inst = NULL;
    int32_t mod_err_code = KEEL_CABI_MOD_OK;
    if (!keel_cabi_check_module(mod, &mod_err_code)) {
        const char *mod_err = cabi_mod_err_msg(mod_err_code);
        if (out_err && mod_err) {
            if (!cabi_alloc_bytes_buf((const uint8_t *)mod_err, strlen(mod_err), out_err)) {
                return KEEL_CABI_ERR_OOM;
            }
        }
        return mod_err_code == KEEL_CABI_MOD_ERR_ABI_MISMATCH
            ? KEEL_CABI_ERR_ABI_MISMATCH
            : KEEL_CABI_ERR_INVALID_ARG;
    }

    KeelInstance *inst = (KeelInstance *)calloc(1u, sizeof(KeelInstance));
    if (!inst) return KEEL_CABI_ERR_OOM;

    KeelRt *rt = keel_rt_create(mod, 512, false);
    if (!rt) {
        free(inst);
        return KEEL_CABI_ERR_OOM;
    }
    rt->embedded_mode = true;
    rt->backtrace_enabled = true;
    rt->capture_output = false;

    KeelObjFailure *fail = NULL;
    if (!keel_sched_init_consts(rt, &fail)) {
        int32_t rc = KEEL_CABI_ERR_CTFE;
        if (out_err) {
            KeelStrBuf sb;
            keel_sb_init(&sb);
            keel_sched_format_failure(rt, fail, &sb);
            if (!cabi_alloc_bytes_buf((const uint8_t *)(sb.data ? sb.data : ""), sb.len, out_err)) {
                rc = KEEL_CABI_ERR_OOM;
            }
            keel_sb_free(&sb);
        }
        keel_rt_destroy(rt);
        free(inst);
        return rc;
    }
    keel_sched_reset_call_state(rt);

    inst->magic = KEEL_CABI_INSTANCE_MAGIC;
    inst->owner_mod = mod;
    inst->rt = rt;
#if KEEL_CABI_HAS_C11_ATOMICS
    atomic_init(&inst->in_call, 0);
#else
    inst->in_call = 0;
#endif
    *out_inst = inst;
    return KEEL_CABI_OK;
}

void keel_cabi_instance_destroy(const KeelModule *expected_mod, KeelInstance *inst) {
    if (!cabi_handle_valid(expected_mod, inst)) return;
    /* Invalidate magic before freeing to catch accidental reuse cleanly. */
    inst->magic = 0u;
    inst->owner_mod = NULL;
    cabi_clear_err(inst);
    keel_rt_destroy(inst->rt);
    inst->rt = NULL;
    free(inst);
}

int32_t keel_cabi_last_error(const KeelModule *expected_mod,
                             const KeelInstance *inst,
                             const char **out_ptr,
                             uint64_t *out_len) {
    if (out_ptr) *out_ptr = "";
    if (out_len) *out_len = 0u;
    if (!cabi_handle_valid(expected_mod, inst) || !out_ptr || !out_len) {
        return KEEL_CABI_ERR_INVALID_ARG;
    }
    if (inst->last_err && inst->last_err_len > 0) {
        *out_ptr = inst->last_err;
        *out_len = (uint64_t)inst->last_err_len;
    } else {
        *out_ptr = "";
        *out_len = 0u;
    }
    return KEEL_CABI_OK;
}

void keel_cabi_last_error_clear(const KeelModule *expected_mod, KeelInstance *inst) {
    if (!cabi_handle_valid(expected_mod, inst)) return;
    cabi_clear_err(inst);
}

int32_t keel_cabi_call(const KeelModule *expected_mod,
                       KeelInstance *inst,
                       const char *ir_fn_name,
                       const KeelCabiArg *args,
                       int32_t argc,
                       int32_t ret_kind,
                       void *out_result) {
    if (!cabi_ret_kind_valid(ret_kind)) {
        return KEEL_CABI_ERR_INVALID_ARG;
    }
    cabi_zero_out_result(ret_kind, out_result);
    if (!cabi_handle_valid(expected_mod, inst) || !ir_fn_name || argc < 0 ||
        (argc > 0 && !args) || (cabi_ret_needs_out(ret_kind) && !out_result)) {
        return KEEL_CABI_ERR_INVALID_ARG;
    }

    if (!cabi_try_acquire(inst)) {
        /* Never touch inst->last_err while another call owns the instance. */
        return KEEL_CABI_ERR_BUSY;
    }

    int32_t status = KEEL_CABI_OK;
    KeelRt *rt = inst->rt;
    /* Retain previous error buffer until validation & argument marshaling complete,
     * so feeding a borrowed last_error() pointer back into a String arg cannot UAF. */
    char *prev_err = inst->last_err;
    inst->last_err = NULL;
    inst->last_err_len = 0;

    /* 1. Validate all arguments (bounds, allocation overflow, UTF-8/Rune) BEFORE any Keel allocation. */
    for (int32_t i = 0; i < argc; i++) {
        const KeelCabiArg *a = &args[i];
        switch ((KeelCabiArgKind)a->kind) {
        case KEEL_CABI_ARG_BOOL:
        case KEEL_CABI_ARG_INT:
        case KEEL_CABI_ARG_FLOAT:
            break;
        case KEEL_CABI_ARG_RUNE: {
            if (!keel_cabi_check_rune(a->v.r)) {
                status = cabi_fail(inst, KEEL_CABI_ERR_UTF8, "invalid Unicode scalar value in Rune argument");
                goto epilogue;
            }
            break;
        }
        case KEEL_CABI_ARG_STRING: {
            uint64_t ulen = a->v.buf.len;
            if (ulen > 0 && !a->v.buf.ptr) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "null pointer with non-zero length in String argument");
                goto epilogue;
            }
            if (ulen > (uint64_t)SIZE_MAX) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "String argument length exceeds platform address space");
                goto epilogue;
            }
            size_t aligned = 0;
            if (!keel_cabi_check_flex_align8(sizeof(KeelObjString), offsetof(KeelObjString, data),
                                             (size_t)ulen, 1u, 1u, &aligned)) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "String argument length overflows runtime object size");
                goto epilogue;
            }
            if (ulen > 0 && !keel_cabi_check_utf8((const uint8_t *)a->v.buf.ptr, (size_t)ulen)) {
                status = cabi_fail(inst, KEEL_CABI_ERR_UTF8, "invalid UTF-8 sequence in String argument");
                goto epilogue;
            }
            break;
        }
        case KEEL_CABI_ARG_BYTES: {
            uint64_t ulen = a->v.buf.len;
            if (ulen > 0 && !a->v.buf.ptr) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "null pointer with non-zero length in Bytes argument");
                goto epilogue;
            }
            if (ulen > (uint64_t)SIZE_MAX) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "Bytes argument length exceeds platform address space");
                goto epilogue;
            }
            size_t aligned = 0;
            if (!keel_cabi_check_flex_align8(sizeof(KeelObjByteBuf), offsetof(KeelObjByteBuf, data),
                                             (size_t)ulen, 1u, 0u, &aligned)) {
                status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "Bytes argument length overflows runtime object size");
                goto epilogue;
            }
            break;
        }
        default:
            status = cabi_fail(inst, KEEL_CABI_ERR_INVALID_ARG, "invalid argument kind");
            goto epilogue;
        }
    }

    /* 2. Function lookup & arity validation */
    int32_t fn_id = keel_find_fn_by_name(rt, ir_fn_name);
    if (fn_id < 0) {
        status = cabi_fail(inst, KEEL_CABI_ERR_NOT_FOUND, "exported function not found in module");
        goto epilogue;
    }
    if (rt->mod->fns[fn_id].param_count != argc) {
        status = cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "exported function parameter count mismatch");
        goto epilogue;
    }

    /* 3. Marshal arguments onto rt->temp_roots (each object rooted immediately after allocation). */
    size_t arg_root_base = rt->temp_root_count;
    for (int32_t i = 0; i < argc; i++) {
        const KeelCabiArg *a = &args[i];
        KeelVal kv = keel_val_unit();
        switch ((KeelCabiArgKind)a->kind) {
        case KEEL_CABI_ARG_BOOL:
            kv = keel_val_bool(a->v.b != 0u);
            break;
        case KEEL_CABI_ARG_INT:
            kv = keel_val_int(a->v.i);
            break;
        case KEEL_CABI_ARG_FLOAT:
            kv = keel_val_float(a->v.f);
            break;
        case KEEL_CABI_ARG_RUNE:
            kv = keel_val_rune((int64_t)a->v.r);
            break;
        case KEEL_CABI_ARG_STRING: {
            const char *sptr = a->v.buf.len > 0 ? (const char *)a->v.buf.ptr : "";
            KeelObjString *str = keel_alloc_string(rt, sptr, (size_t)a->v.buf.len);
            kv = keel_val_obj(&str->hdr);
            break;
        }
        case KEEL_CABI_ARG_BYTES: {
            const uint8_t *bptr = a->v.buf.len > 0 ? (const uint8_t *)a->v.buf.ptr : NULL;
            KeelObjBytes *bytes = keel_alloc_bytes_copy(rt, bptr, (size_t)a->v.buf.len);
            kv = keel_val_obj(&bytes->hdr);
            break;
        }
        }
        (void)keel_gc_root_push(rt, kv);
    }

    /* 4. Execute through cooperative scheduler (reads rooted args by index).
     * Arguments have now been copied into the Keel heap, so prev_err can safely be freed. */
    free(prev_err);
    prev_err = NULL;
    KeelVal ret_val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = keel_sched_call_fn_vals(rt, fn_id, arg_root_base, argc, &ret_val, &fail);
    if (!ok) {
        KeelStrBuf sb;
        keel_sb_init(&sb);
        keel_sched_format_failure(rt, fail, &sb);
        bool stored = cabi_set_err_mem(inst, sb.data ? sb.data : "panic", sb.data ? sb.len : 5u);
        keel_sb_free(&sb);
        status = stored ? KEEL_CABI_ERR_PANIC : KEEL_CABI_ERR_OOM;
        goto epilogue;
    }

    /* 5. Marshal return value out to C-heap / caller out-pointer (zero Keel GC allocs here). */
    if (ret_kind >= KEEL_CABI_RET_RESULT_UNIT && ret_kind <= KEEL_CABI_RET_RESULT_BYTES) {
        KeelObjHdr *h = keel_val_as_obj(ret_val);
        if (!h || h->kind != KEEL_OBJ_VARIANT) {
            status = cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "type mismatch: expected Result variant return value");
            goto epilogue;
        }
        KeelObjVariant *var = (KeelObjVariant *)h;
        if (strcmp(var->tag, "Ok") == 0 && var->len >= 1) {
            int32_t inner_kind = ret_kind - KEEL_CABI_RET_RESULT_UNIT;
            status = cabi_marshal_scalar_out(inst, var->items[0], inner_kind, out_result);
        } else if (strcmp(var->tag, "Err") == 0 && var->len >= 1) {
            KeelObjHdr *eh = keel_val_as_obj(var->items[0]);
            if (eh && eh->kind == KEEL_OBJ_STRING) {
                KeelObjString *es = (KeelObjString *)eh;
                status = cabi_set_err_mem(inst, es->data, es->len)
                    ? KEEL_CABI_ERR_RESULT
                    : KEEL_CABI_ERR_OOM;
            } else {
                status = cabi_fail(inst, KEEL_CABI_ERR_RESULT, "Result.Err payload is not a String");
            }
        } else {
            status = cabi_fail(inst, KEEL_CABI_ERR_TYPE_MISMATCH, "invalid Result variant tag");
        }
    } else {
        status = cabi_marshal_scalar_out(inst, ret_val, ret_kind, out_result);
    }

epilogue:
    free(prev_err);
    keel_sched_reset_call_state(rt);
    cabi_release(inst);
    return status;
}
