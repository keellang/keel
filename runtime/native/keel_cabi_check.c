#include "keel_cabi_check.h"

int32_t keel_cabi_check_rune(uint32_t r) {
    if (r > 0x10FFFFu) return 0;
    if (r >= 0xD800u && r <= 0xDFFFu) return 0;
    return 1;
}

int32_t keel_cabi_check_flex_align8(size_t min_struct_size,
                                    size_t field_offset,
                                    size_t count,
                                    size_t elem_size,
                                    size_t extra_bytes,
                                    size_t *out_aligned) {
    if (out_aligned == NULL) return 0;
    if (elem_size != 0u && count > (SIZE_MAX - field_offset) / elem_size) return 0;
    size_t body = count * elem_size;
    size_t sz = field_offset + body;
    if (extra_bytes > SIZE_MAX - sz) return 0;
    sz += extra_bytes;
    if (sz < min_struct_size) sz = min_struct_size;
    if (sz > SIZE_MAX - 7u) return 0;
    *out_aligned = (sz + 7u) & ~(size_t)7u;
    return 1;
}

int32_t keel_cabi_check_utf8(const uint8_t *data, size_t len) {
    if (len == 0u) return 1;
    if (data == NULL) return 0;
    size_t i = 0u;
    while (i < len) {
        uint8_t b0 = data[i];
        if (b0 < 0x80u) {
            i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (len - i < 2u) return 0;
            if ((data[i + 1u] & 0xC0u) != 0x80u) return 0;
            i += 2u;
        } else if (b0 == 0xE0u) {
            if (len - i < 3u) return 0;
            if (data[i + 1u] < 0xA0u || data[i + 1u] > 0xBFu) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            i += 3u;
        } else if ((b0 >= 0xE1u && b0 <= 0xECu) || (b0 >= 0xEEu && b0 <= 0xEFu)) {
            if (len - i < 3u) return 0;
            if ((data[i + 1u] & 0xC0u) != 0x80u) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            i += 3u;
        } else if (b0 == 0xEDu) {
            if (len - i < 3u) return 0;
            if (data[i + 1u] < 0x80u || data[i + 1u] > 0x9Fu) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            i += 3u;
        } else if (b0 == 0xF0u) {
            if (len - i < 4u) return 0;
            if (data[i + 1u] < 0x90u || data[i + 1u] > 0xBFu) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            if ((data[i + 3u] & 0xC0u) != 0x80u) return 0;
            i += 4u;
        } else if (b0 >= 0xF1u && b0 <= 0xF3u) {
            if (len - i < 4u) return 0;
            if ((data[i + 1u] & 0xC0u) != 0x80u) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            if ((data[i + 3u] & 0xC0u) != 0x80u) return 0;
            i += 4u;
        } else if (b0 == 0xF4u) {
            if (len - i < 4u) return 0;
            if (data[i + 1u] < 0x80u || data[i + 1u] > 0x8Fu) return 0;
            if ((data[i + 2u] & 0xC0u) != 0x80u) return 0;
            if ((data[i + 3u] & 0xC0u) != 0x80u) return 0;
            i += 4u;
        } else {
            return 0;
        }
    }
    return 1;
}

static int32_t cabi_check_fail(int32_t *out_err_code, int32_t code) {
    if (out_err_code != NULL) *out_err_code = code;
    return 0;
}

int32_t keel_cabi_check_module(const KeelModule *mod, int32_t *out_err_code) {
    if (out_err_code != NULL) *out_err_code = KEEL_CABI_MOD_OK;
    if (mod == NULL) return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_MODULE);
    if (mod->abi_version != KEEL_NATIVE_ABI_VERSION) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_ABI_MISMATCH);
    }
    if (mod->span_count < 0 || mod->span_count > KEEL_CABI_CHECK_MAX_SPANS) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_SPAN_COUNT);
    }
    if (mod->span_count > 0 && mod->spans == NULL) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_SPANS);
    }
    if (mod->schema_count < 0 || mod->schema_count > KEEL_CABI_CHECK_MAX_SCHEMAS) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_SCHEMA_COUNT);
    }
    if (mod->schema_count > 0 && mod->schemas == NULL) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_SCHEMAS);
    }
    int32_t i = 0;
    while (i < mod->schema_count) {
        const KeelSchema *sc = &mod->schemas[i];
        if (sc->name == NULL) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_SCHEMA_NAME);
        }
        if (sc->kind < KEEL_SCHEMA_RECORD || sc->kind > KEEL_SCHEMA_ENUM) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_SCHEMA_KIND);
        }
        if (sc->field_count < 0 || sc->field_count > KEEL_CABI_CHECK_MAX_FIELDS) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_FIELD_COUNT);
        }
        if (sc->field_count > 0) {
            if (sc->fields == NULL) {
                return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_FIELDS);
            }
            int32_t j = 0;
            while (j < sc->field_count) {
                if (sc->fields[j] == NULL) {
                    return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_FIELD_NAME);
                }
                j++;
            }
        }
        i++;
    }
    if (mod->fn_count < 0 || mod->fn_count > KEEL_CABI_CHECK_MAX_FNS) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_FN_COUNT);
    }
    if (mod->fn_count > 0 && mod->fns == NULL) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_FNS);
    }
    if ((size_t)mod->fn_count > SIZE_MAX / sizeof(KeelFnDesc)) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_FN_OVERFLOW);
    }
    i = 0;
    while (i < mod->fn_count) {
        const KeelFnDesc *fd = &mod->fns[i];
        if (fd->name == NULL || fd->step == NULL) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_FN_DESC);
        }
        if (fd->slot_count < 0 || fd->slot_count > KEEL_CABI_CHECK_MAX_SLOTS ||
            (size_t)fd->slot_count > SIZE_MAX / sizeof(KeelVal)) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_SLOT_COUNT);
        }
        if (fd->param_count < 0 || fd->param_count > fd->slot_count) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_PARAM_COUNT);
        }
        if (fd->entry_pc < 0) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_ENTRY_PC);
        }
        if (fd->param_count > 0) {
            if (fd->param_slots == NULL) {
                return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_PARAM_SLOTS);
            }
            int32_t j = 0;
            while (j < fd->param_count) {
                if (fd->param_slots[j] < 0 || fd->param_slots[j] >= fd->slot_count) {
                    return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_PARAM_SLOT_RANGE);
                }
                j++;
            }
        }
        i++;
    }
    if (mod->const_count < 0 || mod->const_count > KEEL_CABI_CHECK_MAX_CONSTS ||
        (size_t)mod->const_count > SIZE_MAX / sizeof(KeelVal)) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_CONST_COUNT);
    }
    if (mod->const_count > 0 && mod->consts == NULL) {
        return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_NULL_CONSTS);
    }
    i = 0;
    while (i < mod->const_count) {
        const KeelConstInit *ci = &mod->consts[i];
        if (ci->name == NULL) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_CONST_NAME);
        }
        if (ci->fn_id < 0 || ci->fn_id >= mod->fn_count) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_CONST_FN_ID);
        }
        if (mod->fns[ci->fn_id].param_count != 0) {
            return cabi_check_fail(out_err_code, KEEL_CABI_MOD_ERR_CONST_PARAM);
        }
        i++;
    }
    return 1;
}
