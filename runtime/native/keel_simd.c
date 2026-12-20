#pragma STDC FP_CONTRACT OFF

#include "keel_rt_internal.h"

#define KEEL_SIMD_QNAN_BITS UINT64_C(0x7ff8000000000000)

static inline uint64_t f64_to_bits(double d) {
    uint64_t u = 0;
    memcpy(&u, &d, sizeof(u));
    return u;
}

static inline double bits_to_f64(uint64_t u) {
    double d = 0.0;
    memcpy(&d, &u, sizeof(d));
    return d;
}

static inline uint8_t u8_get(uint64_t lo, uint64_t hi, int idx) {
    int i = idx & 15;
    uint64_t w = (i < 8) ? lo : hi;
    return (uint8_t)((w >> ((i & 7) * 8)) & 0xffULL);
}

static inline void u8_set(uint64_t *lo, uint64_t *hi, int idx, uint8_t val) {
    int i = idx & 15;
    int sh = (i & 7) * 8;
    uint64_t mask = ~(UINT64_C(0xff) << sh);
    uint64_t put = ((uint64_t)val) << sh;
    if (i < 8) {
        *lo = (*lo & mask) | put;
    } else {
        *hi = (*hi & mask) | put;
    }
}

static inline int32_t i32_get(uint64_t lo, uint64_t hi, int idx) {
    int i = idx & 3;
    uint64_t w = (i < 2) ? lo : hi;
    uint32_t u = (uint32_t)((w >> ((i & 1) * 32)) & 0xffffffffULL);
    int32_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline void i32_set(uint64_t *lo, uint64_t *hi, int idx, int32_t val) {
    int i = idx & 3;
    int sh = (i & 1) * 32;
    uint32_t u = 0;
    memcpy(&u, &val, sizeof(u));
    uint64_t mask = ~(UINT64_C(0xffffffff) << sh);
    uint64_t put = ((uint64_t)u) << sh;
    if (i < 2) {
        *lo = (*lo & mask) | put;
    } else {
        *hi = (*hi & mask) | put;
    }
}

static inline int64_t u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint64_t i64_to_u64(int64_t s) {
    uint64_t u = 0;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int32_t asr32(int32_t x, unsigned sh) {
    if (sh == 0) return x;
    uint32_t ux = (uint32_t)x;
    return x >= 0 ? (int32_t)(ux >> sh) : (int32_t)(~((~ux) >> sh));
}

static inline int64_t asr64(int64_t x, unsigned sh) {
    if (sh == 0) return x;
    uint64_t ux = i64_to_u64(x);
    return x >= 0 ? u64_to_i64(ux >> sh) : u64_to_i64(~((~ux) >> sh));
}

KeelObjSimd *keel_simd_alloc(KeelRt *rt, uint8_t kind, uint64_t lo, uint64_t hi) {
    KeelObjSimd *obj = (KeelObjSimd *)keel_gc_alloc_young(rt, KEEL_OBJ_SIMD, sizeof(KeelObjSimd));
    obj->simd_kind = kind;
    obj->lo = lo;
    obj->hi = hi;
    return obj;
}

void keel_simd_box_slot(KeelRt *rt, KeelFrame *frame, int32_t slot, int32_t kind, uint64_t lo, uint64_t hi) {
    KeelObjSimd *obj = keel_simd_alloc(rt, (uint8_t)kind, lo, hi);
    KeelVal val = keel_val_obj(&obj->hdr);
    if (slot < 0) {
        frame->hdr.result = val;
    } else {
        frame->hdr.slots[slot] = val;
    }
}

void keel_simd_unbox(const KeelFrame *frame, int32_t slot, uint64_t *out_words) {
    const KeelObjSimd *s = (const KeelObjSimd *)keel_val_as_obj(frame->hdr.slots[slot]);
    out_words[0] = s->lo;
    out_words[1] = s->hi;
}

const uint8_t *keel_simd_bytes_ptr(const KeelFrame *frame, int32_t bytes_slot, int64_t offset) {
    KeelObjByteBuf *buf = NULL;
    size_t start = 0;
    size_t len = 0;
    if (!keel_get_byte_view(frame->hdr.slots[bytes_slot], &buf, &start, &len)) return NULL;
    if (offset < 0 || (uint64_t)offset > (uint64_t)len || ((uint64_t)len - (uint64_t)offset) < 16ULL) {
        return NULL;
    }
    if (!buf) return NULL;
    return buf->data + start + (size_t)offset;
}

void keel_simd_append_show(KeelStrBuf *sb, const KeelObjSimd *s) {
    char tmp[64];
    switch ((KeelSimdKind)s->simd_kind) {
    case KEEL_SIMD_U8X16:
        keel_sb_append_str(sb, "U8x16(");
        for (int i = 0; i < 16; i++) {
            if (i > 0) keel_sb_append_str(sb, ", ");
            int n = snprintf(tmp, sizeof(tmp), "%u", (unsigned)u8_get(s->lo, s->hi, i));
            keel_sb_append_mem(sb, tmp, (size_t)n);
        }
        keel_sb_append_char(sb, ')');
        break;
    case KEEL_SIMD_I32X4:
        keel_sb_append_str(sb, "I32x4(");
        for (int i = 0; i < 4; i++) {
            if (i > 0) keel_sb_append_str(sb, ", ");
            int n = snprintf(tmp, sizeof(tmp), "%" PRId32, i32_get(s->lo, s->hi, i));
            keel_sb_append_mem(sb, tmp, (size_t)n);
        }
        keel_sb_append_char(sb, ')');
        break;
    case KEEL_SIMD_I64X2: {
        int n = snprintf(tmp, sizeof(tmp), "I64x2(%" PRId64 ", %" PRId64 ")",
                         u64_to_i64(s->lo), u64_to_i64(s->hi));
        keel_sb_append_mem(sb, tmp, (size_t)n);
        break;
    }
    case KEEL_SIMD_F64X2:
        keel_sb_append_str(sb, "F64x2(");
        keel_format_float(bits_to_f64(s->lo), tmp, sizeof(tmp));
        keel_sb_append_str(sb, tmp);
        keel_sb_append_str(sb, ", ");
        keel_format_float(bits_to_f64(s->hi), tmp, sizeof(tmp));
        keel_sb_append_str(sb, tmp);
        keel_sb_append_char(sb, ')');
        break;
    }
}

KeelVal keel_simd_show_val(KeelRt *rt, const KeelObjSimd *s) {
    KeelStrBuf sb;
    keel_sb_init(&sb);
    keel_simd_append_show(&sb, s);
    KeelObjString *str = keel_alloc_string(rt, sb.data ? sb.data : "", sb.len);
    keel_sb_free(&sb);
    return keel_val_obj(&str->hdr);
}

static bool get_simd(KeelVal v, uint8_t kind, const KeelObjSimd **out) {
    KeelObjHdr *o = keel_val_as_obj(v);
    if (!o || o->kind != KEEL_OBJ_SIMD) return false;
    const KeelObjSimd *s = (const KeelObjSimd *)o;
    if (s->simd_kind != kind) return false;
    *out = s;
    return true;
}

static uint64_t f64_min_bits(double a, double b) {
    if (isnan(a) || isnan(b)) return KEEL_SIMD_QNAN_BITS;
    if (a == 0.0 && b == 0.0) {
        return (signbit(a) || signbit(b)) ? f64_to_bits(-0.0) : 0ULL;
    }
    return f64_to_bits(a < b ? a : b);
}

static uint64_t f64_max_bits(double a, double b) {
    if (isnan(a) || isnan(b)) return KEEL_SIMD_QNAN_BITS;
    if (a == 0.0 && b == 0.0) {
        return (signbit(a) && signbit(b)) ? f64_to_bits(-0.0) : 0ULL;
    }
    return f64_to_bits(a > b ? a : b);
}

static uint64_t f64_sqrt_bits(double a) {
    double r = sqrt(a);
    return isnan(r) ? KEEL_SIMD_QNAN_BITS : f64_to_bits(r);
}

static int32_t ret_simd(KeelRt *rt, KeelFrame *frame, int32_t dst, uint8_t kind, uint64_t lo, uint64_t hi) {
    KeelObjSimd *obj = keel_simd_alloc(rt, kind, lo, hi);
    frame->hdr.slots[dst] = keel_val_obj(&obj->hdr);
    return KEEL_OK;
}

int32_t keel_simd_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                     const int32_t *args, int32_t argc, int32_t span_id) {
    const char *dot = strchr(op, '.');
    if (!dot) return keel_raise_fatal_span_id(rt, "invalid verified IR: SimdOp", span_id);
    size_t plen = (size_t)(dot - op);
    const char *method = dot + 1;
    uint8_t kind = 0;
    if (plen == 5 && memcmp(op, "u8x16", 5) == 0) kind = KEEL_SIMD_U8X16;
    else if (plen == 5 && memcmp(op, "i32x4", 5) == 0) kind = KEEL_SIMD_I32X4;
    else if (plen == 5 && memcmp(op, "i64x2", 5) == 0) kind = KEEL_SIMD_I64X2;
    else if (plen == 5 && memcmp(op, "f64x2", 5) == 0) kind = KEEL_SIMD_F64X2;
    else return keel_raise_fatal_span_id(rt, "invalid verified IR: SimdOp", span_id);

    if (strcmp(method, "load_bytes") == 0 || strcmp(method, "load_slice") == 0) {
        if (argc != 2 || frame->hdr.slots[args[1]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: load_bytes", span_id);
        }
        int64_t off = frame->hdr.slots[args[1]].payload;
        KeelObjByteBuf *buf = NULL;
        size_t start = 0, len = 0;
        if (!keel_get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: load_bytes", span_id);
        }
        if (off < 0 || (uint64_t)off > (uint64_t)len || ((uint64_t)len - (uint64_t)off) < 16ULL || !buf) {
            return keel_raise_panic(rt, frame, "index out of bounds", span_id);
        }
        uint64_t lo = 0, hi = 0;
        memcpy(&lo, buf->data + start + (size_t)off, 8);
        memcpy(&hi, buf->data + start + (size_t)off + 8, 8);
        return ret_simd(rt, frame, dst, kind, lo, hi);
    }

    if (strcmp(method, "from_bits") == 0) {
        const KeelObjSimd *s = NULL;
        if (argc != 1 || !get_simd(frame->hdr.slots[args[0]], KEEL_SIMD_I64X2, &s)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: from_bits", span_id);
        }
        return ret_simd(rt, frame, dst, KEEL_SIMD_F64X2, s->lo, s->hi);
    }

    if (strcmp(method, "splat") == 0) {
        if (argc != 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: splat", span_id);
        KeelVal v0 = frame->hdr.slots[args[0]];
        uint64_t lo = 0, hi = 0;
        if (kind == KEEL_SIMD_U8X16) {
            uint64_t b = (uint64_t)(v0.payload & 0xff);
            for (int i = 0; i < 8; i++) lo |= (b << (i * 8));
            hi = lo;
        } else if (kind == KEEL_SIMD_I32X4) {
            uint64_t x = (uint64_t)(v0.payload & 0xffffffffLL);
            lo = x | (x << 32);
            hi = lo;
        } else if (kind == KEEL_SIMD_I64X2) {
            lo = i64_to_u64(v0.payload);
            hi = lo;
        } else {
            lo = i64_to_u64(v0.payload);
            hi = lo;
        }
        return ret_simd(rt, frame, dst, kind, lo, hi);
    }

    if (strcmp(method, "from_lanes") == 0) {
        uint64_t lo = 0, hi = 0;
        if (kind == KEEL_SIMD_U8X16 && argc == 16) {
            for (int i = 0; i < 8; i++) {
                lo |= ((uint64_t)(frame->hdr.slots[args[i]].payload & 0xff)) << (i * 8);
                hi |= ((uint64_t)(frame->hdr.slots[args[8 + i]].payload & 0xff)) << (i * 8);
            }
        } else if (kind == KEEL_SIMD_I32X4 && argc == 4) {
            lo = ((uint64_t)(frame->hdr.slots[args[0]].payload & 0xffffffffLL)) |
                 (((uint64_t)(frame->hdr.slots[args[1]].payload & 0xffffffffLL)) << 32);
            hi = ((uint64_t)(frame->hdr.slots[args[2]].payload & 0xffffffffLL)) |
                 (((uint64_t)(frame->hdr.slots[args[3]].payload & 0xffffffffLL)) << 32);
        } else if ((kind == KEEL_SIMD_I64X2 || kind == KEEL_SIMD_F64X2) && argc == 2) {
            lo = i64_to_u64(frame->hdr.slots[args[0]].payload);
            hi = i64_to_u64(frame->hdr.slots[args[1]].payload);
        } else {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: from_lanes", span_id);
        }
        return ret_simd(rt, frame, dst, kind, lo, hi);
    }

    const KeelObjSimd *sa = NULL;
    if (argc < 1 || !get_simd(frame->hdr.slots[args[0]], kind, &sa)) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: SimdOp", span_id);
    }
    uint64_t lo = sa->lo, hi = sa->hi;

    if (strcmp(method, "to_bytes") == 0 && argc == 1) {
        uint8_t raw[16];
        memcpy(raw, &lo, 8);
        memcpy(raw + 8, &hi, 8);
        KeelObjBytes *b = keel_alloc_bytes_copy(rt, raw, 16);
        frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
        return KEEL_OK;
    }
    if (strcmp(method, "to_u8x16") == 0 && argc == 1) return ret_simd(rt, frame, dst, KEEL_SIMD_U8X16, lo, hi);
    if (strcmp(method, "to_i32x4") == 0 && argc == 1) return ret_simd(rt, frame, dst, KEEL_SIMD_I32X4, lo, hi);
    if ((strcmp(method, "to_i64x2") == 0 || strcmp(method, "to_bits") == 0) && argc == 1) {
        return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, lo, hi);
    }
    if (strcmp(method, "to_f64x2") == 0 && argc == 1) return ret_simd(rt, frame, dst, KEEL_SIMD_F64X2, lo, hi);
    if (strcmp(method, "not") == 0 && argc == 1) return ret_simd(rt, frame, dst, kind, ~lo, ~hi);

    if (strcmp(method, "and") == 0 || strcmp(method, "or") == 0 || strcmp(method, "xor") == 0) {
        const KeelObjSimd *sb = NULL;
        if (argc != 2 || !get_simd(frame->hdr.slots[args[1]], kind, &sb)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: SimdOp", span_id);
        }
        if (method[0] == 'a') return ret_simd(rt, frame, dst, kind, lo & sb->lo, hi & sb->hi);
        if (method[0] == 'o') return ret_simd(rt, frame, dst, kind, lo | sb->lo, hi | sb->hi);
        return ret_simd(rt, frame, dst, kind, lo ^ sb->lo, hi ^ sb->hi);
    }
    if (strcmp(method, "bitselect") == 0) {
        const KeelObjSimd *sb = NULL, *sc = NULL;
        if (argc != 3 || !get_simd(frame->hdr.slots[args[1]], kind, &sb) ||
            !get_simd(frame->hdr.slots[args[2]], kind, &sc)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: bitselect", span_id);
        }
        return ret_simd(rt, frame, dst, kind, (lo & sb->lo) | ((~lo) & sc->lo), (hi & sb->hi) | ((~hi) & sc->hi));
    }

    if (strcmp(method, "extract") == 0 && argc == 2) {
        int idx = (int)frame->hdr.slots[args[1]].payload;
        if (kind == KEEL_SIMD_U8X16) frame->hdr.slots[dst] = keel_val_int((int64_t)u8_get(lo, hi, idx));
        else if (kind == KEEL_SIMD_I32X4) frame->hdr.slots[dst] = keel_val_int((int64_t)i32_get(lo, hi, idx));
        else if (kind == KEEL_SIMD_I64X2) frame->hdr.slots[dst] = keel_val_int(u64_to_i64((idx & 1) == 0 ? lo : hi));
        else frame->hdr.slots[dst] = keel_val_float(bits_to_f64((idx & 1) == 0 ? lo : hi));
        return KEEL_OK;
    }
    if (strcmp(method, "replace") == 0 && argc == 3) {
        int idx = (int)frame->hdr.slots[args[1]].payload;
        KeelVal nv = frame->hdr.slots[args[2]];
        if (kind == KEEL_SIMD_U8X16) u8_set(&lo, &hi, idx, (uint8_t)(nv.payload & 0xff));
        else if (kind == KEEL_SIMD_I32X4) i32_set(&lo, &hi, idx, (int32_t)(nv.payload & 0xffffffffLL));
        else {
            if ((idx & 1) == 0) lo = i64_to_u64(nv.payload);
            else hi = i64_to_u64(nv.payload);
        }
        return ret_simd(rt, frame, dst, kind, lo, hi);
    }

    if (kind == KEEL_SIMD_U8X16) {
        if (strcmp(method, "sum_u64") == 0 || strcmp(method, "wrapping_sum") == 0) {
            int64_t sum = 0;
            for (int i = 0; i < 16; i++) sum += (int64_t)u8_get(lo, hi, i);
            frame->hdr.slots[dst] = keel_val_int(method[0] == 'w' ? (sum & 0xff) : sum);
            return KEEL_OK;
        }
        if (strcmp(method, "shl") == 0 || strcmp(method, "shr") == 0) {
            unsigned sh = (unsigned)(frame->hdr.slots[args[1]].payload & 7);
            uint64_t nlo = 0, nhi = 0;
            for (int i = 0; i < 16; i++) {
                uint8_t x = u8_get(lo, hi, i);
                uint8_t r = (method[2] == 'l') ? (uint8_t)((x << sh) & 0xffU) : (uint8_t)((x >> sh) & 0xffU);
                u8_set(&nlo, &nhi, i, r);
            }
            return ret_simd(rt, frame, dst, kind, nlo, nhi);
        }
        const KeelObjSimd *sb = NULL;
        if (argc != 2 || !get_simd(frame->hdr.slots[args[1]], kind, &sb)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: u8x16", span_id);
        }
        uint64_t nlo = 0, nhi = 0;
        for (int i = 0; i < 16; i++) {
            uint8_t a = u8_get(lo, hi, i), b = u8_get(sb->lo, sb->hi, i);
            uint8_t r = 0;
            if (strcmp(method, "add") == 0) r = (uint8_t)(a + b);
            else if (strcmp(method, "sub") == 0) r = (uint8_t)(a - b);
            else if (strcmp(method, "mul") == 0) r = (uint8_t)(a * b);
            else if (strcmp(method, "sat_add") == 0) { unsigned s = (unsigned)a + (unsigned)b; r = s > 255U ? 255U : (uint8_t)s; }
            else if (strcmp(method, "sat_sub") == 0) r = (a >= b) ? (uint8_t)(a - b) : 0U;
            else if (strcmp(method, "min") == 0) r = a < b ? a : b;
            else if (strcmp(method, "max") == 0) r = a > b ? a : b;
            else if (strcmp(method, "eq_mask") == 0) r = a == b ? 0xffU : 0U;
            else if (strcmp(method, "lt_mask") == 0) r = a < b ? 0xffU : 0U;
            else if (strcmp(method, "le_mask") == 0) r = a <= b ? 0xffU : 0U;
            else if (strcmp(method, "gt_mask") == 0) r = a > b ? 0xffU : 0U;
            else if (strcmp(method, "ge_mask") == 0) r = a >= b ? 0xffU : 0U;
            else return keel_raise_fatal_span_id(rt, "invalid verified IR: u8x16", span_id);
            u8_set(&nlo, &nhi, i, r);
        }
        return ret_simd(rt, frame, dst, kind, nlo, nhi);
    }

    if (kind == KEEL_SIMD_I32X4) {
        if (strcmp(method, "wrapping_sum") == 0 || strcmp(method, "sum_i64") == 0) {
            if (method[0] == 'w') {
                uint32_t acc = 0;
                for (int i = 0; i < 4; i++) acc += (uint32_t)i32_get(lo, hi, i);
                int32_t s = 0;
                memcpy(&s, &acc, sizeof(s));
                frame->hdr.slots[dst] = keel_val_int((int64_t)s);
            } else {
                int64_t acc = 0;
                for (int i = 0; i < 4; i++) acc += (int64_t)i32_get(lo, hi, i);
                frame->hdr.slots[dst] = keel_val_int(acc);
            }
            return KEEL_OK;
        }
        if (strcmp(method, "neg") == 0) {
            uint64_t nlo = 0, nhi = 0;
            for (int i = 0; i < 4; i++) {
                uint32_t r = 0U - (uint32_t)i32_get(lo, hi, i);
                int32_t sr = 0; memcpy(&sr, &r, sizeof(sr));
                i32_set(&nlo, &nhi, i, sr);
            }
            return ret_simd(rt, frame, dst, kind, nlo, nhi);
        }
        if (strcmp(method, "shl") == 0 || strcmp(method, "shr") == 0 || strcmp(method, "ushr") == 0) {
            unsigned sh = (unsigned)(frame->hdr.slots[args[1]].payload & 31);
            uint64_t nlo = 0, nhi = 0;
            for (int i = 0; i < 4; i++) {
                int32_t a = i32_get(lo, hi, i);
                int32_t r = 0;
                if (method[0] == 'u') { uint32_t ur = ((uint32_t)a) >> sh; memcpy(&r, &ur, sizeof(r)); }
                else if (method[2] == 'l') { uint32_t ur = ((uint32_t)a) << sh; memcpy(&r, &ur, sizeof(r)); }
                else r = asr32(a, sh);
                i32_set(&nlo, &nhi, i, r);
            }
            return ret_simd(rt, frame, dst, kind, nlo, nhi);
        }
        const KeelObjSimd *sb = NULL;
        if (argc != 2 || !get_simd(frame->hdr.slots[args[1]], kind, &sb)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: i32x4", span_id);
        }
        uint64_t nlo = 0, nhi = 0;
        for (int i = 0; i < 4; i++) {
            int32_t a = i32_get(lo, hi, i), b = i32_get(sb->lo, sb->hi, i);
            int32_t r = 0;
            if (strcmp(method, "add") == 0) { uint32_t ur = (uint32_t)a + (uint32_t)b; memcpy(&r, &ur, sizeof(r)); }
            else if (strcmp(method, "sub") == 0) { uint32_t ur = (uint32_t)a - (uint32_t)b; memcpy(&r, &ur, sizeof(r)); }
            else if (strcmp(method, "mul") == 0) { uint32_t ur = (uint32_t)a * (uint32_t)b; memcpy(&r, &ur, sizeof(r)); }
            else if (strcmp(method, "sat_add") == 0) {
                int64_t s = (int64_t)a + (int64_t)b;
                r = s < INT32_MIN ? INT32_MIN : (s > INT32_MAX ? INT32_MAX : (int32_t)s);
            } else if (strcmp(method, "sat_sub") == 0) {
                int64_t s = (int64_t)a - (int64_t)b;
                r = s < INT32_MIN ? INT32_MIN : (s > INT32_MAX ? INT32_MAX : (int32_t)s);
            } else if (strcmp(method, "min") == 0) r = a < b ? a : b;
            else if (strcmp(method, "max") == 0) r = a > b ? a : b;
            else if (strcmp(method, "eq_mask") == 0) r = a == b ? -1 : 0;
            else if (strcmp(method, "lt_mask") == 0) r = a < b ? -1 : 0;
            else if (strcmp(method, "le_mask") == 0) r = a <= b ? -1 : 0;
            else if (strcmp(method, "gt_mask") == 0) r = a > b ? -1 : 0;
            else if (strcmp(method, "ge_mask") == 0) r = a >= b ? -1 : 0;
            else return keel_raise_fatal_span_id(rt, "invalid verified IR: i32x4", span_id);
            i32_set(&nlo, &nhi, i, r);
        }
        return ret_simd(rt, frame, dst, kind, nlo, nhi);
    }

    if (kind == KEEL_SIMD_I64X2) {
        if (strcmp(method, "wrapping_sum") == 0) {
            frame->hdr.slots[dst] = keel_val_int(u64_to_i64(lo + hi));
            return KEEL_OK;
        }
        if (strcmp(method, "neg") == 0) return ret_simd(rt, frame, dst, kind, 0ULL - lo, 0ULL - hi);
        if (strcmp(method, "shl") == 0 || strcmp(method, "shr") == 0 || strcmp(method, "ushr") == 0) {
            unsigned sh = (unsigned)(frame->hdr.slots[args[1]].payload & 63);
            uint64_t nlo = 0, nhi = 0;
            if (method[0] == 'u') { nlo = lo >> sh; nhi = hi >> sh; }
            else if (method[2] == 'l') { nlo = lo << sh; nhi = hi << sh; }
            else { nlo = i64_to_u64(asr64(u64_to_i64(lo), sh)); nhi = i64_to_u64(asr64(u64_to_i64(hi), sh)); }
            return ret_simd(rt, frame, dst, kind, nlo, nhi);
        }
        const KeelObjSimd *sb = NULL;
        if (argc != 2 || !get_simd(frame->hdr.slots[args[1]], kind, &sb)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: i64x2", span_id);
        }
        int64_t a0 = u64_to_i64(lo), a1 = u64_to_i64(hi);
        int64_t b0 = u64_to_i64(sb->lo), b1 = u64_to_i64(sb->hi);
        uint64_t nlo = 0, nhi = 0;
        if (strcmp(method, "add") == 0) { nlo = lo + sb->lo; nhi = hi + sb->hi; }
        else if (strcmp(method, "sub") == 0) { nlo = lo - sb->lo; nhi = hi - sb->hi; }
        else if (strcmp(method, "mul") == 0) { nlo = lo * sb->lo; nhi = hi * sb->hi; }
        else if (strcmp(method, "eq_mask") == 0) { nlo = a0 == b0 ? UINT64_MAX : 0ULL; nhi = a1 == b1 ? UINT64_MAX : 0ULL; }
        else if (strcmp(method, "lt_mask") == 0) { nlo = a0 < b0 ? UINT64_MAX : 0ULL; nhi = a1 < b1 ? UINT64_MAX : 0ULL; }
        else if (strcmp(method, "le_mask") == 0) { nlo = a0 <= b0 ? UINT64_MAX : 0ULL; nhi = a1 <= b1 ? UINT64_MAX : 0ULL; }
        else if (strcmp(method, "gt_mask") == 0) { nlo = a0 > b0 ? UINT64_MAX : 0ULL; nhi = a1 > b1 ? UINT64_MAX : 0ULL; }
        else if (strcmp(method, "ge_mask") == 0) { nlo = a0 >= b0 ? UINT64_MAX : 0ULL; nhi = a1 >= b1 ? UINT64_MAX : 0ULL; }
        else return keel_raise_fatal_span_id(rt, "invalid verified IR: i64x2", span_id);
        return ret_simd(rt, frame, dst, kind, nlo, nhi);
    }

    /* KEEL_SIMD_F64X2 */
    double a0 = bits_to_f64(lo), a1 = bits_to_f64(hi);
    if (strcmp(method, "sum") == 0) {
        frame->hdr.slots[dst] = keel_val_float(a0 + a1);
        return KEEL_OK;
    }
    if (strcmp(method, "neg") == 0) return ret_simd(rt, frame, dst, kind, lo ^ UINT64_C(0x8000000000000000), hi ^ UINT64_C(0x8000000000000000));
    if (strcmp(method, "abs") == 0) return ret_simd(rt, frame, dst, kind, lo & UINT64_C(0x7fffffffffffffff), hi & UINT64_C(0x7fffffffffffffff));
    if (strcmp(method, "sqrt") == 0) return ret_simd(rt, frame, dst, kind, f64_sqrt_bits(a0), f64_sqrt_bits(a1));

    const KeelObjSimd *sb = NULL;
    if (argc != 2 || !get_simd(frame->hdr.slots[args[1]], kind, &sb)) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: f64x2", span_id);
    }
    double b0 = bits_to_f64(sb->lo), b1 = bits_to_f64(sb->hi);
    if (strcmp(method, "add") == 0) return ret_simd(rt, frame, dst, kind, f64_to_bits(a0 + b0), f64_to_bits(a1 + b1));
    if (strcmp(method, "sub") == 0) return ret_simd(rt, frame, dst, kind, f64_to_bits(a0 - b0), f64_to_bits(a1 - b1));
    if (strcmp(method, "mul") == 0) return ret_simd(rt, frame, dst, kind, f64_to_bits(a0 * b0), f64_to_bits(a1 * b1));
    if (strcmp(method, "div") == 0) return ret_simd(rt, frame, dst, kind, f64_to_bits(a0 / b0), f64_to_bits(a1 / b1));
    if (strcmp(method, "min") == 0) return ret_simd(rt, frame, dst, kind, f64_min_bits(a0, b0), f64_min_bits(a1, b1));
    if (strcmp(method, "max") == 0) return ret_simd(rt, frame, dst, kind, f64_max_bits(a0, b0), f64_max_bits(a1, b1));
    if (strcmp(method, "eq_mask") == 0) return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, a0 == b0 ? UINT64_MAX : 0ULL, a1 == b1 ? UINT64_MAX : 0ULL);
    if (strcmp(method, "lt_mask") == 0) return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, a0 < b0 ? UINT64_MAX : 0ULL, a1 < b1 ? UINT64_MAX : 0ULL);
    if (strcmp(method, "le_mask") == 0) return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, a0 <= b0 ? UINT64_MAX : 0ULL, a1 <= b1 ? UINT64_MAX : 0ULL);
    if (strcmp(method, "gt_mask") == 0) return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, a0 > b0 ? UINT64_MAX : 0ULL, a1 > b1 ? UINT64_MAX : 0ULL);
    if (strcmp(method, "ge_mask") == 0) return ret_simd(rt, frame, dst, KEEL_SIMD_I64X2, a0 >= b0 ? UINT64_MAX : 0ULL, a1 >= b1 ? UINT64_MAX : 0ULL);
    return keel_raise_fatal_span_id(rt, "invalid verified IR: f64x2", span_id);
}
