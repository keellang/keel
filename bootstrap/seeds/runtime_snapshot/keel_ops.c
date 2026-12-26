#include "keel_rt_internal.h"

/* ============================================================================
 * Checked / Wrapping / Saturating Int64 Arithmetic (Zero C UB)
 * ============================================================================ */

bool keel_int_checked_add(int64_t a, int64_t b, int64_t *out) {
    uint64_t sum_u = (uint64_t)a + (uint64_t)b;
    int64_t sum = (int64_t)sum_u;
    if (((a ^ sum) & (b ^ sum)) < 0) return false;
    *out = sum;
    return true;
}

bool keel_int_checked_sub(int64_t a, int64_t b, int64_t *out) {
    uint64_t diff_u = (uint64_t)a - (uint64_t)b;
    int64_t diff = (int64_t)diff_u;
    if (((a ^ b) & (a ^ diff)) < 0) return false;
    *out = diff;
    return true;
}

bool keel_int_checked_mul(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if (a == -1) {
        if (b == INT64_MIN) return false;
        *out = -b;
        return true;
    }
    if (b == -1) {
        if (a == INT64_MIN) return false;
        *out = -a;
        return true;
    }
    uint64_t prod_u = (uint64_t)a * (uint64_t)b;
    int64_t prod = (int64_t)prod_u;
    if (prod / a != b) return false;
    *out = prod;
    return true;
}

static bool int_checked_neg(int64_t a, int64_t *out) {
    if (a == INT64_MIN) return false;
    *out = -a;
    return true;
}

static int64_t int_shift_left(int64_t a, unsigned n) {
    return (int64_t)((uint64_t)a << n);
}

static int64_t int_shift_right_logical(int64_t a, unsigned n) {
    return (int64_t)((uint64_t)a >> n);
}

static int64_t int_shift_right_arith(int64_t a, unsigned n) {
    if (n == 0) return a;
    if (a >= 0) return (int64_t)((uint64_t)a >> n);
    return (int64_t)(((uint64_t)a >> n) | (~0ULL << (64u - n)));
}

static KeelVal make_int_option(KeelRt *rt, bool has_val, int64_t v) {
    if (!has_val) {
        return keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
    }
    size_t mark = rt->temp_root_count;
    size_t r = keel_gc_root_push(rt, keel_val_int(v));
    KeelObjVariant *s = keel_alloc_variant1(rt, "Option", "Some", r);
    keel_gc_root_pop(rt, mark);
    return keel_val_obj(&s->hdr);
}

/* ============================================================================
 * Runtime ABI Functions (keel_rt.h)
 * ============================================================================ */

void keel_rt_edge(KeelFrame *frame, const int32_t *dst_slots, const int32_t *src_slots, int32_t count) {
    if (count <= 0) return;
    KeelVal stack_buf[64];
    KeelVal *tmp = (count <= 64) ? stack_buf : (KeelVal *)malloc((size_t)count * sizeof(KeelVal));
    if (!tmp) abort();
    for (int32_t i = 0; i < count; i++) {
        tmp[i] = frame->hdr.slots[src_slots[i]];
    }
    for (int32_t i = 0; i < count; i++) {
        frame->hdr.slots[dst_slots[i]] = tmp[i];
    }
    if (tmp != stack_buf) free(tmp);
}

int32_t keel_rt_tag_eq(KeelFrame *frame, int32_t slot, const char *tag) {
    KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[slot]);
    if (!o || o->kind != KEEL_OBJ_VARIANT) return 0;
    KeelObjVariant *va = (KeelObjVariant *)o;
    return strcmp(va->tag, tag) == 0 ? 1 : 0;
}

int32_t keel_rt_lit_str(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *data, int32_t len) {
    KeelObjString *s = keel_alloc_string(rt, data, (size_t)(len > 0 ? len : 0));
    frame->hdr.slots[dst] = keel_val_obj(&s->hdr);
    return KEEL_OK;
}

int32_t keel_rt_lit_bytes(KeelRt *rt, KeelFrame *frame, int32_t dst, const uint8_t *data, int32_t len) {
    KeelObjBytes *b = keel_alloc_bytes_copy(rt, data, (size_t)(len > 0 ? len : 0));
    frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
    return KEEL_OK;
}

int32_t keel_rt_unary(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op, int32_t arg0, int32_t span_id) {
    KeelVal v = frame->hdr.slots[arg0];
    if (strcmp(op, "-") == 0) {
        if (v.tag == KEEL_VAL_INT) {
            int64_t r = 0;
            if (!int_checked_neg(v.payload, &r)) {
                return keel_raise_panic(rt, frame, "integer overflow", span_id);
            }
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (v.tag == KEEL_VAL_FLOAT) {
            frame->hdr.slots[dst] = keel_val_float(-keel_val_as_float(v));
            return KEEL_OK;
        }
    } else if (strcmp(op, "~") == 0 && v.tag == KEEL_VAL_INT) {
        frame->hdr.slots[dst] = keel_val_int(~v.payload);
        return KEEL_OK;
    } else if (strcmp(op, "!") == 0 && v.tag == KEEL_VAL_BOOL) {
        frame->hdr.slots[dst] = keel_val_bool(v.payload == 0);
        return KEEL_OK;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: unary", span_id);
}

static bool eval_cmp_op(const char *op, int cmp) {
    if (strcmp(op, "<") == 0) return cmp < 0;
    if (strcmp(op, "<=") == 0) return cmp <= 0;
    if (strcmp(op, ">") == 0) return cmp > 0;
    if (strcmp(op, ">=") == 0) return cmp >= 0;
    return false;
}

int32_t keel_rt_binary(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                       int32_t arg0, int32_t arg1, int32_t span_id, int32_t next_pc) {
    KeelVal a = frame->hdr.slots[arg0];
    KeelVal b = frame->hdr.slots[arg1];

    if (strcmp(op, "==") == 0 || strcmp(op, "!=") == 0) {
        bool negate = (op[0] == '!');
        int eq = keel_try_equal_sync(rt, false, a, b, 0);
        if (eq >= 0) {
            frame->hdr.slots[dst] = keel_val_bool(negate ? (eq == 0) : (eq != 0));
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        size_t ra = keel_gc_root_push(rt, a);
        size_t rb = keel_gc_root_push(rt, b);
        int32_t status = keel_start_cont_equal(rt, frame, dst, next_pc, span_id, false, negate, ra, rb);
        keel_gc_root_pop(rt, mark);
        return status;
    }

    if (a.tag == KEEL_VAL_BOOL && b.tag == KEEL_VAL_BOOL) {
        if (strcmp(op, "&&") == 0) {
            frame->hdr.slots[dst] = keel_val_bool(a.payload && b.payload);
            return KEEL_OK;
        }
        if (strcmp(op, "||") == 0) {
            frame->hdr.slots[dst] = keel_val_bool(a.payload || b.payload);
            return KEEL_OK;
        }
    }

    if (a.tag == KEEL_VAL_INT && b.tag == KEEL_VAL_INT) {
        int64_t x = a.payload, y = b.payload, r = 0;
        if (strcmp(op, "+") == 0) {
            if (!keel_int_checked_add(x, y, &r)) return keel_raise_panic(rt, frame, "integer overflow", span_id);
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "-") == 0) {
            if (!keel_int_checked_sub(x, y, &r)) return keel_raise_panic(rt, frame, "integer overflow", span_id);
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "*") == 0) {
            if (!keel_int_checked_mul(x, y, &r)) return keel_raise_panic(rt, frame, "integer overflow", span_id);
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "/") == 0) {
            if (y == 0) return keel_raise_panic(rt, frame, "division by zero", span_id);
            if (x == INT64_MIN && y == -1) return keel_raise_panic(rt, frame, "integer overflow", span_id);
            frame->hdr.slots[dst] = keel_val_int(x / y);
            return KEEL_OK;
        }
        if (strcmp(op, "%") == 0) {
            if (y == 0) return keel_raise_panic(rt, frame, "division by zero", span_id);
            if (x == INT64_MIN && y == -1) frame->hdr.slots[dst] = keel_val_int(0);
            else frame->hdr.slots[dst] = keel_val_int(x % y);
            return KEEL_OK;
        }
        if (strcmp(op, "|") == 0) { frame->hdr.slots[dst] = keel_val_int(x | y); return KEEL_OK; }
        if (strcmp(op, "&") == 0) { frame->hdr.slots[dst] = keel_val_int(x & y); return KEEL_OK; }
        if (strcmp(op, "^") == 0) { frame->hdr.slots[dst] = keel_val_int(x ^ y); return KEEL_OK; }
        if (strcmp(op, "<<") == 0) {
            if ((uint64_t)y >= 64ULL) return keel_raise_panic(rt, frame, "shift count out of range", span_id);
            frame->hdr.slots[dst] = keel_val_int(int_shift_left(x, (unsigned)y));
            return KEEL_OK;
        }
        if (strcmp(op, ">>") == 0) {
            if ((uint64_t)y >= 64ULL) return keel_raise_panic(rt, frame, "shift count out of range", span_id);
            frame->hdr.slots[dst] = keel_val_int(int_shift_right_arith(x, (unsigned)y));
            return KEEL_OK;
        }
        if (strcmp(op, ">>>") == 0) {
            if ((uint64_t)y >= 64ULL) return keel_raise_panic(rt, frame, "shift count out of range", span_id);
            frame->hdr.slots[dst] = keel_val_int(int_shift_right_logical(x, (unsigned)y));
            return KEEL_OK;
        }
        if (strcmp(op, "..") == 0 || strcmp(op, "..<") == 0) {
            KeelObjRange *rg = (KeelObjRange *)keel_gc_alloc_young(rt, KEEL_OBJ_RANGE, sizeof(KeelObjRange));
            rg->start = x;
            rg->stop = y;
            rg->inclusive = (op[2] == '\0') ? 1 : 0;
            frame->hdr.slots[dst] = keel_val_obj(&rg->hdr);
            return KEEL_OK;
        }
        int cmp = (x < y) ? -1 : (x > y ? 1 : 0);
        frame->hdr.slots[dst] = keel_val_bool(eval_cmp_op(op, cmp));
        return KEEL_OK;
    }

    if (a.tag == KEEL_VAL_FLOAT && b.tag == KEEL_VAL_FLOAT) {
        double fa = keel_val_as_float(a), fb = keel_val_as_float(b);
        if (strcmp(op, "+") == 0) { frame->hdr.slots[dst] = keel_val_float(fa + fb); return KEEL_OK; }
        if (strcmp(op, "-") == 0) { frame->hdr.slots[dst] = keel_val_float(fa - fb); return KEEL_OK; }
        if (strcmp(op, "*") == 0) { frame->hdr.slots[dst] = keel_val_float(fa * fb); return KEEL_OK; }
        if (strcmp(op, "/") == 0) { frame->hdr.slots[dst] = keel_val_float(fa / fb); return KEEL_OK; }
        if (strcmp(op, "<") == 0) { frame->hdr.slots[dst] = keel_val_bool(fa < fb); return KEEL_OK; }
        if (strcmp(op, "<=") == 0) { frame->hdr.slots[dst] = keel_val_bool(fa <= fb); return KEEL_OK; }
        if (strcmp(op, ">") == 0) { frame->hdr.slots[dst] = keel_val_bool(fa > fb); return KEEL_OK; }
        if (strcmp(op, ">=") == 0) { frame->hdr.slots[dst] = keel_val_bool(fa >= fb); return KEEL_OK; }
    }

    if (a.tag == KEEL_VAL_RUNE && b.tag == KEEL_VAL_RUNE) {
        int cmp = (a.payload < b.payload) ? -1 : (a.payload > b.payload ? 1 : 0);
        frame->hdr.slots[dst] = keel_val_bool(eval_cmp_op(op, cmp));
        return KEEL_OK;
    }

    if (a.tag == KEEL_VAL_OBJ && b.tag == KEEL_VAL_OBJ) {
        KeelObjHdr *oa = keel_val_as_obj(a);
        KeelObjHdr *ob = keel_val_as_obj(b);
        if (oa && ob && oa->kind == KEEL_OBJ_STRING && ob->kind == KEEL_OBJ_STRING) {
            KeelObjString *sa = (KeelObjString *)oa;
            KeelObjString *sb = (KeelObjString *)ob;
            size_t min_len = sa->len < sb->len ? sa->len : sb->len;
            int cmp = min_len > 0 ? memcmp(sa->data, sb->data, min_len) : 0;
            if (cmp == 0) cmp = (sa->len < sb->len) ? -1 : (sa->len > sb->len ? 1 : 0);
            frame->hdr.slots[dst] = keel_val_bool(eval_cmp_op(op, cmp));
            return KEEL_OK;
        }
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: binary", span_id);
}

int32_t keel_rt_int_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                       const int32_t *args, int32_t argc, int32_t span_id) {
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: int_op", span_id);
    KeelVal a = frame->hdr.slots[args[0]];

    if (strcmp(op, "to_string") == 0 && argc == 1) {
        bool ok = false;
        KeelVal s = keel_scalar_string_val(rt, a, &ok);
        if (!ok) return keel_raise_fatal_span_id(rt, "invalid verified IR: to_string", span_id);
        frame->hdr.slots[dst] = s;
        return KEEL_OK;
    }

    if (a.tag == KEEL_VAL_FLOAT && argc == 1) {
        double f = keel_val_as_float(a);
        if (strcmp(op, "to_int") == 0) {
            if (isnan(f) || f < -9223372036854775808.0 || f >= 9223372036854775808.0) {
                return keel_raise_panic(rt, frame, "float to int out of range", span_id);
            }
            frame->hdr.slots[dst] = keel_val_int((int64_t)f);
            return KEEL_OK;
        }
        if (strcmp(op, "to_bits") == 0) {
            frame->hdr.slots[dst] = keel_val_int(a.payload);
            return KEEL_OK;
        }
    }

    if (a.tag == KEEL_VAL_INT && argc == 1) {
        int64_t x = a.payload;
        if (strcmp(op, "to_float") == 0) {
            frame->hdr.slots[dst] = keel_val_float((double)x);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_neg") == 0) {
            int64_t r = 0;
            bool ok = int_checked_neg(x, &r);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_neg") == 0) {
            frame->hdr.slots[dst] = keel_val_int((int64_t)(0ULL - (uint64_t)x));
            return KEEL_OK;
        }
        if (strcmp(op, "saturating_neg") == 0) {
            frame->hdr.slots[dst] = keel_val_int(x == INT64_MIN ? INT64_MAX : -x);
            return KEEL_OK;
        }
    }

    if (a.tag == KEEL_VAL_INT && argc == 2 && frame->hdr.slots[args[1]].tag == KEEL_VAL_INT) {
        int64_t x = a.payload;
        int64_t y = frame->hdr.slots[args[1]].payload;
        int64_t r = 0;

        if (strcmp(op, "checked_add") == 0) {
            bool ok = keel_int_checked_add(x, y, &r);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_sub") == 0) {
            bool ok = keel_int_checked_sub(x, y, &r);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_mul") == 0) {
            bool ok = keel_int_checked_mul(x, y, &r);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_div") == 0) {
            bool ok = (y != 0 && !(x == INT64_MIN && y == -1));
            if (ok) r = x / y;
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_rem") == 0) {
            bool ok = (y != 0 && !(x == INT64_MIN && y == -1));
            if (ok) r = x % y;
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_shl") == 0) {
            bool ok = ((uint64_t)y < 64ULL);
            if (ok) r = int_shift_left(x, (unsigned)y);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_shr") == 0) {
            bool ok = ((uint64_t)y < 64ULL);
            if (ok) r = int_shift_right_arith(x, (unsigned)y);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "checked_ushr") == 0) {
            bool ok = ((uint64_t)y < 64ULL);
            if (ok) r = int_shift_right_logical(x, (unsigned)y);
            frame->hdr.slots[dst] = make_int_option(rt, ok, r);
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_add") == 0) {
            frame->hdr.slots[dst] = keel_val_int((int64_t)((uint64_t)x + (uint64_t)y));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_sub") == 0) {
            frame->hdr.slots[dst] = keel_val_int((int64_t)((uint64_t)x - (uint64_t)y));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_mul") == 0) {
            frame->hdr.slots[dst] = keel_val_int((int64_t)((uint64_t)x * (uint64_t)y));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_div") == 0) {
            if (y == 0) return keel_raise_panic(rt, frame, "division by zero", span_id);
            frame->hdr.slots[dst] = keel_val_int((x == INT64_MIN && y == -1) ? INT64_MIN : (x / y));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_rem") == 0) {
            if (y == 0) return keel_raise_panic(rt, frame, "division by zero", span_id);
            frame->hdr.slots[dst] = keel_val_int((x == INT64_MIN && y == -1) ? 0 : (x % y));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_shl") == 0) {
            frame->hdr.slots[dst] = keel_val_int(int_shift_left(x, (unsigned)((uint64_t)y & 63ULL)));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_shr") == 0) {
            frame->hdr.slots[dst] = keel_val_int(int_shift_right_arith(x, (unsigned)((uint64_t)y & 63ULL)));
            return KEEL_OK;
        }
        if (strcmp(op, "wrapping_ushr") == 0) {
            frame->hdr.slots[dst] = keel_val_int(int_shift_right_logical(x, (unsigned)((uint64_t)y & 63ULL)));
            return KEEL_OK;
        }
        if (strcmp(op, "saturating_add") == 0) {
            if (!keel_int_checked_add(x, y, &r)) r = (x >= 0) ? INT64_MAX : INT64_MIN;
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "saturating_sub") == 0) {
            if (!keel_int_checked_sub(x, y, &r)) r = (x >= 0) ? INT64_MAX : INT64_MIN;
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "saturating_mul") == 0) {
            if (!keel_int_checked_mul(x, y, &r)) r = ((x ^ y) >= 0) ? INT64_MAX : INT64_MIN;
            frame->hdr.slots[dst] = keel_val_int(r);
            return KEEL_OK;
        }
        if (strcmp(op, "saturating_div") == 0) {
            if (y == 0) return keel_raise_panic(rt, frame, "division by zero", span_id);
            frame->hdr.slots[dst] = keel_val_int((x == INT64_MIN && y == -1) ? INT64_MAX : (x / y));
            return KEEL_OK;
        }
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: int_op", span_id);
}

int32_t keel_rt_tuple_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const int32_t *args, int32_t argc) {
    size_t n = (size_t)(argc > 0 ? argc : 0);
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                     n, sizeof(KeelVal), 0);
    KeelObjTuple *t = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, sz);
    t->len = n;
    for (size_t i = 0; i < n; i++) {
        KeelVal v = frame->hdr.slots[args[i]];
        t->items[i] = v;
        keel_gc_write_barrier(rt, &t->hdr, v);
    }
    frame->hdr.slots[dst] = keel_val_obj(&t->hdr);
    return KEEL_OK;
}

int32_t keel_rt_tuple_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, int32_t index) {
    KeelObjTuple *t = (KeelObjTuple *)keel_val_as_obj(frame->hdr.slots[arg0]);
    if (!t || t->hdr.kind != KEEL_OBJ_TUPLE || index < 0 || (size_t)index >= t->len) {
        return keel_raise_fatal(rt, "invalid verified IR: Tuple_get", keel_no_span());
    }
    frame->hdr.slots[dst] = t->items[index];
    return KEEL_OK;
}

int32_t keel_rt_construct(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t schema_id,
                          const int32_t *args, int32_t argc) {
    if (!rt->mod || schema_id < 0 || schema_id >= rt->mod->schema_count) {
        return keel_raise_fatal(rt, "invalid verified IR: Construct", keel_no_span());
    }
    const KeelSchema *sc = &rt->mod->schemas[schema_id];
    size_t n = (size_t)(argc > 0 ? argc : 0);
    if (sc->kind == KEEL_SCHEMA_RECORD) {
        size_t sz = keel_flex_alloc_size(sizeof(KeelObjRecord), offsetof(KeelObjRecord, fields),
                                         n, sizeof(KeelVal), 0);
        KeelObjRecord *r = (KeelObjRecord *)keel_gc_alloc_young(rt, KEEL_OBJ_RECORD, sz);
        r->schema_id = schema_id;
        r->len = n;
        for (size_t i = 0; i < n; i++) {
            KeelVal v = frame->hdr.slots[args[i]];
            r->fields[i] = v;
            keel_gc_write_barrier(rt, &r->hdr, v);
        }
        frame->hdr.slots[dst] = keel_val_obj(&r->hdr);
        return KEEL_OK;
    }
    if (sc->kind == KEEL_SCHEMA_CLASS) {
        size_t sz = keel_flex_alloc_size(sizeof(KeelObjClass), offsetof(KeelObjClass, fields),
                                         n, sizeof(KeelVal), 0);
        KeelObjClass *c = (KeelObjClass *)keel_gc_alloc_young(rt, KEEL_OBJ_CLASS, sz);
        c->schema_id = schema_id;
        c->len = n;
        for (size_t i = 0; i < n; i++) {
            KeelVal v = frame->hdr.slots[args[i]];
            c->fields[i] = v;
            keel_gc_write_barrier(rt, &c->hdr, v);
        }
        frame->hdr.slots[dst] = keel_val_obj(&c->hdr);
        return KEEL_OK;
    }
    return keel_raise_fatal(rt, "invalid verified IR: Construct enum", keel_no_span());
}

static int32_t find_schema_field(const KeelSchema *sc, const char *name) {
    for (int32_t i = 0; i < sc->field_count; i++) {
        if (strcmp(sc->fields[i], name) == 0) return i;
    }
    return -1;
}

int32_t keel_rt_field_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0,
                          const char *field_name, int32_t span_id) {
    bool frozen = false;
    KeelVal u = keel_unwrap_contents(frame->hdr.slots[arg0], &frozen);
    if (frozen) return keel_raise_fatal_span_id(rt, "invalid verified IR: frozen builder", span_id);
    KeelObjHdr *o = keel_val_as_obj(u);
    if (!o) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_get", span_id);

    if (o->kind == KEEL_OBJ_RECORD) {
        KeelObjRecord *r = (KeelObjRecord *)o;
        int32_t idx = find_schema_field(&rt->mod->schemas[r->schema_id], field_name);
        if (idx < 0 || (size_t)idx >= r->len) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_get", span_id);
        frame->hdr.slots[dst] = r->fields[idx];
        return KEEL_OK;
    }
    if (o->kind == KEEL_OBJ_CLASS) {
        KeelObjClass *c = (KeelObjClass *)o;
        int32_t idx = find_schema_field(&rt->mod->schemas[c->schema_id], field_name);
        if (idx < 0 || (size_t)idx >= c->len) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_get", span_id);
        frame->hdr.slots[dst] = c->fields[idx];
        return KEEL_OK;
    }
    if (o->kind == KEEL_OBJ_FAILURE) {
        KeelObjFailure *f = (KeelObjFailure *)o;
        if (strcmp(field_name, "primary") == 0) {
            frame->hdr.slots[dst] = keel_val_obj(&f->primary->hdr);
            return KEEL_OK;
        }
        if (strcmp(field_name, "suppressed") == 0) {
            size_t n = f->sup_len;
            size_t mark = rt->temp_root_count;
            size_t r_f = keel_gc_root_push(rt, u);
            KeelObjList *list = keel_alloc_list(rt, n);
            f = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_f]);
            list->len = n;
            KeelObjValArray *lva = (KeelObjValArray *)list->arr;
            for (size_t i = 0; i < n; i++) {
                KeelVal sm = f->sup_msgs->items[i];
                lva->items[i] = sm;
                keel_gc_write_barrier(rt, &lva->hdr, sm);
            }
            frame->hdr.slots[dst] = keel_val_obj(&list->hdr);
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
    }
    if (o->kind == KEEL_OBJ_RANGE) {
        KeelObjRange *r = (KeelObjRange *)o;
        if (strcmp(field_name, "start") == 0) { frame->hdr.slots[dst] = keel_val_int(r->start); return KEEL_OK; }
        if (strcmp(field_name, "stop") == 0) { frame->hdr.slots[dst] = keel_val_int(r->stop); return KEEL_OK; }
        if (strcmp(field_name, "inclusive") == 0) { frame->hdr.slots[dst] = keel_val_bool(r->inclusive != 0); return KEEL_OK; }
        if (strcmp(field_name, "len") == 0) {
            if (r->stop < r->start) return keel_raise_panic(rt, frame, "range length overflow", span_id);
            int64_t diff = 0;
            if (!keel_int_checked_sub(r->stop, r->start, &diff)) {
                return keel_raise_panic(rt, frame, "range length overflow", span_id);
            }
            if (r->inclusive) {
                if (!keel_int_checked_add(diff, 1, &diff)) {
                    return keel_raise_panic(rt, frame, "range length overflow", span_id);
                }
            }
            frame->hdr.slots[dst] = keel_val_int(diff);
            return KEEL_OK;
        }
    }
    if (strcmp(field_name, "len") == 0) {
        size_t len = 0;
        if (keel_ops_obj_length(u, &len)) {
            frame->hdr.slots[dst] = keel_val_int((int64_t)len);
            return KEEL_OK;
        }
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_get", span_id);
}

int32_t keel_rt_field_set(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot,
                          int32_t val_slot, const char *field_name, int32_t span_id) {
    KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[recv_slot]);
    if (!o) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_set", span_id);

    if (o->kind == KEEL_OBJ_CLASS) {
        KeelObjClass *c = (KeelObjClass *)o;
        int32_t idx = find_schema_field(&rt->mod->schemas[c->schema_id], field_name);
        if (idx < 0 || (size_t)idx >= c->len) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_set", span_id);
        KeelVal val = frame->hdr.slots[val_slot];
        c->fields[idx] = val;
        keel_gc_write_barrier(rt, &c->hdr, val);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (o->kind == KEEL_OBJ_BUILDER) {
        KeelObjBuilder *b = (KeelObjBuilder *)o;
        if (b->frozen) return keel_raise_fatal_span_id(rt, "invalid verified IR: frozen builder", span_id);
        KeelObjRecord *rec = (KeelObjRecord *)keel_val_as_obj(b->inner);
        if (!rec || rec->hdr.kind != KEEL_OBJ_RECORD) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_set builder", span_id);
        }
        int32_t idx = find_schema_field(&rt->mod->schemas[rec->schema_id], field_name);
        if (idx < 0 || (size_t)idx >= rec->len) return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_set", span_id);
        if (!b->owns_inner) {
            /* Clone the aliased `base` exactly once (INV-062); later writes are in
             * place. scoped Law 1 (non-escape) + Law 2 (exclusivity) guarantee the
             * private copy is unobservable until BuilderFreeze hands it out. */
            size_t n = rec->len;
            int32_t sc_id = rec->schema_id;
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjRecord), offsetof(KeelObjRecord, fields),
                                             n, sizeof(KeelVal), 0);
            KeelObjRecord *nr = (KeelObjRecord *)keel_gc_alloc_young(rt, KEEL_OBJ_RECORD, sz);
            /* Reload from frame slots after possible GC */
            b = (KeelObjBuilder *)keel_val_as_obj(frame->hdr.slots[recv_slot]);
            rec = (KeelObjRecord *)keel_val_as_obj(b->inner);
            nr->schema_id = sc_id;
            nr->len = n;
            for (size_t i = 0; i < n; i++) {
                nr->fields[i] = rec->fields[i];
                keel_gc_write_barrier(rt, &nr->hdr, rec->fields[i]);
            }
            b->inner = keel_val_obj(&nr->hdr);
            b->owns_inner = 1;
            keel_gc_write_barrier_obj(rt, &b->hdr, &nr->hdr);
            rec = nr;
        }
        KeelVal new_val = frame->hdr.slots[val_slot];
        rec->fields[idx] = new_val;
        /* The private record may have been promoted by an earlier minor GC. */
        keel_gc_write_barrier(rt, &rec->hdr, new_val);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Field_set", span_id);
}

int32_t keel_rt_copy(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot,
                     const char *const *field_names, const int32_t *val_slots, int32_t count) {
    KeelObjRecord *rec = (KeelObjRecord *)keel_val_as_obj(frame->hdr.slots[recv_slot]);
    if (!rec || rec->hdr.kind != KEEL_OBJ_RECORD) {
        return keel_raise_fatal(rt, "invalid verified IR: Copy", keel_no_span());
    }
    size_t n = rec->len;
    int32_t sc_id = rec->schema_id;
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjRecord), offsetof(KeelObjRecord, fields),
                                     n, sizeof(KeelVal), 0);
    KeelObjRecord *nr = (KeelObjRecord *)keel_gc_alloc_young(rt, KEEL_OBJ_RECORD, sz);
    rec = (KeelObjRecord *)keel_val_as_obj(frame->hdr.slots[recv_slot]);
    const KeelSchema *sc = &rt->mod->schemas[sc_id];
    nr->schema_id = sc_id;
    nr->len = n;
    for (size_t i = 0; i < n; i++) {
        nr->fields[i] = rec->fields[i];
        keel_gc_write_barrier(rt, &nr->hdr, nr->fields[i]);
    }
    for (int32_t k = 0; k < count; k++) {
        int32_t idx = find_schema_field(sc, field_names[k]);
        if (idx >= 0 && (size_t)idx < n) {
            KeelVal v = frame->hdr.slots[val_slots[k]];
            nr->fields[idx] = v;
            keel_gc_write_barrier(rt, &nr->hdr, v);
        }
    }
    frame->hdr.slots[dst] = keel_val_obj(&nr->hdr);
    return KEEL_OK;
}

int32_t keel_rt_variant(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *owner,
                        const char *tag, const int32_t *args, int32_t argc) {
    size_t n = (size_t)(argc > 0 ? argc : 0);
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                     n, sizeof(KeelVal), 0);
    KeelObjVariant *va = (KeelObjVariant *)keel_gc_alloc_young(rt, KEEL_OBJ_VARIANT, sz);
    va->owner = owner;
    va->tag = tag;
    va->len = n;
    for (size_t i = 0; i < n; i++) {
        KeelVal v = frame->hdr.slots[args[i]];
        va->items[i] = v;
        keel_gc_write_barrier(rt, &va->hdr, v);
    }
    frame->hdr.slots[dst] = keel_val_obj(&va->hdr);
    return KEEL_OK;
}

int32_t keel_rt_tag_is(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, const char *tag) {
    (void)rt;
    frame->hdr.slots[dst] = keel_val_bool(keel_rt_tag_eq(frame, arg0, tag) != 0);
    return KEEL_OK;
}

int32_t keel_rt_payload(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t arg0, int32_t index) {
    KeelObjVariant *va = (KeelObjVariant *)keel_val_as_obj(frame->hdr.slots[arg0]);
    if (!va || va->hdr.kind != KEEL_OBJ_VARIANT || index < 0 || (size_t)index >= va->len) {
        return keel_raise_fatal(rt, "invalid verified IR: Payload", keel_no_span());
    }
    frame->hdr.slots[dst] = va->items[index];
    return KEEL_OK;
}

int32_t keel_rt_list_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const int32_t *args, int32_t argc) {
    return keel_rt_list_make_typed(rt, frame, dst, KEEL_LAYOUT_LIST, args, argc);
}

static KeelListElemKind layout_to_list_elem_kind(int32_t layout_kind) {
    if (layout_kind == KEEL_LAYOUT_LIST_I64 || layout_kind == KEEL_LAYOUT_MUT_LIST_I64) {
        return KEEL_LIST_ELEM_I64;
    }
    if (layout_kind == KEEL_LAYOUT_LIST_F64 || layout_kind == KEEL_LAYOUT_MUT_LIST_F64) {
        return KEEL_LIST_ELEM_F64;
    }
    return KEEL_LIST_ELEM_VAL;
}

int32_t keel_rt_list_make_typed(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind,
                                const int32_t *args, int32_t argc) {
    size_t n = (size_t)(argc > 0 ? argc : 0);
    KeelListElemKind ek = layout_to_list_elem_kind(layout_kind);
    KeelObjList *l = keel_alloc_list_typed(rt, n, ek);
    if (n > 0) {
        if (ek == KEEL_LIST_ELEM_I64) {
            KeelObjI64Array *ia = (KeelObjI64Array *)l->arr;
            bool ok = true;
            for (size_t i = 0; i < n; i++) {
                KeelVal v = frame->hdr.slots[args[i]];
                if (v.tag != KEEL_VAL_INT) { ok = false; break; }
                ia->items[i] = v.payload;
            }
            if (ok) {
                l->len = n;
                frame->hdr.slots[dst] = keel_val_obj(&l->hdr);
                return KEEL_OK;
            }
            size_t mark = rt->temp_root_count;
            size_t r_l = keel_gc_root_push(rt, keel_val_obj(&l->hdr));
            keel_list_widen_to_val_rooted(rt, r_l, n);
            l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_l]);
            keel_gc_root_pop(rt, mark);
        } else if (ek == KEEL_LIST_ELEM_F64) {
            KeelObjF64Array *fa = (KeelObjF64Array *)l->arr;
            bool ok = true;
            for (size_t i = 0; i < n; i++) {
                KeelVal v = frame->hdr.slots[args[i]];
                if (v.tag != KEEL_VAL_FLOAT) { ok = false; break; }
                fa->items[i] = (uint64_t)v.payload;
            }
            if (ok) {
                l->len = n;
                frame->hdr.slots[dst] = keel_val_obj(&l->hdr);
                return KEEL_OK;
            }
            size_t mark = rt->temp_root_count;
            size_t r_l = keel_gc_root_push(rt, keel_val_obj(&l->hdr));
            keel_list_widen_to_val_rooted(rt, r_l, n);
            l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_l]);
            keel_gc_root_pop(rt, mark);
        }
        KeelObjValArray *va = (KeelObjValArray *)l->arr;
        for (size_t i = 0; i < n; i++) {
            KeelVal v = frame->hdr.slots[args[i]];
            va->items[i] = v;
            keel_gc_write_barrier(rt, &va->hdr, v);
        }
    }
    l->len = n;
    frame->hdr.slots[dst] = keel_val_obj(&l->hdr);
    return KEEL_OK;
}

int32_t keel_rt_index(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot,
                      int32_t idx_slot, int32_t span_id) {
    bool frozen = false;
    KeelVal u = keel_unwrap_contents(frame->hdr.slots[recv_slot], &frozen);
    if (frozen) return keel_raise_fatal_span_id(rt, "invalid verified IR: frozen builder", span_id);
    KeelObjHdr *o = keel_val_as_obj(u);
    KeelVal sub = frame->hdr.slots[idx_slot];
    if (!o) return keel_raise_fatal_span_id(rt, "invalid verified IR: Index", span_id);

    if (o->kind == KEEL_OBJ_LIST) {
        KeelObjList *l = (KeelObjList *)o;
        if (sub.tag == KEEL_VAL_INT) {
            if (sub.payload < 0 || (uint64_t)sub.payload >= (uint64_t)l->len) {
                return keel_raise_panic(rt, frame, "index out of bounds", span_id);
            }
            frame->hdr.slots[dst] = keel_list_get(l, (size_t)sub.payload);
            return KEEL_OK;
        }
        KeelObjHdr *so = keel_val_as_obj(sub);
        if (so && so->kind == KEEL_OBJ_RANGE) {
            KeelObjRange *rg = (KeelObjRange *)so;
            size_t start = 0, len = 0;
            if (!keel_ops_check_bounds(l->len, rg->start, rg->stop, rg->inclusive != 0, &start, &len)) {
                return keel_raise_panic(rt, frame, "slice range out of bounds", span_id);
            }
            KeelListElemKind ek = (KeelListElemKind)l->elem_kind;
            KeelObjList *nl = keel_alloc_list_typed(rt, len, ek);
            u = keel_unwrap_contents(frame->hdr.slots[recv_slot], &frozen);
            l = (KeelObjList *)keel_val_as_obj(u);
            nl->len = len;
            if (len > 0) {
                if (ek == KEEL_LIST_ELEM_I64 && l->arr->kind == KEEL_OBJ_I64_ARRAY) {
                    memcpy(((KeelObjI64Array *)nl->arr)->items,
                           ((KeelObjI64Array *)l->arr)->items + start,
                           len * sizeof(int64_t));
                } else if (ek == KEEL_LIST_ELEM_F64 && l->arr->kind == KEEL_OBJ_F64_ARRAY) {
                    memcpy(((KeelObjF64Array *)nl->arr)->items,
                           ((KeelObjF64Array *)l->arr)->items + start,
                           len * sizeof(uint64_t));
                } else {
                    KeelObjValArray *nva = (KeelObjValArray *)nl->arr;
                    for (size_t i = 0; i < len; i++) {
                        KeelVal item = keel_list_get(l, start + i);
                        nva->items[i] = item;
                        keel_gc_write_barrier(rt, &nva->hdr, item);
                    }
                }
            }
            frame->hdr.slots[dst] = keel_val_obj(&nl->hdr);
            return KEEL_OK;
        }
    }

    KeelObjByteBuf *buf = NULL;
    size_t vstart = 0, vlen = 0;
    if (keel_get_byte_view(frame->hdr.slots[recv_slot], &buf, &vstart, &vlen)) {
        if (sub.tag == KEEL_VAL_INT) {
            if (sub.payload < 0 || (uint64_t)sub.payload >= (uint64_t)vlen) {
                return keel_raise_panic(rt, frame, "index out of bounds", span_id);
            }
            frame->hdr.slots[dst] = keel_val_int((int64_t)buf->data[vstart + (size_t)sub.payload]);
            return KEEL_OK;
        }
        KeelObjHdr *so = keel_val_as_obj(sub);
        if (so && so->kind == KEEL_OBJ_RANGE) {
            KeelObjRange *rg = (KeelObjRange *)so;
            size_t start = 0, len = 0;
            if (!keel_ops_check_bounds(vlen, rg->start, rg->stop, rg->inclusive != 0, &start, &len)) {
                return keel_raise_panic(rt, frame, "slice range out of bounds", span_id);
            }
            if (buf != NULL && buf == rt->bb_scratch) {
                bool frozen = false;
                KeelVal u = keel_unwrap_contents(frame->hdr.slots[recv_slot], &frozen);
                KeelObjHdr *uo = keel_val_as_obj(u);
                if (!frozen && uo && uo->kind == KEEL_OBJ_BYTE_BUILDER) {
                    buf = keel_bb_scratch_detach(rt, (KeelObjByteBuilder *)uo);
                }
            }
            size_t mark = rt->temp_root_count;
            size_t r_buf = keel_gc_root_push(rt, buf ? keel_val_obj(&buf->hdr) : keel_val_unit());
            KeelObjBytes *nb = keel_alloc_bytes_view(rt, r_buf, vstart + start, len);
            keel_gc_root_pop(rt, mark);
            frame->hdr.slots[dst] = keel_val_obj(&nb->hdr);
            return KEEL_OK;
        }
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: Index", span_id);
}

static KeelVal create_inner_collection(KeelRt *rt, int32_t layout_kind) {
    switch ((KeelLayoutKind)layout_kind) {
    case KEEL_LAYOUT_LIST:
    case KEEL_LAYOUT_MUT_LIST:
        return keel_val_obj(&keel_alloc_list(rt, 0)->hdr);
    case KEEL_LAYOUT_LIST_I64:
    case KEEL_LAYOUT_MUT_LIST_I64:
        return keel_val_obj(&keel_alloc_list_typed(rt, 0, KEEL_LIST_ELEM_I64)->hdr);
    case KEEL_LAYOUT_LIST_F64:
    case KEEL_LAYOUT_MUT_LIST_F64:
        return keel_val_obj(&keel_alloc_list_typed(rt, 0, KEEL_LIST_ELEM_F64)->hdr);
    case KEEL_LAYOUT_SET:
    case KEEL_LAYOUT_MUT_SET:
        return keel_val_obj(&keel_alloc_table(rt, false)->hdr);
    case KEEL_LAYOUT_MAP:
    case KEEL_LAYOUT_MUT_MAP:
        return keel_val_obj(&keel_alloc_table(rt, true)->hdr);
    case KEEL_LAYOUT_BYTES:
        return keel_val_obj(&keel_alloc_bytes_copy(rt, NULL, 0)->hdr);
    default:
        return keel_val_unit();
    }
}

int32_t keel_rt_collection_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind) {
    bool is_mut = (layout_kind == KEEL_LAYOUT_MUT_LIST ||
                   layout_kind == KEEL_LAYOUT_MUT_LIST_I64 ||
                   layout_kind == KEEL_LAYOUT_MUT_LIST_F64 ||
                   layout_kind == KEEL_LAYOUT_MUT_SET ||
                   layout_kind == KEEL_LAYOUT_MUT_MAP);
    if (!is_mut) {
        KeelVal v = create_inner_collection(rt, layout_kind);
        frame->hdr.slots[dst] = v;
        return KEEL_OK;
    }
    size_t mark = rt->temp_root_count;
    KeelVal inner = create_inner_collection(rt, layout_kind);
    size_t r_in = keel_gc_root_push(rt, inner);
    KeelObjMutable *m = (KeelObjMutable *)keel_gc_alloc_young(rt, KEEL_OBJ_MUTABLE, sizeof(KeelObjMutable));
    inner = rt->temp_roots[r_in];
    m->inner = inner;
    m->version = 0;
    keel_gc_write_barrier(rt, &m->hdr, inner);
    keel_gc_root_pop(rt, mark);
    frame->hdr.slots[dst] = keel_val_obj(&m->hdr);
    return KEEL_OK;
}

static void bump_mut_version(KeelVal recv) {
    KeelObjHdr *o = keel_val_as_obj(recv);
    if (o && o->kind == KEEL_OBJ_MUTABLE) {
        ((KeelObjMutable *)o)->version++;
    }
}

int32_t keel_rt_collection_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                              const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc == 0) {
        return keel_rt_str_op(rt, frame, dst, op, args, argc, span_id);
    }
    KeelVal recv = frame->hdr.slots[args[0]];
    bool frozen = false;
    KeelVal u = keel_unwrap_contents(recv, &frozen);
    if (frozen) return keel_raise_fatal_span_id(rt, "invalid verified IR: frozen builder", span_id);
    KeelObjHdr *o = keel_val_as_obj(u);

    if (op[0] == 'l' && argc == 1 && strcmp(op, "len") == 0) {
        size_t len = 0;
        if (!keel_ops_obj_length(u, &len)) return keel_raise_fatal_span_id(rt, "invalid verified IR: len", span_id);
        frame->hdr.slots[dst] = keel_val_int((int64_t)len);
        return KEEL_OK;
    }

    if (o && o->kind == KEEL_OBJ_BYTE_BUILDER) {
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)o;
        if (op[0] == 'p' && argc == 2) {
            if (strcmp(op, "push_string") == 0) {
                KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
                if (!s || s->hdr.kind != KEEL_OBJ_STRING) {
                    return keel_raise_fatal_span_id(rt, "invalid verified IR: push_string", span_id);
                }
                size_t slen = s->len;
                if (slen > 0) {
                    if (bb->buf && slen <= bb->buf->cap - bb->used) {
                        memcpy(bb->buf->data + bb->used, s->data, slen);
                        bb->used += slen;
                    } else {
                        size_t mark = rt->temp_root_count;
                        size_t r_bb = keel_gc_root_push(rt, u);
                        size_t off = 0;
                        keel_byte_builder_reserve_rooted(rt, r_bb, slen, &off);
                        bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
                        s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
                        memcpy(bb->buf->data + off, s->data, slen);
                        keel_gc_root_pop(rt, mark);
                    }
                }
                frame->hdr.slots[dst] = keel_val_unit();
                return KEEL_OK;
            }
            if (strcmp(op, "push_int_str") == 0) {
                KeelVal iv = frame->hdr.slots[args[1]];
                if (iv.tag != KEEL_VAL_INT) {
                    return keel_raise_fatal_span_id(rt, "invalid verified IR: push_int_str", span_id);
                }
                char tmp[24];
                int64_t n = iv.payload;
                bool neg = n < 0;
                uint64_t mag = neg ? (0ULL - (uint64_t)n) : (uint64_t)n;
                char *p = tmp + sizeof(tmp);
                do {
                    *--p = (char)('0' + (mag % 10ULL));
                    mag /= 10ULL;
                } while (mag != 0ULL);
                if (neg) *--p = '-';
                size_t slen = (size_t)((tmp + sizeof(tmp)) - p);
                if (bb->buf && slen <= bb->buf->cap - bb->used) {
                    memcpy(bb->buf->data + bb->used, p, slen);
                    bb->used += slen;
                } else {
                    size_t mark = rt->temp_root_count;
                    size_t r_bb = keel_gc_root_push(rt, u);
                    size_t off = 0;
                    keel_byte_builder_reserve_rooted(rt, r_bb, slen, &off);
                    bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
                    memcpy(bb->buf->data + off, p, slen);
                    keel_gc_root_pop(rt, mark);
                }
                frame->hdr.slots[dst] = keel_val_unit();
                return KEEL_OK;
            }
            if (strcmp(op, "push_byte") == 0) {
                KeelVal bv = frame->hdr.slots[args[1]];
                if (bv.tag != KEEL_VAL_INT) {
                    return keel_raise_fatal_span_id(rt, "invalid verified IR: push_byte", span_id);
                }
                if (bv.payload < 0 || bv.payload > 255) {
                    return keel_raise_panic(rt, frame, "byte out of range", span_id);
                }
                if (bb->buf && bb->used < bb->buf->cap) {
                    bb->buf->data[bb->used++] = (uint8_t)bv.payload;
                } else {
                    size_t mark = rt->temp_root_count;
                    size_t r_bb = keel_gc_root_push(rt, u);
                    size_t off = 0;
                    keel_byte_builder_reserve_rooted(rt, r_bb, 1, &off);
                    bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
                    bb->buf->data[off] = (uint8_t)bv.payload;
                    keel_gc_root_pop(rt, mark);
                }
                frame->hdr.slots[dst] = keel_val_unit();
                return KEEL_OK;
            }
        }
        return keel_rt_str_op(rt, frame, dst, op, args, argc, span_id);
    }

    if (o && o->kind == KEEL_OBJ_LIST) {
        KeelObjList *l = (KeelObjList *)o;
        if (op[0] == 'g' && argc == 2 && strcmp(op, "get") == 0 && frame->hdr.slots[args[1]].tag == KEEL_VAL_INT) {
            int64_t idx = frame->hdr.slots[args[1]].payload;
            if (idx < 0 || (uint64_t)idx >= (uint64_t)l->len) {
                frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
            } else {
                size_t mark = rt->temp_root_count;
                size_t r_el = keel_gc_root_push(rt, keel_list_get(l, (size_t)idx));
                KeelObjVariant *some_v = keel_alloc_variant1(rt, "Option", "Some", r_el);
                frame->hdr.slots[dst] = keel_val_obj(&some_v->hdr);
                keel_gc_root_pop(rt, mark);
            }
            return KEEL_OK;
        }
        if (op[0] == 'p' && argc == 2 && strcmp(op, "push") == 0) {
            size_t mark = rt->temp_root_count;
            size_t r_l = keel_gc_root_push(rt, u);
            size_t r_v = keel_gc_root_push(rt, frame->hdr.slots[args[1]]);
            keel_list_push_rooted(rt, r_l, r_v);
            keel_gc_root_pop(rt, mark);
            bump_mut_version(frame->hdr.slots[args[0]]);
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        if (op[0] == 'p' && argc == 1 && strcmp(op, "pop") == 0) {
            if (l->len == 0) {
                frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                return KEEL_OK;
            }
            KeelVal last = keel_list_get(l, --l->len);
            if (l->arr->kind == KEEL_OBJ_I64_ARRAY) {
                ((KeelObjI64Array *)l->arr)->items[l->len] = 0;
            } else if (l->arr->kind == KEEL_OBJ_F64_ARRAY) {
                ((KeelObjF64Array *)l->arr)->items[l->len] = 0;
            } else {
                ((KeelObjValArray *)l->arr)->items[l->len] = keel_val_unit();
            }
            bump_mut_version(recv);
            size_t mark = rt->temp_root_count;
            size_t r_el = keel_gc_root_push(rt, last);
            KeelObjVariant *some_v = keel_alloc_variant1(rt, "Option", "Some", r_el);
            frame->hdr.slots[dst] = keel_val_obj(&some_v->hdr);
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
        if (strcmp(op, "set") == 0 && argc == 3 && frame->hdr.slots[args[1]].tag == KEEL_VAL_INT) {
            int64_t idx = frame->hdr.slots[args[1]].payload;
            if (idx < 0 || (uint64_t)idx >= (uint64_t)l->len) {
                return keel_raise_panic(rt, frame, "index out of bounds", span_id);
            }
            KeelVal val = frame->hdr.slots[args[2]];
            if (l->arr->kind == KEEL_OBJ_I64_ARRAY && val.tag == KEEL_VAL_INT) {
                ((KeelObjI64Array *)l->arr)->items[(size_t)idx] = val.payload;
            } else if (l->arr->kind == KEEL_OBJ_F64_ARRAY && val.tag == KEEL_VAL_FLOAT) {
                ((KeelObjF64Array *)l->arr)->items[(size_t)idx] = (uint64_t)val.payload;
            } else if (l->arr->kind == KEEL_OBJ_VAL_ARRAY) {
                KeelObjValArray *va = (KeelObjValArray *)l->arr;
                va->items[(size_t)idx] = val;
                keel_gc_write_barrier(rt, &va->hdr, val);
            } else {
                size_t mark = rt->temp_root_count;
                size_t r_l = keel_gc_root_push(rt, u);
                size_t r_v = keel_gc_root_push(rt, val);
                keel_list_set_rooted(rt, r_l, (size_t)idx, r_v);
                keel_gc_root_pop(rt, mark);
            }
            bump_mut_version(frame->hdr.slots[args[0]]);
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        if (strcmp(op, "join") == 0 && argc == 2) {
            KeelObjString *sep = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            if (!sep || sep->hdr.kind != KEEL_OBJ_STRING) {
                return keel_raise_fatal_span_id(rt, "invalid verified IR: join", span_id);
            }
            size_t total = 0;
            for (size_t i = 0; i < l->len; i++) {
                KeelObjString *el = (KeelObjString *)keel_val_as_obj(keel_list_get(l, i));
                if (!el || el->hdr.kind != KEEL_OBJ_STRING) {
                    return keel_raise_fatal_span_id(rt, "invalid verified IR: join", span_id);
                }
                if (el->len > SIZE_MAX - total) abort();
                total += el->len;
                if (i > 0) {
                    if (sep->len > SIZE_MAX - total) abort();
                    total += sep->len;
                }
            }
            KeelObjString *out = keel_alloc_string(rt, NULL, total);
            /* Reload after possible GC */
            u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
            l = (KeelObjList *)keel_val_as_obj(u);
            sep = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            size_t pos = 0;
            for (size_t i = 0; i < l->len; i++) {
                if (i > 0 && sep->len > 0) {
                    memcpy(out->data + pos, sep->data, sep->len);
                    pos += sep->len;
                }
                KeelObjString *el = (KeelObjString *)keel_val_as_obj(keel_list_get(l, i));
                if (el->len > 0) {
                    memcpy(out->data + pos, el->data, el->len);
                    pos += el->len;
                }
            }
            out->data[total] = '\0';
            frame->hdr.slots[dst] = keel_val_obj(&out->hdr);
            return KEEL_OK;
        }
        if (strcmp(op, "snapshot") == 0 && argc == 1) {
            size_t n = l->len;
            KeelListElemKind ek = (KeelListElemKind)l->elem_kind;
            KeelObjList *copy = keel_alloc_list_typed(rt, n, ek);
            u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
            l = (KeelObjList *)keel_val_as_obj(u);
            copy->len = n;
            if (n > 0) {
                if (ek == KEEL_LIST_ELEM_I64 && l->arr->kind == KEEL_OBJ_I64_ARRAY) {
                    memcpy(((KeelObjI64Array *)copy->arr)->items,
                           ((KeelObjI64Array *)l->arr)->items,
                           n * sizeof(int64_t));
                } else if (ek == KEEL_LIST_ELEM_F64 && l->arr->kind == KEEL_OBJ_F64_ARRAY) {
                    memcpy(((KeelObjF64Array *)copy->arr)->items,
                           ((KeelObjF64Array *)l->arr)->items,
                           n * sizeof(uint64_t));
                } else {
                    KeelObjValArray *cva = (KeelObjValArray *)copy->arr;
                    for (size_t i = 0; i < n; i++) {
                        KeelVal item = keel_list_get(l, i);
                        cva->items[i] = item;
                        keel_gc_write_barrier(rt, &cva->hdr, item);
                    }
                }
            }
            frame->hdr.slots[dst] = keel_val_obj(&copy->hdr);
            return KEEL_OK;
        }
        if ((strcmp(op, "map") == 0 || strcmp(op, "for_each") == 0) && argc == 2) {
            bool is_map = (strcmp(op, "map") == 0);
            if (l->len == 0) {
                if (is_map) frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_list(rt, 0)->hdr);
                else frame->hdr.slots[dst] = keel_val_unit();
                return KEEL_OK;
            }
            size_t mark = rt->temp_root_count;
            size_t r_recv = keel_gc_root_push(rt, frame->hdr.slots[args[0]]);
            size_t r_cb = keel_gc_root_push(rt, frame->hdr.slots[args[1]]);
            int32_t st = keel_start_cont_list_iter(rt, frame, dst, next_pc, span_id, is_map, r_recv, r_cb);
            keel_gc_root_pop(rt, mark);
            return st;
        }
    }

    if (o && o->kind == KEEL_OBJ_TABLE) {
        KeelObjTable *t = (KeelObjTable *)o;
        if (strcmp(op, "entries") == 0 && argc == 1 && t->is_map) {
            size_t n = t->len;
            size_t tsz = (keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                               2, sizeof(KeelVal), 0) + 7u) & ~(size_t)7u;
            size_t lsz = (sizeof(KeelObjList) + 7u) & ~(size_t)7u;
            if (n <= (SIZE_MAX - lsz - sizeof(KeelObjValArray) - 8u) / (sizeof(KeelVal) + tsz)) {
                size_t vsz = (keel_flex_alloc_size(sizeof(KeelObjValArray), offsetof(KeelObjValArray, items),
                                                   n, sizeof(KeelVal), 0) + 7u) & ~(size_t)7u;
                size_t need = lsz + vsz + n * tsz;
                uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
                uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
                if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= need) {
                    uint8_t *cur = rt->hdr.nursery_cur;
                    rt->hdr.nursery_cur = cur + need;
                    KeelObjValArray *va = (KeelObjValArray *)cur;
                    va->hdr.kind = KEEL_OBJ_VAL_ARRAY;
                    va->hdr.flags = 0;
                    va->hdr.reserved = 0;
                    va->hdr.reserved2 = 0;
                    va->hdr.obj_size = vsz;
                    va->hdr.gc_next = NULL;
                    va->cap = n;
                    KeelObjList *lst = (KeelObjList *)(cur + vsz);
                    lst->hdr.kind = KEEL_OBJ_LIST;
                    lst->hdr.flags = 0;
                    lst->hdr.reserved = 0;
                    lst->hdr.reserved2 = 0;
                    lst->hdr.obj_size = lsz;
                    lst->hdr.gc_next = NULL;
                    lst->len = n;
                    lst->arr = &va->hdr;
                    uint8_t *tcur = cur + vsz + lsz;
                    KeelObjTableEntry *e = t->ord_head;
                    size_t idx = 0;
                    while (e != NULL && idx < n) {
                        KeelObjTuple *tup = (KeelObjTuple *)tcur;
                        tcur += tsz;
                        tup->hdr.kind = KEEL_OBJ_TUPLE;
                        tup->hdr.flags = 0;
                        tup->hdr.reserved = 0;
                        tup->hdr.reserved2 = 0;
                        tup->hdr.obj_size = tsz;
                        tup->hdr.gc_next = NULL;
                        tup->len = 2;
                        tup->items[0] = e->key;
                        tup->items[1] = e->item;
                        va->items[idx++] = keel_val_obj(&tup->hdr);
                        e = e->ord_next;
                    }
                    if (e == NULL && idx == n) {
                        frame->hdr.slots[dst] = keel_val_obj(&lst->hdr);
                        return KEEL_OK;
                    }
                    /* Roll back whole reservation if order chain drifted from t->len. */
                    rt->hdr.nursery_cur = cur;
                }
            }
            size_t mark = rt->temp_root_count;
            KeelObjList *lst = keel_alloc_list(rt, n);
            size_t r_list = keel_gc_root_push(rt, keel_val_obj(&lst->hdr));
            u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
            t = (KeelObjTable *)keel_val_as_obj(u);
            size_t r_cur = keel_gc_root_push(rt, t->ord_head ? keel_val_obj(&t->ord_head->hdr) : keel_val_unit());
            size_t idx = 0;
            while (keel_val_as_obj(rt->temp_roots[r_cur]) != NULL) {
                KeelObjTuple *tup = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, tsz);
                KeelObjTableEntry *e = (KeelObjTableEntry *)keel_val_as_obj(rt->temp_roots[r_cur]);
                tup->len = 2;
                tup->items[0] = e->key;
                tup->items[1] = e->item;
                keel_gc_write_barrier(rt, &tup->hdr, e->key);
                keel_gc_write_barrier(rt, &tup->hdr, e->item);
                rt->temp_roots[r_cur] = e->ord_next ? keel_val_obj(&e->ord_next->hdr) : keel_val_unit();
                lst = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_list]);
                /* The exact-size boxed array is private until the list is published. */
                KeelObjValArray *va = (KeelObjValArray *)lst->arr;
                va->items[idx++] = keel_val_obj(&tup->hdr);
                keel_gc_wb_obj(rt, &va->hdr, &tup->hdr);
            }
            lst->len = idx;
            frame->hdr.slots[dst] = rt->temp_roots[r_list];
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
        if (strcmp(op, "snapshot") == 0 && argc == 1) {
            KeelObjTable *copy = keel_alloc_table(rt, t->is_map != 0);
            u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
            t = (KeelObjTable *)keel_val_as_obj(u);
            if (t->len) {
                keel_table_share(rt, copy, t);
                t->shared = copy->shared = 1;
            }
            frame->hdr.slots[dst] = keel_val_obj(&copy->hdr);
            return KEEL_OK;
        }
        if ((strcmp(op, "get") == 0 || strcmp(op, "contains") == 0 ||
             strcmp(op, "insert") == 0 || strcmp(op, "remove") == 0) && argc >= 2) {
            /* Fast synchronous path when key hash & bucket equality need no Keel callbacks */
            KeelVal key = frame->hdr.slots[args[1]];
            int64_t h = 0;
            if (keel_try_hash_sync(KEEL_FNV_OFFSET, key, &h, 0)) {
                KeelObjTableEntry *be = keel_table_bucket_head(t, h);
                KeelObjTableEntry *found = NULL;
                bool need_async = false;
                while (be) {
                    if (be->hash == h) {
                        int eq = keel_try_equal_sync(rt, true, be->key, key, 0);
                        if (eq < 0) { need_async = true; break; }
                        if (eq > 0) { found = be; break; }
                    }
                    be = be->bkt_next;
                }
                if (!need_async) {
                    if (strcmp(op, "contains") == 0) {
                        frame->hdr.slots[dst] = keel_val_bool(found != NULL);
                        return KEEL_OK;
                    }
                    if (strcmp(op, "get") == 0) {
                        if (!found) {
                            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                        } else {
                            KeelVal *out = &frame->hdr.slots[dst];
                            *out = keel_ops_box_slot(rt, out, "Option", "Some", found->item);
                        }
                        return KEEL_OK;
                    }
                    if (t->shared && ((strcmp(op, "insert") == 0 && (t->is_map || !found)) ||
                                      (strcmp(op, "remove") == 0 && found))) {
                        t = keel_ops_table_detach(rt, t, &found);
                        u = keel_val_obj(&t->hdr);
                        key = frame->hdr.slots[args[1]];
                    }
                    if (strcmp(op, "insert") == 0) {
                        if (!t->is_map) {
                            bool fresh = (found == NULL);
                            if (fresh) {
                                size_t mark = rt->temp_root_count;
                                size_t r_t = keel_gc_root_push(rt, u);
                                size_t r_k = keel_gc_root_push(rt, key);
                                size_t r_u = keel_gc_root_push(rt, keel_val_unit());
                                keel_table_add_entry_rooted(rt, r_t, h, r_k, r_u);
                                keel_gc_root_pop(rt, mark);
                                bump_mut_version(frame->hdr.slots[args[0]]);
                            }
                            frame->hdr.slots[dst] = keel_val_bool(fresh);
                            return KEEL_OK;
                        } else {
                            KeelVal new_val = (argc >= 3) ? frame->hdr.slots[args[2]] : keel_val_unit();
                            if (found) {
                                KeelVal old = found->item;
                                found->item = new_val;
                                keel_gc_write_barrier(rt, &found->hdr, new_val);
                                bump_mut_version(frame->hdr.slots[args[0]]);
                                KeelVal *out = &frame->hdr.slots[dst];
                                *out = keel_ops_box_slot(rt, out, "Option", "Some", old);
                                return KEEL_OK;
                            }
                            size_t mark = rt->temp_root_count;
                            size_t r_t = keel_gc_root_push(rt, u);
                            size_t r_k = keel_gc_root_push(rt, key);
                            size_t r_v = keel_gc_root_push(rt, new_val);
                            keel_table_add_entry_rooted(rt, r_t, h, r_k, r_v);
                            keel_gc_root_pop(rt, mark);
                            bump_mut_version(frame->hdr.slots[args[0]]);
                            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                            return KEEL_OK;
                        }
                    }
                    if (strcmp(op, "remove") == 0) {
                        bool is_map = (t->is_map != 0);
                        if (!found) {
                            frame->hdr.slots[dst] = is_map
                                ? keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr)
                                : keel_val_bool(false);
                            return KEEL_OK;
                        }
                        KeelVal old_item = found->item;
                        keel_table_remove_entry(rt, t, found);
                        bump_mut_version(frame->hdr.slots[args[0]]);
                        if (!is_map) {
                            frame->hdr.slots[dst] = keel_val_bool(true);
                        } else {
                            KeelVal *out = &frame->hdr.slots[dst];
                            *out = keel_ops_box_slot(rt, out, "Option", "Some", old_item);
                        }
                        return KEEL_OK;
                    }
                }
            }
            /* Fall back to continuation-based table op for nominal Eq/Hashable */
            size_t mark = rt->temp_root_count;
            size_t r_recv = keel_gc_root_push(rt, frame->hdr.slots[args[0]]);
            size_t r_key = keel_gc_root_push(rt, frame->hdr.slots[args[1]]);
            size_t r_val = keel_gc_root_push(rt, argc >= 3 ? frame->hdr.slots[args[2]] : keel_val_unit());
            int32_t st = keel_start_cont_table_op(rt, frame, dst, next_pc, span_id, op, r_recv, r_key, r_val, argc >= 3);
            keel_gc_root_pop(rt, mark);
            return st;
        }
    }

    return keel_rt_str_op(rt, frame, dst, op, args, argc, span_id);
}

int32_t keel_rt_builder_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t layout_kind,
                            int32_t has_base, int32_t base_slot) {
    size_t mark = rt->temp_root_count;
    KeelVal inner;
    if (has_base) {
        /* Aliased until the first write clones it (keel_rt_field_set). */
        inner = frame->hdr.slots[base_slot];
    } else if (layout_kind == KEEL_LAYOUT_BYTES) {
        /* Compact before splitting the (ByteBuilder, Builder) pair across the
         * end of the arena so neither half falls back unnecessarily. */
        if (rt->stack_arena_base != NULL &&
            sizeof(KeelObjByteBuilder) + sizeof(KeelObjBuilder) >
                rt->stack_arena_cap - rt->stack_arena_used) {
            keel_gc_compact_top_frame_arena(rt);
        }
        /* The ByteBuilder wrapper never escapes: BuilderFreeze wraps bb->buf in
         * a fresh heap KeelObjBytes. Its ByteBuf stays on the GC heap. */
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_gc_alloc_scoped(
            rt, KEEL_OBJ_BYTE_BUILDER, sizeof(KeelObjByteBuilder));
        bb->buf = keel_bb_scratch_acquire(rt, bb);
        bb->used = 0;
        inner = keel_val_obj(&bb->hdr);
    } else {
        /* Heap only: BuilderFreeze returns this collection directly in O(1). */
        inner = create_inner_collection(rt, layout_kind);
    }
    size_t r_in = keel_gc_root_push(rt, inner);
    KeelObjBuilder *b = (KeelObjBuilder *)keel_gc_alloc_scoped(rt, KEEL_OBJ_BUILDER, sizeof(KeelObjBuilder));
    inner = rt->temp_roots[r_in];
    b->frozen = 0;
    b->owns_inner = has_base ? 0 : 1;
    b->inner = inner;
    keel_gc_write_barrier(rt, &b->hdr, inner);
    keel_gc_root_pop(rt, mark);
    frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
    return KEEL_OK;
}

int32_t keel_rt_builder_freeze(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t builder_slot) {
    KeelObjBuilder *b = (KeelObjBuilder *)keel_val_as_obj(frame->hdr.slots[builder_slot]);
    if (!b || b->hdr.kind != KEEL_OBJ_BUILDER || b->frozen) {
        return keel_raise_fatal(rt, "invalid verified IR: Builder_freeze", keel_no_span());
    }
    KeelVal inner = b->inner;
    b->frozen = 1;
    b->inner = keel_val_unit();
    KeelObjHdr *io = keel_val_as_obj(inner);
    if (io && io->kind == KEEL_OBJ_BYTE_BUILDER) {
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)io;
        size_t used = bb->used;
        KeelObjByteBuf *buf = bb->buf;
        /* Drop the buffer edge before allocation may trigger GC, so a frozen
         * ByteBuilder still sitting in the stack arena never promotes a dead buf. */
        bb->buf = NULL;
        bb->used = 0;
        if (buf != NULL && buf == rt->bb_scratch) {
            KeelObjByteBuf *final_buf = NULL;
            if (used > 0) {
                final_buf = keel_alloc_byte_buf(rt, used);
                memcpy(final_buf->data, rt->bb_scratch->data, used);
            }
            if (rt->bb_scratch_cap > (4u * 1024u * 1024u)) {
                free(rt->bb_scratch);
                rt->bb_scratch = NULL;
                rt->bb_scratch_cap = 0;
            }
            if (rt->bb_scratch_owner == bb) {
                rt->bb_scratch_owner = NULL;
                rt->bb_scratch_owner_arena_off = SIZE_MAX;
            }
            buf = final_buf;
        }
        size_t mark = rt->temp_root_count;
        size_t r_buf = keel_gc_root_push(rt, buf ? keel_val_obj(&buf->hdr) : keel_val_unit());
        KeelObjBytes *res = keel_alloc_bytes_view(rt, r_buf, 0, used);
        keel_gc_root_pop(rt, mark);
        /* Clear the dead builder slot so amortized arena compaction can reclaim
         * unaliased frozen builders in long loops without per-freeze slot scans. */
        frame->hdr.slots[builder_slot] = keel_val_unit();
        frame->hdr.slots[dst] = keel_val_obj(&res->hdr);
        return KEEL_OK;
    }
    frame->hdr.slots[builder_slot] = keel_val_unit();
    frame->hdr.slots[dst] = inner;
    return KEEL_OK;
}

int32_t keel_rt_cell_new(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t val_slot) {
    KeelObjCell *c = (KeelObjCell *)keel_gc_alloc_young(rt, KEEL_OBJ_CELL, sizeof(KeelObjCell));
    KeelVal v = frame->hdr.slots[val_slot];
    c->val = v;
    keel_gc_write_barrier(rt, &c->hdr, v);
    frame->hdr.slots[dst] = keel_val_obj(&c->hdr);
    return KEEL_OK;
}

int32_t keel_rt_cell_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cell_slot) {
    KeelObjCell *c = (KeelObjCell *)keel_val_as_obj(frame->hdr.slots[cell_slot]);
    if (!c || c->hdr.kind != KEEL_OBJ_CELL) {
        return keel_raise_fatal(rt, "invalid verified IR: Cell_get", keel_no_span());
    }
    frame->hdr.slots[dst] = c->val;
    return KEEL_OK;
}

int32_t keel_rt_cell_set(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cell_slot, int32_t val_slot) {
    KeelObjCell *c = (KeelObjCell *)keel_val_as_obj(frame->hdr.slots[cell_slot]);
    if (!c || c->hdr.kind != KEEL_OBJ_CELL) {
        return keel_raise_fatal(rt, "invalid verified IR: Cell_set", keel_no_span());
    }
    KeelVal v = frame->hdr.slots[val_slot];
    c->val = v;
    keel_gc_write_barrier(rt, &c->hdr, v);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_closure_make(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t fn_id,
                             const int32_t *args, int32_t argc) {
    size_t n = (size_t)(argc > 0 ? argc : 0);
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjClosure), offsetof(KeelObjClosure, captures),
                                     n, sizeof(KeelVal), 0);
    KeelObjClosure *cl = (KeelObjClosure *)keel_gc_alloc_young(rt, KEEL_OBJ_CLOSURE, sz);
    cl->fn_id = fn_id;
    cl->len = n;
    for (size_t i = 0; i < n; i++) {
        KeelVal v = frame->hdr.slots[args[i]];
        cl->captures[i] = v;
        keel_gc_write_barrier(rt, &cl->hdr, v);
    }
    frame->hdr.slots[dst] = keel_val_obj(&cl->hdr);
    return KEEL_OK;
}

int32_t keel_rt_evidence_make(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *owner,
                              const int32_t *args, int32_t argc) {
    size_t n = (size_t)(argc > 0 ? argc : 0);
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjEvidence), offsetof(KeelObjEvidence, deps),
                                     n, sizeof(KeelVal), 0);
    KeelObjEvidence *ev = (KeelObjEvidence *)keel_gc_alloc_young(rt, KEEL_OBJ_EVIDENCE, sz);
    ev->owner = owner;
    ev->len = n;
    for (size_t i = 0; i < n; i++) {
        KeelVal v = frame->hdr.slots[args[i]];
        ev->deps[i] = v;
        keel_gc_write_barrier(rt, &ev->hdr, v);
    }
    frame->hdr.slots[dst] = keel_val_obj(&ev->hdr);
    return KEEL_OK;
}

int32_t keel_rt_ref_eq(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t a_slot, int32_t b_slot) {
    KeelObjHdr *oa = keel_val_as_obj(frame->hdr.slots[a_slot]);
    KeelObjHdr *ob = keel_val_as_obj(frame->hdr.slots[b_slot]);
    if (!oa || !ob || oa->kind != ob->kind ||
        (oa->kind != KEEL_OBJ_CLASS && oa->kind != KEEL_OBJ_MUTABLE)) {
        return keel_raise_fatal(rt, "invalid verified IR: Ref_eq", keel_no_span());
    }
    frame->hdr.slots[dst] = keel_val_bool(oa == ob);
    return KEEL_OK;
}

int32_t keel_rt_trace(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t msg_slot) {
    KeelVal mv = frame->hdr.slots[msg_slot];
    KeelObjHdr *o = keel_val_as_obj(mv);
    if (!o || o->kind != KEEL_OBJ_STRING) {
        return keel_raise_fatal(rt, "invalid verified IR: Trace", keel_no_span());
    }
    if (!rt->ctfe_budget) {
        if (rt->trace_count == rt->trace_cap) {
            size_t new_cap = rt->trace_cap ? rt->trace_cap * 2 : 32;
            KeelVal *nb = (KeelVal *)realloc(rt->traces, new_cap * sizeof(KeelVal));
            if (!nb) abort();
            rt->traces = nb;
            rt->trace_cap = new_cap;
        }
        rt->traces[rt->trace_count++] = mv;
    }
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_atomic_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                          const int32_t *args, int32_t argc, int32_t span_id) {
    if (op[0] == 'n' && strcmp(op, "new") == 0 && argc == 1) {
        KeelObjAtomic *a = (KeelObjAtomic *)keel_gc_alloc_young(rt, KEEL_OBJ_ATOMIC, sizeof(KeelObjAtomic));
        KeelVal v = frame->hdr.slots[args[0]];
        a->val = v;
        keel_gc_write_barrier(rt, &a->hdr, v);
        frame->hdr.slots[dst] = keel_val_obj(&a->hdr);
        return KEEL_OK;
    }
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Atomic_op", span_id);
    KeelObjAtomic *a = (KeelObjAtomic *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!a || a->hdr.kind != KEEL_OBJ_ATOMIC) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Atomic_op", span_id);
    }
    switch (op[0]) {
    case 'f':
        if (strcmp(op, "fetch_add") == 0 && argc == 2) {
            KeelVal delta = frame->hdr.slots[args[1]];
            if (a->val.tag != KEEL_VAL_INT || delta.tag != KEEL_VAL_INT) {
                return keel_raise_fatal_span_id(rt, "invalid verified IR: fetch_add", span_id);
            }
            int64_t old = a->val.payload;
            int64_t sum = 0;
            if (!keel_int_checked_add(old, delta.payload, &sum)) {
                return keel_raise_panic(rt, frame, "integer overflow", span_id);
            }
            a->val = keel_val_int(sum);
            frame->hdr.slots[dst] = keel_val_int(old);
            return KEEL_OK;
        }
        break;
    case 'l':
        if (strcmp(op, "load") == 0 && argc == 1) {
            frame->hdr.slots[dst] = a->val;
            return KEEL_OK;
        }
        break;
    case 's':
        if (strcmp(op, "store") == 0 && argc == 2) {
            KeelVal v = frame->hdr.slots[args[1]];
            a->val = v;
            keel_gc_write_barrier(rt, &a->hdr, v);
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        break;
    case 'c':
        if (strcmp(op, "compare_exchange") == 0 && argc == 3) {
            KeelVal old = a->val;
            KeelVal expected = frame->hdr.slots[args[1]];
            KeelVal next = frame->hdr.slots[args[2]];
            bool equal = (keel_try_equal_sync(rt, false, old, expected, 0) > 0);
            size_t mark = rt->temp_root_count;
            size_t r_old = keel_gc_root_push(rt, old);
            if (equal) {
                a->val = next;
                keel_gc_write_barrier(rt, &a->hdr, next);
                KeelObjVariant *okv = keel_alloc_variant1(rt, "Result", "Ok", r_old);
                frame->hdr.slots[dst] = keel_val_obj(&okv->hdr);
            } else {
                KeelObjVariant *errv = keel_alloc_variant1(rt, "Result", "Err", r_old);
                frame->hdr.slots[dst] = keel_val_obj(&errv->hdr);
            }
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
        break;
    default:
        break;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Atomic_op", span_id);
}

/* Post-commit panic helper for preflight-guarded `/ Mut` fastcc leaves.
 * Temporarily links a zero-slot synthetic KeelFrame for exact backtrace parity,
 * sets pending_panic, and returns KEEL_STEP_PANICKED (2) with zero PC-0 replay. */
int32_t keel_fast_mut_panic(KeelRt *rt, KeelFrame *caller, int32_t fn_id,
                            int32_t call_span_id, const char *msg, int32_t panic_span_id) {
    if (!rt) return KEEL_STEP_PANICKED;
    int32_t saved_caller_span = caller ? caller->last_span : -1;
    if (caller && call_span_id >= 0) caller->last_span = call_span_id;
    KeelObjTask *task = rt->current_task;
    KeelFrame synth;
    memset(&synth, 0, sizeof(synth));
    synth.kind = KEEL_FRAME_LLVM;
    synth.fn_id = fn_id;
    synth.depth = caller ? (caller->depth + 1) : 1;
    synth.last_span = (panic_span_id >= 0) ? panic_span_id : call_span_id;
    synth.parent = caller;
    KeelFrame *saved_top = task ? task->top_frame : NULL;
    if (task && saved_top == caller) {
        task->top_frame = &synth;
    }
    int32_t st = keel_raise_panic(rt, &synth, msg ? msg : "panic", synth.last_span);
    if (task && task->top_frame == &synth) {
        task->top_frame = saved_top;
    }
    if (caller) caller->last_span = saved_caller_span;
    return st;
}
