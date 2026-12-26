#include "keel_rt_internal.h"
#include "keel_cabi_check.h"

/* ============================================================================
 * UTF-8 Validation, Encoding & Decoding
 * ============================================================================ */

static size_t utf8_encode_one(int64_t cp, char out[4]) {
    uint32_t u = (uint32_t)cp;
    if (u < 0x80u) {
        out[0] = (char)u;
        return 1;
    } else if (u < 0x800u) {
        out[0] = (char)(0xC0u | (u >> 6));
        out[1] = (char)(0x80u | (u & 0x3Fu));
        return 2;
    } else if (u < 0x10000u) {
        out[0] = (char)(0xE0u | (u >> 12));
        out[1] = (char)(0x80u | ((u >> 6) & 0x3Fu));
        out[2] = (char)(0x80u | (u & 0x3Fu));
        return 3;
    } else {
        out[0] = (char)(0xF0u | (u >> 18));
        out[1] = (char)(0x80u | ((u >> 12) & 0x3Fu));
        out[2] = (char)(0x80u | ((u >> 6) & 0x3Fu));
        out[3] = (char)(0x80u | (u & 0x3Fu));
        return 4;
    }
}

static bool utf8_is_valid(const uint8_t *data, size_t len) {
    if (len == 0) return true;
    if (!data) return keel_cabi_check_utf8(data, len) != 0;
    size_t ascii = keel_ascii_prefix_len(data, len);
    if (ascii == len) return true;
    return keel_cabi_check_utf8(data + ascii, len - ascii) != 0;
}

bool keel_utf8_is_valid(const uint8_t *data, size_t len) {
    return utf8_is_valid(data, len);
}


/* ============================================================================
 * String Builder, OCaml Escaping, show_value, and JSON Formatting
 * ============================================================================ */

void keel_sb_init(KeelStrBuf *sb) {
    sb->data = NULL;
    sb->len = 0;
    sb->cap = 0;
}

void keel_sb_free(KeelStrBuf *sb) {
    free(sb->data);
    sb->data = NULL;
    sb->len = 0;
    sb->cap = 0;
}

static void sb_reserve(KeelStrBuf *sb, size_t extra) {
    if (extra > SIZE_MAX - sb->len || sb->len + extra >= SIZE_MAX) abort();
    size_t need = sb->len + extra + 1;
    if (need <= sb->cap) return;
    size_t new_cap = sb->cap ? ((sb->cap > SIZE_MAX / 2) ? need : sb->cap * 2) : 64;
    while (new_cap < need) {
        new_cap = (new_cap > SIZE_MAX / 2) ? need : new_cap * 2;
    }
    char *nb = (char *)realloc(sb->data, new_cap);
    if (!nb) abort();
    sb->data = nb;
    sb->cap = new_cap;
}

void keel_sb_append_mem(KeelStrBuf *sb, const char *s, size_t n) {
    sb_reserve(sb, n);
    if (n > 0) memcpy(sb->data + sb->len, s, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

void keel_sb_append_str(KeelStrBuf *sb, const char *s) {
    keel_sb_append_mem(sb, s, strlen(s));
}

void keel_sb_append_char(KeelStrBuf *sb, char c) {
    sb_reserve(sb, 1);
    sb->data[sb->len++] = c;
    sb->data[sb->len] = '\0';
}

void keel_sb_append_ocaml_escaped(KeelStrBuf *sb, const uint8_t *bytes, size_t len) {
    keel_sb_append_char(sb, '"');
    for (size_t i = 0; i < len; i++) {
        uint8_t b = bytes[i];
        if (b == 0x22) keel_sb_append_mem(sb, "\\\"", 2);
        else if (b == 0x5c) keel_sb_append_mem(sb, "\\\\", 2);
        else if (b == 0x0a) keel_sb_append_mem(sb, "\\n", 2);
        else if (b == 0x0d) keel_sb_append_mem(sb, "\\r", 2);
        else if (b == 0x09) keel_sb_append_mem(sb, "\\t", 2);
        else if (b == 0x08) keel_sb_append_mem(sb, "\\b", 2);
        else if (b >= 0x20 && b <= 0x7e) keel_sb_append_char(sb, (char)b);
        else {
            char esc[5];
            esc[0] = '\\';
            esc[1] = (char)('0' + (b / 100));
            esc[2] = (char)('0' + ((b / 10) % 10));
            esc[3] = (char)('0' + (b % 10));
            esc[4] = '\0';
            keel_sb_append_mem(sb, esc, 4);
        }
    }
    keel_sb_append_char(sb, '"');
}

void keel_sb_append_json_latin1(KeelStrBuf *sb, const char *s, size_t len) {
    keel_sb_append_char(sb, '"');
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"') keel_sb_append_mem(sb, "\\\"", 2);
        else if (c == '\\') keel_sb_append_mem(sb, "\\\\", 2);
        else if (c < 0x20u || c >= 0x80u) {
            char esc[8];
            snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)c);
            keel_sb_append_mem(sb, esc, 6);
        } else {
            keel_sb_append_char(sb, (char)c);
        }
    }
    keel_sb_append_char(sb, '"');
}

void keel_sb_append_json_str(KeelStrBuf *sb, const char *s, size_t len) {
    bool valid_utf8 = utf8_is_valid((const uint8_t *)s, len);
    keel_sb_append_char(sb, '"');
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"') keel_sb_append_mem(sb, "\\\"", 2);
        else if (c == '\\') keel_sb_append_mem(sb, "\\\\", 2);
        else if (c < 0x20u || (!valid_utf8 && c >= 0x80u)) {
            char esc[8];
            snprintf(esc, sizeof(esc), "\\u%04x", (unsigned)c);
            keel_sb_append_mem(sb, esc, 6);
        } else {
            keel_sb_append_char(sb, (char)c);
        }
    }
    keel_sb_append_char(sb, '"');
}

static size_t keel_fmt_i64(int64_t val, char *buf) {
    uint64_t mag = (val < 0) ? (0ULL - (uint64_t)val) : (uint64_t)val;
    char rev[24];
    size_t rlen = 0;
    do {
        rev[rlen++] = (char)('0' + (mag % 10ULL));
        mag /= 10ULL;
    } while (mag != 0ULL);
    size_t pos = 0;
    if (val < 0) buf[pos++] = '-';
    while (rlen > 0) buf[pos++] = rev[--rlen];
    buf[pos] = '\0';
    return pos;
}

void keel_sb_show_value(const KeelRt *rt, KeelStrBuf *sb, KeelVal v) {
    switch ((KeelValTag)v.tag) {
    case KEEL_VAL_UNIT:
        keel_sb_append_str(sb, "unit");
        return;
    case KEEL_VAL_BOOL:
        keel_sb_append_str(sb, v.payload ? "true" : "false");
        return;
    case KEEL_VAL_INT: {
        char buf[32];
        size_t n = keel_fmt_i64(v.payload, buf);
        keel_sb_append_mem(sb, buf, n);
        return;
    }
    case KEEL_VAL_FLOAT: {
        char buf[64];
        keel_format_float(keel_val_as_float(v), buf, sizeof(buf));
        keel_sb_append_str(sb, buf);
        return;
    }
    case KEEL_VAL_RUNE: {
        char u[4];
        size_t n = utf8_encode_one(v.payload, u);
        keel_sb_append_char(sb, '\'');
        keel_sb_append_mem(sb, u, n);
        keel_sb_append_char(sb, '\'');
        return;
    }
    case KEEL_VAL_OBJ: {
        KeelObjHdr *o = keel_val_as_obj(v);
        if (!o) {
            keel_sb_append_str(sb, "<null>");
            return;
        }
        switch ((KeelObjKind)o->kind) {
        case KEEL_OBJ_STRING: {
            KeelObjString *s = (KeelObjString *)o;
            keel_sb_append_ocaml_escaped(sb, (const uint8_t *)s->data, s->len);
            return;
        }
        case KEEL_OBJ_BYTES: {
            KeelObjBytes *b = (KeelObjBytes *)o;
            keel_sb_append_str(sb, "Bytes(");
            const uint8_t *ptr = (b->buf && b->len > 0) ? (b->buf->data + b->start) : (const uint8_t *)"";
            keel_sb_append_ocaml_escaped(sb, ptr, b->len);
            keel_sb_append_char(sb, ')');
            return;
        }
        case KEEL_OBJ_RANGE: {
            KeelObjRange *r = (KeelObjRange *)o;
            char buf[64];
            int n = snprintf(buf, sizeof(buf), "%" PRId64 "%s%" PRId64,
                             r->start, r->inclusive ? ".." : "..<", r->stop);
            keel_sb_append_mem(sb, buf, (size_t)n);
            return;
        }
        case KEEL_OBJ_SIMD:
            keel_simd_append_show(sb, (const KeelObjSimd *)o);
            return;
        case KEEL_OBJ_FAILURE: {
            KeelObjFailure *f = (KeelObjFailure *)o;
            keel_sb_append_str(sb, "Failure(");
            keel_sb_append_ocaml_escaped(sb, (const uint8_t *)f->primary->data, f->primary->len);
            keel_sb_append_str(sb, ", [");
            for (size_t i = 0; i < f->sup_len; i++) {
                if (i > 0) keel_sb_append_str(sb, ", ");
                KeelObjString *sm = (KeelObjString *)keel_val_as_obj(f->sup_msgs->items[i]);
                keel_sb_append_ocaml_escaped(sb, (const uint8_t *)sm->data, sm->len);
            }
            keel_sb_append_str(sb, "])");
            return;
        }
        case KEEL_OBJ_TUPLE: {
            KeelObjTuple *t = (KeelObjTuple *)o;
            keel_sb_append_char(sb, '(');
            for (size_t i = 0; i < t->len; i++) {
                if (i > 0) keel_sb_append_str(sb, ", ");
                keel_sb_show_value(rt, sb, t->items[i]);
            }
            keel_sb_append_char(sb, ')');
            return;
        }
        case KEEL_OBJ_VARIANT: {
            KeelObjVariant *va = (KeelObjVariant *)o;
            keel_sb_append_char(sb, '.');
            keel_sb_append_str(sb, va->tag);
            if (va->len > 0) {
                keel_sb_append_char(sb, '(');
                for (size_t i = 0; i < va->len; i++) {
                    if (i > 0) keel_sb_append_str(sb, ", ");
                    keel_sb_show_value(rt, sb, va->items[i]);
                }
                keel_sb_append_char(sb, ')');
            }
            return;
        }
        case KEEL_OBJ_RECORD: {
            KeelObjRecord *r = (KeelObjRecord *)o;
            const KeelSchema *sc = &rt->mod->schemas[r->schema_id];
            keel_sb_append_char(sb, '{');
            for (size_t i = 0; i < r->len; i++) {
                if (i > 0) keel_sb_append_str(sb, ", ");
                keel_sb_append_str(sb, sc->fields[i]);
                keel_sb_append_str(sb, " = ");
                keel_sb_show_value(rt, sb, r->fields[i]);
            }
            keel_sb_append_char(sb, '}');
            return;
        }
        case KEEL_OBJ_CLASS: {
            KeelObjClass *c = (KeelObjClass *)o;
            const KeelSchema *sc = &rt->mod->schemas[c->schema_id];
            keel_sb_append_char(sb, '<');
            keel_sb_append_str(sb, sc->name);
            keel_sb_append_char(sb, '>');
            return;
        }
        case KEEL_OBJ_LIST: {
            KeelObjList *l = (KeelObjList *)o;
            keel_sb_append_char(sb, '[');
            for (size_t i = 0; i < l->len; i++) {
                if (i > 0) keel_sb_append_str(sb, ", ");
                keel_sb_show_value(rt, sb, keel_list_get(l, i));
            }
            keel_sb_append_char(sb, ']');
            return;
        }
        case KEEL_OBJ_TABLE: {
            KeelObjTable *t = (KeelObjTable *)o;
            keel_sb_append_str(sb, t->is_map ? "Map[" : "Set[");
            if (t->meta) {
                bool first = true;
                for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
                    if (!first) keel_sb_append_str(sb, ", ");
                    first = false;
                    if (t->is_map) {
                        keel_sb_append_char(sb, '(');
                        keel_sb_show_value(rt, sb, keel_table_key_get(t, cur));
                        keel_sb_append_str(sb, ", ");
                        keel_sb_show_value(rt, sb, keel_table_item_get(t, cur));
                        keel_sb_append_char(sb, ')');
                    } else {
                        keel_sb_show_value(rt, sb, keel_table_key_get(t, cur));
                    }
                }
            }
            keel_sb_append_char(sb, ']');
            return;
        }
        case KEEL_OBJ_MUTABLE:
            keel_sb_append_str(sb, "<mutable collection>");
            return;
        case KEEL_OBJ_BUILDER:
        case KEEL_OBJ_BYTE_BUILDER:
            keel_sb_append_str(sb, "<builder>");
            return;
        case KEEL_OBJ_SLICE:
            keel_sb_append_str(sb, "<ByteSlice>");
            return;
        case KEEL_OBJ_CLOSURE: {
            KeelObjClosure *cl = (KeelObjClosure *)o;
            keel_sb_append_str(sb, "<fn ");
            keel_sb_append_str(sb, rt->mod->fns[cl->fn_id].name);
            keel_sb_append_char(sb, '>');
            return;
        }
        case KEEL_OBJ_EVIDENCE: {
            KeelObjEvidence *ev = (KeelObjEvidence *)o;
            keel_sb_append_str(sb, "<witness ");
            keel_sb_append_str(sb, ev->owner);
            keel_sb_append_char(sb, '>');
            return;
        }
        case KEEL_OBJ_CELL:
            keel_sb_append_str(sb, "<cell>");
            return;
        case KEEL_OBJ_ATOMIC:
            keel_sb_append_str(sb, "<Atomic>");
            return;
        case KEEL_OBJ_MUTEX:
            keel_sb_append_str(sb, "<Mutex>");
            return;
        case KEEL_OBJ_GUARD:
            keel_sb_append_str(sb, "<MutexGuard>");
            return;
        case KEEL_OBJ_CHANNEL:
            keel_sb_append_str(sb, "<Channel>");
            return;
        case KEEL_OBJ_TASK:
            keel_sb_append_str(sb, "<Task>");
            return;
        case KEEL_OBJ_SCOPE:
            keel_sb_append_str(sb, "<scope>");
            return;
        case KEEL_OBJ_HASH_STATE:
            keel_sb_append_str(sb, "<HashState>");
            return;
        default:
            keel_sb_append_str(sb, "<object>");
            return;
        }
    }
    }
}

KeelVal keel_scalar_string_val(KeelRt *rt, KeelVal v, bool *ok_out) {
    *ok_out = true;
    switch ((KeelValTag)v.tag) {
    case KEEL_VAL_UNIT:
        return keel_val_obj(&keel_alloc_string(rt, "unit", 4)->hdr);
    case KEEL_VAL_BOOL:
        return keel_val_obj(&keel_alloc_string(rt, v.payload ? "true" : "false", v.payload ? 4 : 5)->hdr);
    case KEEL_VAL_INT: {
        char buf[32];
        size_t n = keel_fmt_i64(v.payload, buf);
        return keel_val_obj(&keel_alloc_string(rt, buf, n)->hdr);
    }
    case KEEL_VAL_FLOAT: {
        char buf[64];
        keel_format_float(keel_val_as_float(v), buf, sizeof(buf));
        return keel_val_obj(&keel_alloc_string(rt, buf, strlen(buf))->hdr);
    }
    case KEEL_VAL_RUNE: {
        char u[4];
        size_t n = utf8_encode_one(v.payload, u);
        return keel_val_obj(&keel_alloc_string(rt, u, n)->hdr);
    }
    case KEEL_VAL_OBJ: {
        KeelObjHdr *o = keel_val_as_obj(v);
        if (o && o->kind == KEEL_OBJ_STRING) return v;
        if (o && o->kind == KEEL_OBJ_SIMD) return keel_simd_show_val(rt, (const KeelObjSimd *)o);
        break;
    }
    }
    *ok_out = false;
    return keel_val_unit();
}

KeelVal keel_unwrap_contents(KeelVal v, bool *frozen_err) {
    *frozen_err = false;
    KeelObjHdr *o = keel_val_as_obj(v);
    if (!o) return v;
    if (o->kind == KEEL_OBJ_BUILDER) {
        KeelObjBuilder *b = (KeelObjBuilder *)o;
        if (b->frozen) {
            *frozen_err = true;
            return keel_val_unit();
        }
        return b->inner;
    }
    if (o->kind == KEEL_OBJ_MUTABLE) {
        KeelObjMutable *m = (KeelObjMutable *)o;
        return m->inner;
    }
    return v;
}

bool keel_get_byte_view(KeelVal raw, KeelObjByteBuf **out_buf, size_t *out_start, size_t *out_len) {
    bool frozen = false;
    KeelVal v = keel_unwrap_contents(raw, &frozen);
    if (frozen) return false;
    KeelObjHdr *o = keel_val_as_obj(v);
    if (!o) return false;
    if (o->kind == KEEL_OBJ_BYTES) {
        KeelObjBytes *b = (KeelObjBytes *)o;
        *out_buf = b->buf;
        *out_start = b->start;
        *out_len = b->len;
        return true;
    }
    if (o->kind == KEEL_OBJ_SLICE) {
        KeelObjSlice *s = (KeelObjSlice *)o;
        *out_buf = s->buf;
        *out_start = s->start;
        *out_len = s->len;
        return true;
    }
    if (o->kind == KEEL_OBJ_BYTE_BUILDER) {
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)o;
        *out_buf = bb->buf;
        *out_start = 0;
        *out_len = bb->used;
        return true;
    }
    return false;
}

bool keel_ops_obj_length(KeelVal unwrapped, size_t *out_len) {
    KeelObjHdr *o = keel_val_as_obj(unwrapped);
    if (!o) return false;
    switch ((KeelObjKind)o->kind) {
    case KEEL_OBJ_LIST: *out_len = ((KeelObjList *)o)->len; return true;
    case KEEL_OBJ_TABLE: *out_len = ((KeelObjTable *)o)->len; return true;
    case KEEL_OBJ_BYTES: *out_len = ((KeelObjBytes *)o)->len; return true;
    case KEEL_OBJ_SLICE: *out_len = ((KeelObjSlice *)o)->len; return true;
    case KEEL_OBJ_BYTE_BUILDER: *out_len = ((KeelObjByteBuilder *)o)->used; return true;
    default: return false;
    }
}

bool keel_ops_check_bounds(size_t length, int64_t first, int64_t last, bool inclusive,
                           size_t *out_start, size_t *out_len) {
    int64_t limit = (int64_t)length;
    if (first < 0 || first > last || last > limit || (inclusive && last == limit)) {
        return false;
    }
    *out_start = (size_t)first;
    *out_len = (size_t)(last - first) + (inclusive ? 1u : 0u);
    return true;
}
