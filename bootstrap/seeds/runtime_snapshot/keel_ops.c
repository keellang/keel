#include "keel_rt_internal.h"
#include "keel_cabi_check.h"
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <windows.h>

static bool win32_write_all_handle(HANDLE h, const uint8_t *data, size_t len) {
    if (h == NULL || h == INVALID_HANDLE_VALUE) return false;
    size_t off = 0;
    while (off < len) {
        size_t rem = len - off;
        DWORD chunk = rem > 0x40000000u ? (DWORD)0x40000000u : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(h, data + off, chunk, &written, NULL) || written == 0) return false;
        off += (size_t)written;
    }
    return true;
}
#else
#include <unistd.h>
#endif

/* ============================================================================
 * Spans & Low-Level Helpers
 * ============================================================================ */

KeelSpan keel_no_span(void) {
    KeelSpan s;
    s.source = "";
    s.start = 0;
    s.stop = 0;
    s.line = 0;
    s.col = 0;
    return s;
}

KeelSpan keel_get_span(const KeelRt *rt, int32_t span_id) {
    if (rt && rt->mod && rt->mod->spans && span_id >= 0 && span_id < rt->mod->span_count) {
        KeelSpan s = rt->mod->spans[span_id];
        if (!s.source) s.source = "";
        return s;
    }
    return keel_no_span();
}

/* ============================================================================
 * Heap Object Allocators (All GC-safe!)
 * ============================================================================ */

KeelObjString *keel_alloc_string(KeelRt *rt, const char *data, size_t len) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjString), offsetof(KeelObjString, data), len, 1, 1);
    KeelObjString *s = (KeelObjString *)keel_gc_alloc_young(rt, KEEL_OBJ_STRING, sz);
    s->len = len;
    if (len > 0 && data) {
        memcpy(s->data, data, len);
    }
    s->data[len] = '\0';
    return s;
}

KeelObjByteBuf *keel_alloc_byte_buf(KeelRt *rt, size_t cap) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjByteBuf), offsetof(KeelObjByteBuf, data), cap, 1, 0);
    KeelObjByteBuf *b = (KeelObjByteBuf *)keel_gc_alloc_young(rt, KEEL_OBJ_BYTE_BUF, sz);
    b->cap = cap;
    return b;
}

KeelObjBytes *keel_alloc_bytes_copy(KeelRt *rt, const uint8_t *data, size_t len) {
    size_t mark = rt->temp_root_count;
    KeelObjByteBuf *buf = NULL;
    size_t r_buf = 0;
    if (len > 0) {
        buf = keel_alloc_byte_buf(rt, len);
        if (data) memcpy(buf->data, data, len);
        r_buf = keel_gc_root_push(rt, keel_val_obj(&buf->hdr));
    }
    KeelObjBytes *b = (KeelObjBytes *)keel_gc_alloc_young(rt, KEEL_OBJ_BYTES, sizeof(KeelObjBytes));
    if (len > 0) {
        buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
        b->buf = buf;
        keel_gc_write_barrier_obj(rt, &b->hdr, &buf->hdr);
    } else {
        b->buf = NULL;
    }
    b->start = 0;
    b->len = len;
    keel_gc_root_pop(rt, mark);
    return b;
}

KeelObjBytes *keel_alloc_bytes_view(KeelRt *rt, size_t buf_root, size_t start, size_t len) {
    KeelObjBytes *b = (KeelObjBytes *)keel_gc_alloc_young(rt, KEEL_OBJ_BYTES, sizeof(KeelObjBytes));
    KeelObjByteBuf *buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[buf_root]);
    b->buf = buf;
    b->start = start;
    b->len = len;
    if (buf) keel_gc_write_barrier_obj(rt, &b->hdr, &buf->hdr);
    return b;
}

KeelObjSlice *keel_alloc_slice_view(KeelRt *rt, size_t buf_root, size_t start, size_t len) {
    KeelObjSlice *s = (KeelObjSlice *)keel_gc_alloc_young(rt, KEEL_OBJ_SLICE, sizeof(KeelObjSlice));
    KeelObjByteBuf *buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[buf_root]);
    s->buf = buf;
    s->start = start;
    s->len = len;
    if (buf) keel_gc_write_barrier_obj(rt, &s->hdr, &buf->hdr);
    return s;
}

KeelObjByteBuilder *keel_alloc_byte_builder(KeelRt *rt) {
    KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_gc_alloc_young(
        rt, KEEL_OBJ_BYTE_BUILDER, sizeof(KeelObjByteBuilder));
    bb->buf = NULL;
    bb->used = 0;
    return bb;
}

KeelObjRawBuf *keel_alloc_raw_buf(KeelRt *rt, size_t byte_len) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjRawBuf), offsetof(KeelObjRawBuf, data), byte_len, 1, 0);
    KeelObjRawBuf *rb = (KeelObjRawBuf *)keel_gc_alloc_young(rt, KEEL_OBJ_RAW_BUF, sz);
    rb->byte_len = byte_len;
    return rb;
}

KeelObjValArray *keel_alloc_val_array(KeelRt *rt, size_t cap) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjValArray), offsetof(KeelObjValArray, items),
                                     cap, sizeof(KeelVal), 0);
    KeelObjValArray *a = (KeelObjValArray *)keel_gc_alloc_young(rt, KEEL_OBJ_VAL_ARRAY, sz);
    a->cap = cap;
    /* Memory is zeroed by allocator => tag == KEEL_VAL_UNIT, payload == 0 */
    return a;
}

KeelObjI64Array *keel_alloc_i64_array(KeelRt *rt, size_t cap) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjI64Array), offsetof(KeelObjI64Array, items),
                                     cap, sizeof(int64_t), 0);
    KeelObjI64Array *a = (KeelObjI64Array *)keel_gc_alloc_young(rt, KEEL_OBJ_I64_ARRAY, sz);
    a->cap = cap;
    return a;
}

KeelObjF64Array *keel_alloc_f64_array(KeelRt *rt, size_t cap) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjF64Array), offsetof(KeelObjF64Array, items),
                                     cap, sizeof(uint64_t), 0);
    KeelObjF64Array *a = (KeelObjF64Array *)keel_gc_alloc_young(rt, KEEL_OBJ_F64_ARRAY, sz);
    a->cap = cap;
    return a;
}

KeelObjList *keel_alloc_list_typed(KeelRt *rt, size_t initial_cap, KeelListElemKind elem_kind) {
    size_t mark = rt->temp_root_count;
    size_t r_arr = 0;
    if (initial_cap > 0) {
        KeelObjHdr *arr = NULL;
        if (elem_kind == KEEL_LIST_ELEM_I64) {
            arr = &keel_alloc_i64_array(rt, initial_cap)->hdr;
        } else if (elem_kind == KEEL_LIST_ELEM_F64) {
            arr = &keel_alloc_f64_array(rt, initial_cap)->hdr;
        } else {
            arr = &keel_alloc_val_array(rt, initial_cap)->hdr;
        }
        r_arr = keel_gc_root_push(rt, keel_val_obj(arr));
    }
    KeelObjList *l = (KeelObjList *)keel_gc_alloc_young(rt, KEEL_OBJ_LIST, sizeof(KeelObjList));
    l->len = 0;
    l->elem_kind = (uint8_t)elem_kind;
    if (initial_cap > 0) {
        KeelObjHdr *arr = keel_val_as_obj(rt->temp_roots[r_arr]);
        l->arr = arr;
        keel_gc_write_barrier_obj(rt, &l->hdr, arr);
    } else {
        l->arr = NULL;
    }
    keel_gc_root_pop(rt, mark);
    return l;
}

KeelObjList *keel_alloc_list(KeelRt *rt, size_t initial_cap) {
    return keel_alloc_list_typed(rt, initial_cap, KEEL_LIST_ELEM_VAL);
}

KeelObjTable *keel_alloc_table(KeelRt *rt, bool is_map) {
    KeelObjTable *t = (KeelObjTable *)keel_gc_alloc_young(rt, KEEL_OBJ_TABLE, sizeof(KeelObjTable));
    t->is_map = is_map ? 1 : 0;
    t->shared = 0;
    t->len = 0;
    t->bucket_cap = 0;
    t->ord_head = NULL;
    t->ord_tail = NULL;
    t->buckets = NULL;
    return t;
}

KeelObjVariant *keel_alloc_variant0(KeelRt *rt, const char *owner, const char *tag) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                     0, sizeof(KeelVal), 0);
    KeelObjVariant *v = (KeelObjVariant *)keel_gc_alloc_young(rt, KEEL_OBJ_VARIANT, sz);
    v->owner = owner;
    v->tag = tag;
    v->len = 0;
    return v;
}

KeelObjVariant *keel_ops_alloc_unary(KeelRt *rt, const char *owner, const char *tag) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                     1, sizeof(KeelVal), 0);
    KeelObjVariant *v = (KeelObjVariant *)keel_gc_alloc_young(rt, KEEL_OBJ_VARIANT, sz);
    v->owner = owner;
    v->tag = tag;
    v->len = 1;
    return v;
}

KeelObjVariant *keel_alloc_variant1(KeelRt *rt, const char *owner, const char *tag, size_t val_root) {
    KeelObjVariant *v = keel_ops_alloc_unary(rt, owner, tag);
    KeelVal item = rt->temp_roots[val_root];
    v->items[0] = item;
    keel_gc_write_barrier(rt, &v->hdr, item);
    return v;
}

/* The destination is a traced slot. Once all inputs have been consumed,
 * it can root the payload across allocation even when dst aliases an input. */
static KeelVal box_slot(KeelRt *rt, KeelVal *slot, const char *owner, const char *tag, KeelVal item) {
    *slot = item;
    KeelObjVariant *v = keel_ops_alloc_unary(rt, owner, tag);
    v->items[0] = *slot;
    keel_gc_write_barrier(rt, &v->hdr, *slot);
    return keel_val_obj(&v->hdr);
}

KeelObjFailure *keel_alloc_failure(KeelRt *rt, const char *primary, size_t primary_len, KeelSpan at) {
    size_t mark = rt->temp_root_count;
    KeelObjString *ps = keel_alloc_string(rt, primary, primary_len);
    size_t r_ps = keel_gc_root_push(rt, keel_val_obj(&ps->hdr));
    KeelObjFailure *f = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));
    ps = (KeelObjString *)keel_val_as_obj(rt->temp_roots[r_ps]);
    f->primary = ps;
    f->at = at;
    f->sup_len = 0;
    f->sup_msgs = NULL;
    f->sup_spans = NULL;
    f->bt_frames = NULL;
    f->bt_len = 0;
    f->bt_omitted = 0;
    keel_gc_write_barrier_obj(rt, &f->hdr, &ps->hdr);
    keel_gc_root_pop(rt, mark);
    return f;
}

KeelObjFailure *keel_failure_append(KeelRt *rt, size_t base_root, size_t extra_root) {
    size_t mark = rt->temp_root_count;
    KeelObjFailure *base = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[base_root]);
    KeelObjFailure *extra = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[extra_root]);
    if (base->sup_len > SIZE_MAX - 1 || extra->sup_len > SIZE_MAX - 1 - base->sup_len) abort();
    size_t total_sup = base->sup_len + 1 + extra->sup_len;
    if (total_sup > SIZE_MAX / sizeof(KeelSpan)) abort();

    KeelObjValArray *msgs = keel_alloc_val_array(rt, total_sup);
    size_t r_msgs = keel_gc_root_push(rt, keel_val_obj(&msgs->hdr));
    KeelObjRawBuf *spans = keel_alloc_raw_buf(rt, total_sup * sizeof(KeelSpan));
    size_t r_spans = keel_gc_root_push(rt, keel_val_obj(&spans->hdr));
    KeelObjFailure *nf = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));

    /* Reload after GC-triggering allocations */
    base = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[base_root]);
    extra = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[extra_root]);
    msgs = (KeelObjValArray *)keel_val_as_obj(rt->temp_roots[r_msgs]);
    spans = (KeelObjRawBuf *)keel_val_as_obj(rt->temp_roots[r_spans]);

    KeelSpan *dst_spans = (KeelSpan *)(void *)spans->data;
    size_t pos = 0;
    if (base->sup_len > 0) {
        KeelSpan *src_spans = (KeelSpan *)(void *)base->sup_spans->data;
        for (size_t i = 0; i < base->sup_len; i++) {
            msgs->items[pos] = base->sup_msgs->items[i];
            keel_gc_write_barrier(rt, &msgs->hdr, msgs->items[pos]);
            dst_spans[pos] = src_spans[i];
            pos++;
        }
    }
    msgs->items[pos] = keel_val_obj(&extra->primary->hdr);
    keel_gc_write_barrier_obj(rt, &msgs->hdr, &extra->primary->hdr);
    dst_spans[pos] = extra->at;
    pos++;
    if (extra->sup_len > 0) {
        KeelSpan *src_spans = (KeelSpan *)(void *)extra->sup_spans->data;
        for (size_t i = 0; i < extra->sup_len; i++) {
            msgs->items[pos] = extra->sup_msgs->items[i];
            keel_gc_write_barrier(rt, &msgs->hdr, msgs->items[pos]);
            dst_spans[pos] = src_spans[i];
            pos++;
        }
    }

    nf->primary = base->primary;
    nf->at = base->at;
    nf->sup_len = total_sup;
    nf->sup_msgs = msgs;
    nf->sup_spans = spans;
    if (base->bt_frames && base->bt_len > 0) {
        nf->bt_frames = base->bt_frames;
        nf->bt_len = base->bt_len;
        nf->bt_omitted = base->bt_omitted;
    } else if (extra->bt_frames && extra->bt_len > 0) {
        nf->bt_frames = extra->bt_frames;
        nf->bt_len = extra->bt_len;
        nf->bt_omitted = extra->bt_omitted;
    } else {
        nf->bt_frames = NULL;
        nf->bt_len = 0;
        nf->bt_omitted = 0;
    }
    keel_gc_write_barrier_obj(rt, &nf->hdr, &nf->primary->hdr);
    keel_gc_write_barrier_obj(rt, &nf->hdr, &msgs->hdr);
    keel_gc_write_barrier_obj(rt, &nf->hdr, &spans->hdr);
    if (nf->bt_frames) keel_gc_write_barrier_obj(rt, &nf->hdr, &nf->bt_frames->hdr);
    keel_gc_root_pop(rt, mark);
    return nf;
}

KeelObjFailure *keel_failure_from_messages(KeelRt *rt, size_t base_root, bool has_base, size_t child_fail_root) {
    KeelObjFailure *cf = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[child_fail_root]);
    bool is_cancelled = (cf->primary->len == 9 && memcmp(cf->primary->data, "cancelled", 9) == 0);
    size_t extra_count = is_cancelled ? cf->sup_len : (1 + cf->sup_len);
    if (extra_count == 0) {
        return has_base ? (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[base_root]) : NULL;
    }

    size_t mark = rt->temp_root_count;
    size_t base_sup = has_base ? ((KeelObjFailure *)keel_val_as_obj(rt->temp_roots[base_root]))->sup_len : 0;
    if (has_base && base_sup > SIZE_MAX - extra_count) abort();
    size_t new_sup = has_base ? (base_sup + extra_count) : (extra_count - 1);
    if (new_sup > SIZE_MAX / sizeof(KeelSpan)) abort();

    size_t r_msgs = 0;
    size_t r_spans = 0;
    if (new_sup > 0) {
        KeelObjValArray *msgs = keel_alloc_val_array(rt, new_sup);
        r_msgs = keel_gc_root_push(rt, keel_val_obj(&msgs->hdr));
        KeelObjRawBuf *spans = keel_alloc_raw_buf(rt, new_sup * sizeof(KeelSpan));
        r_spans = keel_gc_root_push(rt, keel_val_obj(&spans->hdr));
    }
    KeelObjFailure *nf = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));

    cf = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[child_fail_root]);
    KeelObjFailure *base = has_base ? (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[base_root]) : NULL;
    KeelObjValArray *msgs = new_sup > 0 ? (KeelObjValArray *)keel_val_as_obj(rt->temp_roots[r_msgs]) : NULL;
    KeelObjRawBuf *spans = new_sup > 0 ? (KeelObjRawBuf *)keel_val_as_obj(rt->temp_roots[r_spans]) : NULL;
    KeelSpan *dst_spans = spans ? (KeelSpan *)(void *)spans->data : NULL;

    size_t pos = 0;
    if (has_base) {
        nf->primary = base->primary;
        nf->at = base->at;
        if (base->sup_len > 0) {
            KeelSpan *bs = (KeelSpan *)(void *)base->sup_spans->data;
            for (size_t i = 0; i < base->sup_len; i++) {
                msgs->items[pos] = base->sup_msgs->items[i];
                keel_gc_write_barrier(rt, &msgs->hdr, msgs->items[pos]);
                dst_spans[pos] = bs[i];
                pos++;
            }
        }
        if (!is_cancelled) {
            msgs->items[pos] = keel_val_obj(&cf->primary->hdr);
            keel_gc_write_barrier_obj(rt, &msgs->hdr, &cf->primary->hdr);
            dst_spans[pos] = cf->at;
            pos++;
        }
        if (cf->sup_len > 0) {
            KeelSpan *cs = (KeelSpan *)(void *)cf->sup_spans->data;
            for (size_t i = 0; i < cf->sup_len; i++) {
                msgs->items[pos] = cf->sup_msgs->items[i];
                keel_gc_write_barrier(rt, &msgs->hdr, msgs->items[pos]);
                dst_spans[pos] = cs[i];
                pos++;
            }
        }
    } else {
        size_t start_sup = 0;
        if (!is_cancelled) {
            nf->primary = cf->primary;
            nf->at = cf->at;
        } else {
            nf->primary = (KeelObjString *)keel_val_as_obj(cf->sup_msgs->items[0]);
            nf->at = ((KeelSpan *)(void *)cf->sup_spans->data)[0];
            start_sup = 1;
        }
        if (cf->sup_len > start_sup) {
            KeelSpan *cs = (KeelSpan *)(void *)cf->sup_spans->data;
            for (size_t i = start_sup; i < cf->sup_len; i++) {
                msgs->items[pos] = cf->sup_msgs->items[i];
                keel_gc_write_barrier(rt, &msgs->hdr, msgs->items[pos]);
                dst_spans[pos] = cs[i];
                pos++;
            }
        }
    }

    nf->sup_len = new_sup;
    nf->sup_msgs = msgs;
    nf->sup_spans = spans;
    if (has_base && base->bt_frames && base->bt_len > 0) {
        nf->bt_frames = base->bt_frames;
        nf->bt_len = base->bt_len;
        nf->bt_omitted = base->bt_omitted;
    } else if (cf->bt_frames && cf->bt_len > 0) {
        nf->bt_frames = cf->bt_frames;
        nf->bt_len = cf->bt_len;
        nf->bt_omitted = cf->bt_omitted;
    } else {
        nf->bt_frames = NULL;
        nf->bt_len = 0;
        nf->bt_omitted = 0;
    }
    keel_gc_write_barrier_obj(rt, &nf->hdr, &nf->primary->hdr);
    if (msgs) keel_gc_write_barrier_obj(rt, &nf->hdr, &msgs->hdr);
    if (spans) keel_gc_write_barrier_obj(rt, &nf->hdr, &spans->hdr);
    if (nf->bt_frames) keel_gc_write_barrier_obj(rt, &nf->hdr, &nf->bt_frames->hdr);
    keel_gc_root_pop(rt, mark);
    return nf;
}

/* ============================================================================
 * List & Hash Table Operations
 * ============================================================================ */

static void keel_list_widen_to_val_rooted(KeelRt *rt, size_t list_root, size_t min_cap) {
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    size_t cur_cap = keel_list_arr_cap(l);
    size_t new_cap = cur_cap > min_cap ? cur_cap : (min_cap > 8 ? min_cap : 8);
    KeelObjValArray *va = keel_alloc_val_array(rt, new_cap);
    l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    if (l->arr && l->len > 0) {
        for (size_t i = 0; i < l->len; i++) {
            KeelVal it = keel_list_get(l, i);
            va->items[i] = it;
            keel_gc_write_barrier(rt, &va->hdr, it);
        }
    }
    l->arr = &va->hdr;
    l->elem_kind = KEEL_LIST_ELEM_VAL;
    keel_gc_write_barrier_obj(rt, &l->hdr, &va->hdr);
}

void keel_list_set_rooted(KeelRt *rt, size_t list_root, size_t idx, size_t val_root) {
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    KeelVal val = rt->temp_roots[val_root];
    if (l->arr->kind == KEEL_OBJ_I64_ARRAY) {
        if (val.tag == KEEL_VAL_INT) {
            ((KeelObjI64Array *)l->arr)->items[idx] = val.payload;
            return;
        }
        keel_list_widen_to_val_rooted(rt, list_root, l->len);
        l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
        val = rt->temp_roots[val_root];
    } else if (l->arr->kind == KEEL_OBJ_F64_ARRAY) {
        if (val.tag == KEEL_VAL_FLOAT) {
            ((KeelObjF64Array *)l->arr)->items[idx] = (uint64_t)val.payload;
            return;
        }
        keel_list_widen_to_val_rooted(rt, list_root, l->len);
        l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
        val = rt->temp_roots[val_root];
    }
    KeelObjValArray *va = (KeelObjValArray *)l->arr;
    va->items[idx] = val;
    keel_gc_write_barrier(rt, &va->hdr, val);
}

void keel_list_push_rooted(KeelRt *rt, size_t list_root, size_t val_root) {
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    KeelVal val = rt->temp_roots[val_root];
    if (l->elem_kind == KEEL_LIST_ELEM_I64) {
        if (val.tag != KEEL_VAL_INT) {
            keel_list_widen_to_val_rooted(rt, list_root, l->len + 1);
            l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
        } else {
            size_t cap = keel_list_arr_cap(l);
            if (l->len == cap) {
                size_t new_cap = cap ? cap * 2 : 8;
                KeelObjI64Array *na = keel_alloc_i64_array(rt, new_cap);
                l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
                if (l->arr && l->len > 0) {
                    memcpy(na->items, ((KeelObjI64Array *)l->arr)->items, l->len * sizeof(int64_t));
                }
                l->arr = &na->hdr;
                keel_gc_write_barrier_obj(rt, &l->hdr, &na->hdr);
            }
            ((KeelObjI64Array *)l->arr)->items[l->len++] = rt->temp_roots[val_root].payload;
            return;
        }
    } else if (l->elem_kind == KEEL_LIST_ELEM_F64) {
        if (val.tag != KEEL_VAL_FLOAT) {
            keel_list_widen_to_val_rooted(rt, list_root, l->len + 1);
            l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
        } else {
            size_t cap = keel_list_arr_cap(l);
            if (l->len == cap) {
                size_t new_cap = cap ? cap * 2 : 8;
                KeelObjF64Array *na = keel_alloc_f64_array(rt, new_cap);
                l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
                if (l->arr && l->len > 0) {
                    memcpy(na->items, ((KeelObjF64Array *)l->arr)->items, l->len * sizeof(uint64_t));
                }
                l->arr = &na->hdr;
                keel_gc_write_barrier_obj(rt, &l->hdr, &na->hdr);
            }
            ((KeelObjF64Array *)l->arr)->items[l->len++] = (uint64_t)rt->temp_roots[val_root].payload;
            return;
        }
    }
    size_t cap = keel_list_arr_cap(l);
    if (l->len == cap) {
        size_t new_cap = cap ? cap * 2 : 8;
        KeelObjValArray *new_arr = keel_alloc_val_array(rt, new_cap);
        l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
        if (l->arr && l->len > 0) {
            KeelObjValArray *old_arr = (KeelObjValArray *)l->arr;
            for (size_t i = 0; i < l->len; i++) {
                new_arr->items[i] = old_arr->items[i];
                keel_gc_write_barrier(rt, &new_arr->hdr, new_arr->items[i]);
            }
        }
        l->arr = &new_arr->hdr;
        keel_gc_write_barrier_obj(rt, &l->hdr, &new_arr->hdr);
    }
    val = rt->temp_roots[val_root];
    KeelObjValArray *va = (KeelObjValArray *)l->arr;
    va->items[l->len++] = val;
    keel_gc_write_barrier(rt, &va->hdr, val);
}

KeelObjTableEntry *keel_table_bucket_head(const KeelObjTable *t, int64_t hash) {
    if (!t || !t->buckets || t->bucket_cap == 0) return NULL;
    size_t idx = (size_t)((uint64_t)hash & (uint64_t)(t->bucket_cap - 1));
    KeelVal slot = t->buckets->items[idx];
    return (KeelObjTableEntry *)keel_val_as_obj(slot);
}

static void table_rehash_rooted(KeelRt *rt, size_t table_root, size_t new_cap) {
    KeelObjValArray *buckets = keel_alloc_val_array(rt, new_cap);
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    t->buckets = buckets;
    t->bucket_cap = new_cap;
    keel_gc_write_barrier_obj(rt, &t->hdr, &buckets->hdr);

    size_t mask = new_cap - 1;
    for (KeelObjTableEntry *e = t->ord_head; e != NULL; e = e->ord_next) {
        size_t idx = (size_t)((uint64_t)e->hash & (uint64_t)mask);
        KeelObjTableEntry *head = (KeelObjTableEntry *)keel_val_as_obj(buckets->items[idx]);
        e->bkt_next = head;
        if (head) keel_gc_write_barrier_obj(rt, &e->hdr, &head->hdr);
        buckets->items[idx] = keel_val_obj(&e->hdr);
        keel_gc_write_barrier_obj(rt, &buckets->hdr, &e->hdr);
    }
}

void keel_table_add_entry_rooted(KeelRt *rt, size_t table_root, int64_t hash, size_t key_root, size_t item_root) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    if (t->bucket_cap == 0) {
        table_rehash_rooted(rt, table_root, 8);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    } else if ((t->len + 1) * 4 >= t->bucket_cap * 3) {
        table_rehash_rooted(rt, table_root, t->bucket_cap * 2);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    }

    KeelObjTableEntry *e = (KeelObjTableEntry *)keel_gc_alloc_young(
        rt, KEEL_OBJ_TABLE_ENTRY, sizeof(KeelObjTableEntry));
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    KeelVal key = rt->temp_roots[key_root];
    KeelVal item = rt->temp_roots[item_root];

    e->hash = hash;
    e->key = key;
    e->item = item;
    e->ord_prev = t->ord_tail;
    e->ord_next = NULL;

    keel_gc_write_barrier(rt, &e->hdr, key);
    keel_gc_write_barrier(rt, &e->hdr, item);
    if (t->ord_tail) {
        keel_gc_wb_obj(rt, &e->hdr, &t->ord_tail->hdr);
        t->ord_tail->ord_next = e;
        keel_gc_wb_obj(rt, &t->ord_tail->hdr, &e->hdr);
    } else {
        t->ord_head = e;
        keel_gc_wb_obj(rt, &t->hdr, &e->hdr);
    }
    t->ord_tail = e;
    keel_gc_wb_obj(rt, &t->hdr, &e->hdr);

    size_t idx = (size_t)((uint64_t)hash & (uint64_t)(t->bucket_cap - 1));
    KeelObjTableEntry *head = (KeelObjTableEntry *)keel_val_as_obj(t->buckets->items[idx]);
    e->bkt_next = head;
    if (head) keel_gc_wb_obj(rt, &e->hdr, &head->hdr);
    t->buckets->items[idx] = keel_val_obj(&e->hdr);
    keel_gc_wb_obj(rt, &t->buckets->hdr, &e->hdr);

    t->len++;
}

static void table_share(KeelRt *rt, KeelObjTable *dst, KeelObjTable *src) {
    dst->len = src->len;
    dst->bucket_cap = src->bucket_cap;
    dst->ord_head = src->ord_head;
    dst->ord_tail = src->ord_tail;
    dst->buckets = src->buckets;
    if (src->ord_head) keel_gc_write_barrier_obj(rt, &dst->hdr, &src->ord_head->hdr);
    if (src->ord_tail) keel_gc_write_barrier_obj(rt, &dst->hdr, &src->ord_tail->hdr);
    if (src->buckets) keel_gc_write_barrier_obj(rt, &dst->hdr, &src->buckets->hdr);
}

/* Buckets and order links both point into the entries. Rebuild both, using
 * stored hashes so a write never invokes user Hash/Eq a second time. */
KeelObjTable *keel_ops_table_detach(KeelRt *rt, KeelObjTable *t, KeelObjTableEntry **found) {
    size_t mark = rt->temp_root_count;
    size_t r_table = keel_gc_root_push(rt, keel_val_obj(&t->hdr));
    size_t r_found = keel_gc_root_push(rt, *found ? keel_val_obj(&(*found)->hdr) : keel_val_unit());
    size_t r_cur = keel_gc_root_push(rt, keel_val_obj(&t->ord_head->hdr));
    size_t cap = 16;
    while (t->len >= cap - cap / 4) cap *= 2;
    KeelObjTable *copy = keel_alloc_table(rt, t->is_map != 0);
    size_t r_copy = keel_gc_root_push(rt, keel_val_obj(&copy->hdr));
    table_rehash_rooted(rt, r_copy, cap);
    size_t r_key = keel_gc_root_push(rt, keel_val_unit());
    size_t r_item = keel_gc_root_push(rt, keel_val_unit());
    while (keel_val_as_obj(rt->temp_roots[r_cur])) {
        KeelObjTableEntry *e = (KeelObjTableEntry *)keel_val_as_obj(rt->temp_roots[r_cur]);
        bool matched = &e->hdr == keel_val_as_obj(rt->temp_roots[r_found]);
        rt->temp_roots[r_key] = e->key;
        rt->temp_roots[r_item] = e->item;
        rt->temp_roots[r_cur] = e->ord_next ? keel_val_obj(&e->ord_next->hdr) : keel_val_unit();
        keel_table_add_entry_rooted(rt, r_copy, e->hash, r_key, r_item);
        if (matched) {
            copy = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_copy]);
            rt->temp_roots[r_found] = keel_val_obj(&copy->ord_tail->hdr);
        }
    }
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_table]);
    copy = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_copy]);
    table_share(rt, t, copy);
    t->shared = 0;
    *found = (KeelObjTableEntry *)keel_val_as_obj(rt->temp_roots[r_found]);
    keel_gc_root_pop(rt, mark);
    return t;
}

void keel_table_remove_entry(KeelRt *rt, KeelObjTable *t, KeelObjTableEntry *e) {
    /* Unlink from insertion-order doubly-linked list */
    if (e->ord_prev) {
        e->ord_prev->ord_next = e->ord_next;
        if (e->ord_next) keel_gc_write_barrier_obj(rt, &e->ord_prev->hdr, &e->ord_next->hdr);
    } else {
        t->ord_head = e->ord_next;
        if (e->ord_next) keel_gc_write_barrier_obj(rt, &t->hdr, &e->ord_next->hdr);
    }
    if (e->ord_next) {
        e->ord_next->ord_prev = e->ord_prev;
        if (e->ord_prev) keel_gc_write_barrier_obj(rt, &e->ord_next->hdr, &e->ord_prev->hdr);
    } else {
        t->ord_tail = e->ord_prev;
        if (e->ord_prev) keel_gc_write_barrier_obj(rt, &t->hdr, &e->ord_prev->hdr);
    }

    /* Unlink from hash bucket chain */
    size_t idx = (size_t)((uint64_t)e->hash & (uint64_t)(t->bucket_cap - 1));
    KeelObjTableEntry *cur = (KeelObjTableEntry *)keel_val_as_obj(t->buckets->items[idx]);
    KeelObjTableEntry *prev = NULL;
    while (cur) {
        if (cur == e) {
            if (prev) {
                prev->bkt_next = cur->bkt_next;
                if (cur->bkt_next) keel_gc_write_barrier_obj(rt, &prev->hdr, &cur->bkt_next->hdr);
            } else {
                t->buckets->items[idx] = cur->bkt_next ? keel_val_obj(&cur->bkt_next->hdr) : keel_val_unit();
                if (cur->bkt_next) keel_gc_write_barrier_obj(rt, &t->buckets->hdr, &cur->bkt_next->hdr);
            }
            break;
        }
        prev = cur;
        cur = cur->bkt_next;
    }
    e->ord_prev = NULL;
    e->ord_next = NULL;
    e->bkt_next = NULL;
    t->len--;
}

/* ============================================================================
 * Portable FNV-1a 64-bit Hashing & Structural/Key Equality (Sync Fast Paths)
 * ============================================================================ */

int64_t keel_fnv_byte(int64_t h, uint8_t b) {
    uint64_t uh = (uint64_t)h;
    uh = (uh ^ (uint64_t)b) * (uint64_t)KEEL_FNV_PRIME;
    return (int64_t)uh;
}

int64_t keel_fnv_word(int64_t h, int64_t n) {
    uint64_t u = (uint64_t)n;
    for (int i = 0; i < 8; i++) {
        h = keel_fnv_byte(h, (uint8_t)((u >> (unsigned)(8 * i)) & 0xffu));
    }
    return h;
}

int64_t keel_fnv_write_int(int64_t h, int64_t n) {
    return keel_fnv_word(keel_fnv_byte(h, 3), n);
}

int64_t keel_fnv_write_bytes(int64_t h, uint8_t tag, const uint8_t *data, size_t len) {
    h = keel_fnv_word(keel_fnv_byte(h, tag), (int64_t)len);
    for (size_t i = 0; i < len; i++) {
        h = keel_fnv_byte(h, data[i]);
    }
    return h;
}

bool keel_try_hash_sync(int64_t h, KeelVal v, int64_t *out_h, int depth) {
    if (depth > 16) return false;
    switch ((KeelValTag)v.tag) {
    case KEEL_VAL_UNIT:
        *out_h = keel_fnv_byte(h, 1);
        return true;
    case KEEL_VAL_BOOL:
        *out_h = keel_fnv_byte(keel_fnv_byte(h, 2), v.payload ? 1 : 0);
        return true;
    case KEEL_VAL_INT:
        *out_h = keel_fnv_write_int(h, v.payload);
        return true;
    case KEEL_VAL_RUNE:
        *out_h = keel_fnv_word(keel_fnv_byte(h, 5), v.payload);
        return true;
    case KEEL_VAL_FLOAT:
        return false;
    case KEEL_VAL_OBJ: {
        KeelObjHdr *o = keel_val_as_obj(v);
        if (!o) return false;
        switch ((KeelObjKind)o->kind) {
        case KEEL_OBJ_STRING: {
            KeelObjString *s = (KeelObjString *)o;
            *out_h = keel_fnv_write_bytes(h, 0x53, (const uint8_t *)s->data, s->len);
            return true;
        }
        case KEEL_OBJ_BYTES: {
            KeelObjBytes *b = (KeelObjBytes *)o;
            const uint8_t *ptr = (b->buf && b->len > 0) ? (b->buf->data + b->start) : NULL;
            *out_h = keel_fnv_write_bytes(h, 0x42, ptr, b->len);
            return true;
        }
        case KEEL_OBJ_TUPLE: {
            KeelObjTuple *t = (KeelObjTuple *)o;
            int64_t acc = keel_fnv_word(keel_fnv_byte(h, 0x18), (int64_t)t->len);
            for (size_t i = 0; i < t->len; i++) {
                if (!keel_try_hash_sync(acc, t->items[i], &acc, depth + 1)) return false;
            }
            *out_h = acc;
            return true;
        }
        case KEEL_OBJ_LIST: {
            KeelObjList *l = (KeelObjList *)o;
            int64_t acc = keel_fnv_word(keel_fnv_byte(h, 0x14), (int64_t)l->len);
            for (size_t i = 0; i < l->len; i++) {
                if (!keel_try_hash_sync(acc, keel_list_get(l, i), &acc, depth + 1)) return false;
            }
            *out_h = acc;
            return true;
        }
        case KEEL_OBJ_VARIANT: {
            KeelObjVariant *va = (KeelObjVariant *)o;
            if (strcmp(va->owner, "Option") == 0) {
                if (strcmp(va->tag, "None") == 0) {
                    *out_h = keel_fnv_byte(h, 0x10);
                    return true;
                }
                return keel_try_hash_sync(keel_fnv_byte(h, 0x11), va->items[0], out_h, depth + 1);
            }
            if (strcmp(va->owner, "Result") == 0) {
                uint8_t tag_b = strcmp(va->tag, "Ok") == 0 ? 0x12 : 0x13;
                return keel_try_hash_sync(keel_fnv_byte(h, tag_b), va->items[0], out_h, depth + 1);
            }
            return false; /* Nominal enum requires .hash call */
        }
        case KEEL_OBJ_TABLE: {
            KeelObjTable *t = (KeelObjTable *)o;
            uint64_t sum = 0;
            for (KeelObjTableEntry *e = t->ord_head; e != NULL; e = e->ord_next) {
                if (!t->is_map) {
                    sum += (uint64_t)e->hash;
                } else {
                    int64_t eh = 0;
                    if (!keel_try_hash_sync(keel_fnv_word(KEEL_FNV_OFFSET, e->hash), e->item, &eh, depth + 1)) {
                        return false;
                    }
                    sum += (uint64_t)eh;
                }
            }
            int64_t acc = keel_fnv_word(keel_fnv_byte(h, t->is_map ? 0x16 : 0x15), (int64_t)t->len);
            *out_h = keel_fnv_word(acc, (int64_t)sum);
            return true;
        }
        case KEEL_OBJ_SIMD: {
            KeelObjSimd *s = (KeelObjSimd *)o;
            if (s->simd_kind == KEEL_SIMD_F64X2) return false;
            int64_t acc = keel_fnv_word(keel_fnv_byte(h, (uint8_t)(0x30U + s->simd_kind)), (int64_t)s->lo);
            *out_h = keel_fnv_word(acc, (int64_t)s->hi);
            return true;
        }
        default:
            return false;
        }
    }
    }
    return false;
}

int keel_try_equal_sync(const KeelRt *rt, bool key_mode, KeelVal a, KeelVal b, int depth) {
    if (depth > 16) return -1;
    if (a.tag != b.tag) return 0;
    switch ((KeelValTag)a.tag) {
    case KEEL_VAL_UNIT:
        return 1;
    case KEEL_VAL_BOOL:
    case KEEL_VAL_INT:
    case KEEL_VAL_RUNE:
        return a.payload == b.payload ? 1 : 0;
    case KEEL_VAL_FLOAT: {
        double fa = keel_val_as_float(a);
        double fb = keel_val_as_float(b);
        return (fa == fb) ? 1 : 0;
    }
    case KEEL_VAL_OBJ: {
        KeelObjHdr *oa = keel_val_as_obj(a);
        KeelObjHdr *ob = keel_val_as_obj(b);
        if (!oa || !ob) return oa == ob ? 1 : 0;
        if (oa->kind != ob->kind) return 0;
        switch ((KeelObjKind)oa->kind) {
        case KEEL_OBJ_STRING: {
            KeelObjString *sa = (KeelObjString *)oa;
            KeelObjString *sb = (KeelObjString *)ob;
            if (sa->len != sb->len) return 0;
            return (sa->len == 0 || memcmp(sa->data, sb->data, sa->len) == 0) ? 1 : 0;
        }
        case KEEL_OBJ_BYTES: {
            KeelObjBytes *ba = (KeelObjBytes *)oa;
            KeelObjBytes *bb = (KeelObjBytes *)ob;
            if (ba->len != bb->len) return 0;
            if (ba->len == 0) return 1;
            return memcmp(ba->buf->data + ba->start, bb->buf->data + bb->start, ba->len) == 0 ? 1 : 0;
        }
        case KEEL_OBJ_RANGE: {
            KeelObjRange *ra = (KeelObjRange *)oa;
            KeelObjRange *rb = (KeelObjRange *)ob;
            return (ra->start == rb->start && ra->stop == rb->stop && ra->inclusive == rb->inclusive) ? 1 : 0;
        }
        case KEEL_OBJ_SIMD: {
            KeelObjSimd *sa = (KeelObjSimd *)oa;
            KeelObjSimd *sb = (KeelObjSimd *)ob;
            if (sa->simd_kind != sb->simd_kind) return 0;
            if (sa->simd_kind == KEEL_SIMD_F64X2) {
                double a0 = 0.0, a1 = 0.0, b0 = 0.0, b1 = 0.0;
                memcpy(&a0, &sa->lo, sizeof(double));
                memcpy(&a1, &sa->hi, sizeof(double));
                memcpy(&b0, &sb->lo, sizeof(double));
                memcpy(&b1, &sb->hi, sizeof(double));
                return (a0 == b0 && a1 == b1) ? 1 : 0;
            }
            return (sa->lo == sb->lo && sa->hi == sb->hi) ? 1 : 0;
        }
        case KEEL_OBJ_FAILURE: {
            KeelObjFailure *fa = (KeelObjFailure *)oa;
            KeelObjFailure *fb = (KeelObjFailure *)ob;
            if (fa->primary->len != fb->primary->len ||
                (fa->primary->len > 0 && memcmp(fa->primary->data, fb->primary->data, fa->primary->len) != 0)) {
                return 0;
            }
            if (fa->sup_len != fb->sup_len) return 0;
            for (size_t i = 0; i < fa->sup_len; i++) {
                KeelObjString *ma = (KeelObjString *)keel_val_as_obj(fa->sup_msgs->items[i]);
                KeelObjString *mb = (KeelObjString *)keel_val_as_obj(fb->sup_msgs->items[i]);
                if (ma->len != mb->len || (ma->len > 0 && memcmp(ma->data, mb->data, ma->len) != 0)) {
                    return 0;
                }
            }
            return 1;
        }
        case KEEL_OBJ_TUPLE: {
            KeelObjTuple *ta = (KeelObjTuple *)oa;
            KeelObjTuple *tb = (KeelObjTuple *)ob;
            if (ta->len != tb->len) return 0;
            for (size_t i = 0; i < ta->len; i++) {
                int r = keel_try_equal_sync(rt, key_mode, ta->items[i], tb->items[i], depth + 1);
                if (r <= 0) return r;
            }
            return 1;
        }
        case KEEL_OBJ_LIST: {
            KeelObjList *la = (KeelObjList *)oa;
            KeelObjList *lb = (KeelObjList *)ob;
            if (la->len != lb->len) return 0;
            if (la->len == 0) return 1;
            if (la->arr->kind == KEEL_OBJ_I64_ARRAY && lb->arr->kind == KEEL_OBJ_I64_ARRAY) {
                return memcmp(((KeelObjI64Array *)la->arr)->items,
                              ((KeelObjI64Array *)lb->arr)->items,
                              la->len * sizeof(int64_t)) == 0 ? 1 : 0;
            }
            for (size_t i = 0; i < la->len; i++) {
                int r = keel_try_equal_sync(rt, key_mode, keel_list_get(la, i), keel_list_get(lb, i), depth + 1);
                if (r <= 0) return r;
            }
            return 1;
        }
        case KEEL_OBJ_VARIANT: {
            KeelObjVariant *va = (KeelObjVariant *)oa;
            KeelObjVariant *vb = (KeelObjVariant *)ob;
            if (strcmp(va->owner, vb->owner) != 0) return 0;
            if (key_mode && strcmp(va->owner, "Option") != 0 && strcmp(va->owner, "Result") != 0) {
                return -1; /* Nominal Eq method call required */
            }
            if (strcmp(va->tag, vb->tag) != 0) return 0;
            if (va->len != vb->len) return 0;
            for (size_t i = 0; i < va->len; i++) {
                int r = keel_try_equal_sync(rt, key_mode, va->items[i], vb->items[i], depth + 1);
                if (r <= 0) return r;
            }
            return 1;
        }
        case KEEL_OBJ_RECORD: {
            KeelObjRecord *ra = (KeelObjRecord *)oa;
            KeelObjRecord *rb = (KeelObjRecord *)ob;
            const char *na = rt->mod->schemas[ra->schema_id].name;
            const char *nb = rt->mod->schemas[rb->schema_id].name;
            if (strcmp(na, nb) != 0) return 0;
            if (key_mode && strcmp(na, "Option") != 0 && strcmp(na, "Result") != 0) {
                return -1; /* Nominal Eq method call required */
            }
            if (ra->len != rb->len) return 0;
            for (size_t i = 0; i < ra->len; i++) {
                int r = keel_try_equal_sync(rt, key_mode, ra->fields[i], rb->fields[i], depth + 1);
                if (r <= 0) return r;
            }
            return 1;
        }
        case KEEL_OBJ_TABLE: {
            KeelObjTable *ta = (KeelObjTable *)oa;
            KeelObjTable *tb = (KeelObjTable *)ob;
            if (ta->is_map != tb->is_map || ta->len != tb->len) return 0;
            if (ta->len == 0) return 1;
            /* Try fast sync lookup across buckets; bail out to CONT_EQUAL if nominal Eq needed */
            for (KeelObjTableEntry *ea = ta->ord_head; ea != NULL; ea = ea->ord_next) {
                KeelObjTableEntry *be = keel_table_bucket_head(tb, ea->hash);
                KeelObjTableEntry *found = NULL;
                while (be) {
                    if (be->hash == ea->hash) {
                        int kr = keel_try_equal_sync(rt, true, be->key, ea->key, depth + 1);
                        if (kr < 0) return -1;
                        if (kr > 0) {
                            found = be;
                            break;
                        }
                    }
                    be = be->bkt_next;
                }
                if (!found) return 0;
                if (ta->is_map) {
                    int vr = keel_try_equal_sync(rt, key_mode, ea->item, found->item, depth + 1);
                    if (vr <= 0) return vr;
                }
            }
            return 1;
        }
        default:
            return 0;
        }
    }
    }
    return 0;
}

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
    while (i + 8 <= len) {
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

static size_t utf8_decode_one(const uint8_t *data, size_t len, size_t off, int64_t *out_cp) {
    uint8_t b0 = data[off];
    if (b0 < 0x80u) {
        *out_cp = (int64_t)b0;
        return 1;
    } else if ((b0 & 0xE0u) == 0xC0u && off + 1 < len) {
        *out_cp = (int64_t)(((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(data[off + 1] & 0x3Fu));
        return 2;
    } else if ((b0 & 0xF0u) == 0xE0u && off + 2 < len) {
        *out_cp = (int64_t)(((uint32_t)(b0 & 0x0Fu) << 12) |
                            ((uint32_t)(data[off + 1] & 0x3Fu) << 6) |
                            (uint32_t)(data[off + 2] & 0x3Fu));
        return 3;
    } else if ((b0 & 0xF8u) == 0xF0u && off + 3 < len) {
        *out_cp = (int64_t)(((uint32_t)(b0 & 0x07u) << 18) |
                            ((uint32_t)(data[off + 1] & 0x3Fu) << 12) |
                            ((uint32_t)(data[off + 2] & 0x3Fu) << 6) |
                            (uint32_t)(data[off + 3] & 0x3Fu));
        return 4;
    }
    *out_cp = 0xFFFD;
    return 1;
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
    size_t need = sb->len + extra + 1;
    if (need <= sb->cap) return;
    size_t new_cap = sb->cap ? sb->cap * 2 : 64;
    while (new_cap < need) new_cap *= 2;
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
            bool first = true;
            for (KeelObjTableEntry *e = t->ord_head; e != NULL; e = e->ord_next) {
                if (!first) keel_sb_append_str(sb, ", ");
                first = false;
                if (t->is_map) {
                    keel_sb_append_char(sb, '(');
                    keel_sb_show_value(rt, sb, e->key);
                    keel_sb_append_str(sb, ", ");
                    keel_sb_show_value(rt, sb, e->item);
                    keel_sb_append_char(sb, ')');
                } else {
                    keel_sb_show_value(rt, sb, e->key);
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

static bool get_byte_view(KeelVal raw, KeelObjByteBuf **out_buf, size_t *out_start, size_t *out_len) {
    return keel_get_byte_view(raw, out_buf, out_start, out_len);
}

static bool get_obj_length(KeelVal unwrapped, size_t *out_len) {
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

static bool check_bounds(size_t length, int64_t first, int64_t last, bool inclusive,
                         size_t *out_start, size_t *out_len) {
    int64_t limit = (int64_t)length;
    if (first < 0 || first > last || last > limit || (inclusive && last == limit)) {
        return false;
    }
    *out_start = (size_t)first;
    *out_len = (size_t)(last - first) + (inclusive ? 1u : 0u);
    return true;
}

static void byte_builder_reserve_rooted(KeelRt *rt, size_t bb_root, size_t count, size_t *out_off) {
    KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[bb_root]);
    size_t total = bb->used + count;
    size_t cap = bb->buf ? bb->buf->cap : 0;
    if (total > cap) {
        size_t new_cap = cap * 2;
        if (new_cap < 64) new_cap = 64;
        if (new_cap < total) new_cap = total;
        KeelObjByteBuf *nb = keel_alloc_byte_buf(rt, new_cap);
        bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[bb_root]);
        if (bb->buf && bb->used > 0) {
            memcpy(nb->data, bb->buf->data, bb->used);
        }
        bb->buf = nb;
        keel_gc_write_barrier_obj(rt, &bb->hdr, &nb->hdr);
    }
    *out_off = bb->used;
    bb->used = total;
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

int32_t keel_rt_str_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                       const int32_t *args, int32_t argc, int32_t span_id) {
    /* Hot-path fast dispatch for tight byte/string loops */
    if (op[0] == 'b' && argc == 2 && strcmp(op, "byte_at") == 0) {
        KeelObjByteBuf *buf = NULL;
        size_t start = 0, len = 0;
        KeelVal idx_v = frame->hdr.slots[args[1]];
        if (!get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len) || idx_v.tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: byte_at", span_id);
        }
        if (idx_v.payload < 0 || (uint64_t)idx_v.payload >= (uint64_t)len) {
            return keel_raise_panic(rt, frame, "index out of bounds", span_id);
        }
        uint8_t byte_val = buf->data[start + (size_t)idx_v.payload];
        frame->hdr.slots[dst] = keel_val_int((int64_t)byte_val);
        return KEEL_OK;
    }
    if (op[0] == 'l' && argc == 1 && strcmp(op, "len") == 0) {
        bool frozen = false;
        KeelVal u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
        size_t len = 0;
        if (frozen || !get_obj_length(u, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: len", span_id);
        }
        frame->hdr.slots[dst] = keel_val_int((int64_t)len);
        return KEEL_OK;
    }
    if (op[0] == 'e' && argc == 0 && strcmp(op, "empty") == 0) {
        KeelObjBytes *b = keel_alloc_bytes_copy(rt, NULL, 0);
        frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
        return KEEL_OK;
    }
    if (op[0] == 's' && argc == 1 && strcmp(op, "show") == 0) {
        bool ok = false;
        KeelVal s = keel_scalar_string_val(rt, frame->hdr.slots[args[0]], &ok);
        if (!ok) return keel_raise_fatal_span_id(rt, "invalid verified IR: Show", span_id);
        frame->hdr.slots[dst] = s;
        return KEEL_OK;
    }
    if (argc == 1 && ((op[0] == 'b' && strcmp(op, "bytes") == 0) || (op[0] == 'f' && strcmp(op, "from_string") == 0))) {
        KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!s || s->hdr.kind != KEEL_OBJ_STRING) return keel_raise_fatal_span_id(rt, "invalid verified IR: bytes", span_id);
        size_t len = s->len;
        size_t mark = rt->temp_root_count;
        KeelObjByteBuf *buf = NULL;
        size_t r_buf = 0;
        if (len > 0) {
            buf = keel_alloc_byte_buf(rt, len);
            s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
            memcpy(buf->data, s->data, len);
            r_buf = keel_gc_root_push(rt, keel_val_obj(&buf->hdr));
        }
        KeelObjBytes *b = (KeelObjBytes *)keel_gc_alloc_young(rt, KEEL_OBJ_BYTES, sizeof(KeelObjBytes));
        if (len > 0) {
            buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
            b->buf = buf;
            keel_gc_write_barrier_obj(rt, &b->hdr, &buf->hdr);
        }
        b->start = 0;
        b->len = len;
        keel_gc_root_pop(rt, mark);
        frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
        return KEEL_OK;
    }
    if (op[0] == 'b' && argc == 1 && strcmp(op, "byte_len") == 0) {
        KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!s || s->hdr.kind != KEEL_OBJ_STRING) return keel_raise_fatal_span_id(rt, "invalid verified IR: byte_len", span_id);
        frame->hdr.slots[dst] = keel_val_int((int64_t)s->len);
        return KEEL_OK;
    }
    if (op[0] == 'c' && argc == 2 && strcmp(op, "concat") == 0) {
        KeelObjString *s1 = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelObjString *s2 = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (!s1 || s1->hdr.kind != KEEL_OBJ_STRING || !s2 || s2->hdr.kind != KEEL_OBJ_STRING) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: concat", span_id);
        }
        if (s1->len > SIZE_MAX - s2->len) abort();
        size_t total = s1->len + s2->len;
        KeelObjString *out = keel_alloc_string(rt, NULL, total);
        s1 = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        s2 = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (s1->len > 0) memcpy(out->data, s1->data, s1->len);
        if (s2->len > 0) memcpy(out->data + s1->len, s2->data, s2->len);
        out->data[total] = '\0';
        frame->hdr.slots[dst] = keel_val_obj(&out->hdr);
        return KEEL_OK;
    }
    if (op[0] == 'r' && argc == 1 && strcmp(op, "rune_len") == 0) {
        KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!s || s->hdr.kind != KEEL_OBJ_STRING) return keel_raise_fatal_span_id(rt, "invalid verified IR: rune_len", span_id);
        frame->hdr.slots[dst] = keel_val_int((int64_t)keel_utf8_rune_count((const uint8_t *)s->data, s->len));
        return KEEL_OK;
    }
    if (op[0] == 'r' && argc == 1 && (strcmp(op, "runes") == 0 || strcmp(op, "rune_spans") == 0)) {
        bool with_spans = (op[4] == '_');
        KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!s || s->hdr.kind != KEEL_OBJ_STRING) return keel_raise_fatal_span_id(rt, "invalid verified IR: runes", span_id);
        size_t slen = s->len;
        if (!with_spans) {
            const uint8_t *raw = (const uint8_t *)s->data;
            size_t ascii = keel_ascii_prefix_len(raw, slen);
            size_t rune_count = ascii;
            if (ascii < slen) {
                size_t off = ascii;
                while (off < slen) {
                    int64_t dummy = 0;
                    off += utf8_decode_one(raw, slen, off, &dummy);
                    rune_count++;
                }
            }
            KeelObjList *list = keel_alloc_list(rt, rune_count);
            if (rune_count > 0) {
                s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
                raw = (const uint8_t *)s->data;
                KeelObjValArray *va = (KeelObjValArray *)list->arr;
                if (ascii == slen) {
                    for (size_t i = 0; i < slen; i++) {
                        va->items[i] = keel_val_rune((int64_t)raw[i]);
                    }
                } else {
                    size_t off = 0;
                    for (size_t i = 0; i < rune_count; i++) {
                        int64_t cp = 0;
                        off += utf8_decode_one(raw, slen, off, &cp);
                        va->items[i] = keel_val_rune(cp);
                    }
                }
                list->len = rune_count;
            }
            frame->hdr.slots[dst] = keel_val_obj(&list->hdr);
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        KeelObjList *list = keel_alloc_list(rt, slen > 0 ? (slen < 16 ? slen : 16) : 0);
        size_t r_list = keel_gc_root_push(rt, keel_val_obj(&list->hdr));
        size_t off = 0;
        while (off < slen) {
            s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[0]]);
            int64_t cp = 0;
            size_t step = utf8_decode_one((const uint8_t *)s->data, slen, off, &cp);
            size_t stop = off + step;
            size_t item_mark = rt->temp_root_count;
            size_t tsz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                              3, sizeof(KeelVal), 0);
            KeelObjTuple *tup = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, tsz);
            tup->len = 3;
            tup->items[0] = keel_val_rune(cp);
            tup->items[1] = keel_val_int((int64_t)off);
            tup->items[2] = keel_val_int((int64_t)stop);
            KeelVal item = keel_val_obj(&tup->hdr);
            size_t r_item = keel_gc_root_push(rt, item);
            keel_list_push_rooted(rt, r_list, r_item);
            keel_gc_root_pop(rt, item_mark);
            off = stop;
        }
        frame->hdr.slots[dst] = rt->temp_roots[r_list];
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }
    if (op[0] == 't' && argc == 1 && strcmp(op, "to_string") == 0) {
        KeelObjByteBuf *buf = NULL;
        size_t start = 0, len = 0;
        if (!get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: to_string", span_id);
        }
        const uint8_t *ptr = (buf && len > 0) ? (buf->data + start) : (const uint8_t *)"";
        if (utf8_is_valid(ptr, len)) {
            const size_t rsz = (sizeof(KeelObjVariant) + sizeof(KeelVal) + 7u) & ~(size_t)7u;
            if (len <= (SIZE_MAX - sizeof(KeelObjString) - 8u - rsz)) {
                size_t ssz = (sizeof(KeelObjString) + len + 1u + 7u) & ~(size_t)7u;
                uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
                uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
                if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= ssz + rsz) {
                    uint8_t *cur = rt->hdr.nursery_cur;
                    rt->hdr.nursery_cur = cur + ssz + rsz;
                    KeelObjString *str = (KeelObjString *)cur;
                    str->hdr.kind = KEEL_OBJ_STRING;
                    str->hdr.flags = 0;
                    str->hdr.reserved = 0;
                    str->hdr.reserved2 = 0;
                    str->hdr.obj_size = ssz;
                    str->hdr.gc_next = NULL;
                    str->len = len;
                    if (len > 0) memcpy(str->data, ptr, len);
                    str->data[len] = '\0';
                    KeelObjVariant *res = (KeelObjVariant *)(cur + ssz);
                    res->hdr.kind = KEEL_OBJ_VARIANT;
                    res->hdr.flags = 0;
                    res->hdr.reserved = 0;
                    res->hdr.reserved2 = 0;
                    res->hdr.obj_size = rsz;
                    res->hdr.gc_next = NULL;
                    res->owner = "Result";
                    res->tag = "Ok";
                    res->len = 1;
                    res->items[0] = keel_val_obj(&str->hdr);
                    frame->hdr.slots[dst] = keel_val_obj(&res->hdr);
                    return KEEL_OK;
                }
            }
            KeelObjString *str = keel_alloc_string(rt, NULL, len);
            if (len > 0) {
                get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len);
                memcpy(str->data, buf->data + start, len);
            }
            /* Never steal a slice's backing store. keel_alloc_string owns
             * the trailing NUL and the ABI exposes the complete Result. */
            KeelVal *out = &frame->hdr.slots[dst];
            *out = box_slot(rt, out, "Result", "Ok", keel_val_obj(&str->hdr));
        } else {
            KeelObjString *err_msg = keel_alloc_string(rt, "invalid UTF-8", 13);
            KeelVal *out = &frame->hdr.slots[dst];
            *out = box_slot(rt, out, "Result", "Err", keel_val_obj(&err_msg->hdr));
        }
        return KEEL_OK;
    }
    if (strcmp(op, "push_byte") == 0 && argc == 2) {
        bool frozen = false;
        KeelVal u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
        KeelObjHdr *o = keel_val_as_obj(u);
        KeelVal nv = frame->hdr.slots[args[1]];
        if (frozen || !o || o->kind != KEEL_OBJ_BYTE_BUILDER || nv.tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: push_byte", span_id);
        }
        if (nv.payload < 0 || nv.payload > 255) {
            return keel_raise_panic(rt, frame, "byte out of range", span_id);
        }
        size_t mark = rt->temp_root_count;
        size_t r_bb = keel_gc_root_push(rt, u);
        size_t off = 0;
        byte_builder_reserve_rooted(rt, r_bb, 1, &off);
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
        bb->buf->data[off] = (uint8_t)nv.payload;
        keel_gc_root_pop(rt, mark);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "set_byte") == 0 && argc == 3) {
        bool frozen = false;
        KeelVal u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
        KeelObjHdr *o = keel_val_as_obj(u);
        KeelVal iv = frame->hdr.slots[args[1]];
        KeelVal nv = frame->hdr.slots[args[2]];
        if (frozen || !o || o->kind != KEEL_OBJ_BYTE_BUILDER || iv.tag != KEEL_VAL_INT || nv.tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: set_byte", span_id);
        }
        if (nv.payload < 0 || nv.payload > 255) {
            return keel_raise_panic(rt, frame, "byte out of range", span_id);
        }
        KeelObjByteBuilder *bb = (KeelObjByteBuilder *)o;
        if (iv.payload < 0 || (uint64_t)iv.payload >= (uint64_t)bb->used) {
            return keel_raise_panic(rt, frame, "index out of bounds", span_id);
        }
        bb->buf->data[(size_t)iv.payload] = (uint8_t)nv.payload;
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "push_string") == 0 && argc == 2) {
        bool frozen = false;
        KeelVal u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
        KeelObjHdr *o = keel_val_as_obj(u);
        KeelObjString *s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (frozen || !o || o->kind != KEEL_OBJ_BYTE_BUILDER || !s || s->hdr.kind != KEEL_OBJ_STRING) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: push_string", span_id);
        }
        size_t slen = s->len;
        if (slen > 0) {
            size_t mark = rt->temp_root_count;
            size_t r_bb = keel_gc_root_push(rt, u);
            size_t off = 0;
            byte_builder_reserve_rooted(rt, r_bb, slen, &off);
            KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
            s = (KeelObjString *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            memcpy(bb->buf->data + off, s->data, slen);
            keel_gc_root_pop(rt, mark);
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "push_slice") == 0 && argc == 2) {
        bool frozen = false;
        KeelVal u = keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen);
        KeelObjHdr *o = keel_val_as_obj(u);
        KeelObjByteBuf *sbuf = NULL;
        size_t sstart = 0, slen = 0;
        if (frozen || !o || o->kind != KEEL_OBJ_BYTE_BUILDER ||
            !get_byte_view(frame->hdr.slots[args[1]], &sbuf, &sstart, &slen)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: push_slice", span_id);
        }
        if (slen > 0) {
            size_t mark = rt->temp_root_count;
            size_t r_bb = keel_gc_root_push(rt, u);
            size_t off = 0;
            byte_builder_reserve_rooted(rt, r_bb, slen, &off);
            KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
            get_byte_view(frame->hdr.slots[args[1]], &sbuf, &sstart, &slen);
            memcpy(bb->buf->data + off, sbuf->data + sstart, slen);
            keel_gc_root_pop(rt, mark);
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: str_op", span_id);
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
        if (get_obj_length(u, &len)) {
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
            if (!check_bounds(l->len, rg->start, rg->stop, rg->inclusive != 0, &start, &len)) {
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
    if (get_byte_view(frame->hdr.slots[recv_slot], &buf, &vstart, &vlen)) {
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
            if (!check_bounds(vlen, rg->start, rg->stop, rg->inclusive != 0, &start, &len)) {
                return keel_raise_panic(rt, frame, "slice range out of bounds", span_id);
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
        if (!get_obj_length(u, &len)) return keel_raise_fatal_span_id(rt, "invalid verified IR: len", span_id);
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
                        byte_builder_reserve_rooted(rt, r_bb, slen, &off);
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
                    byte_builder_reserve_rooted(rt, r_bb, slen, &off);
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
                    byte_builder_reserve_rooted(rt, r_bb, 1, &off);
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
                table_share(rt, copy, t);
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
                            *out = box_slot(rt, out, "Option", "Some", found->item);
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
                                *out = box_slot(rt, out, "Option", "Some", old);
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
                            *out = box_slot(rt, out, "Option", "Some", old_item);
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
        bb->buf = NULL;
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

int32_t keel_rt_slice_borrow(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot,
                             int32_t range_slot, int32_t span_id) {
    KeelObjByteBuf *buf = NULL;
    size_t vstart = 0, vlen = 0;
    KeelObjRange *rg = (KeelObjRange *)keel_val_as_obj(frame->hdr.slots[range_slot]);
    if (!get_byte_view(frame->hdr.slots[recv_slot], &buf, &vstart, &vlen) ||
        !rg || rg->hdr.kind != KEEL_OBJ_RANGE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Slice_borrow", span_id);
    }
    size_t start = 0, len = 0;
    if (!check_bounds(vlen, rg->start, rg->stop, rg->inclusive != 0, &start, &len)) {
        return keel_raise_panic(rt, frame, "slice range out of bounds", span_id);
    }
    size_t mark = rt->temp_root_count;
    size_t r_buf = keel_gc_root_push(rt, buf ? keel_val_obj(&buf->hdr) : keel_val_unit());
    /* `with_slice` hands this view only to its scoped callback (Law 1), so it lives
     * in the stack arena until the enclosing frame or task run ends (INV-062). */
    KeelObjSlice *sl = (KeelObjSlice *)keel_gc_alloc_scoped(rt, KEEL_OBJ_SLICE, sizeof(KeelObjSlice));
    buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
    sl->buf = buf;
    sl->start = vstart + start;
    sl->len = len;
    if (buf) keel_gc_write_barrier_obj(rt, &sl->hdr, &buf->hdr);
    keel_gc_root_pop(rt, mark);
    frame->hdr.slots[dst] = keel_val_obj(&sl->hdr);
    return KEEL_OK;
}

int32_t keel_rt_slice_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                         const int32_t *args, int32_t argc, int32_t span_id) {
    if (argc == 2 && strcmp(op, "write_int") == 0) {
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelVal nv = frame->hdr.slots[args[1]];
        if (!hs || hs->hdr.kind != KEEL_OBJ_HASH_STATE || nv.tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: write_int", span_id);
        }
        hs->state = keel_fnv_write_int(hs->state, nv.payload);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (argc == 2 && strcmp(op, "write_bytes") == 0) {
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelObjByteBuf *buf = NULL;
        size_t start = 0, len = 0;
        if (!hs || hs->hdr.kind != KEEL_OBJ_HASH_STATE ||
            !get_byte_view(frame->hdr.slots[args[1]], &buf, &start, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: write_bytes", span_id);
        }
        const uint8_t *ptr = (buf && len > 0) ? (buf->data + start) : NULL;
        hs->state = keel_fnv_write_bytes(hs->state, 0x42, ptr, len);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    return keel_rt_str_op(rt, frame, dst, op, args, argc, span_id);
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

static FILE *io_open(const char *path, bool reading) {
#ifdef _WIN32
    /* The Windows narrow CRT interprets filenames in the active code page. */
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (n == 0) { errno = EINVAL; return NULL; }
    wchar_t *wide = malloc((size_t)n * sizeof(*wide));
    if (!wide) { errno = ENOMEM; return NULL; }
    MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, wide, n);
    FILE *file = _wfopen(wide, reading ? L"rb" : L"wb");
    int saved = errno;
    free(wide);
    errno = saved;
    return file;
#else
    return fopen(path, reading ? "rb" : "wb");
#endif
}

static const char *io_error(int code, bool reading) {
    if (reading && code == ENOENT) return "missing";
    if (code == EACCES || code == EPERM) return "denied";
    return "io error";
}

static bool rt_record_output(KeelRt *rt, bool is_stderr, bool is_binary,
                             const char *data, size_t len, bool newline) {
    /* A new invocation reuses the events array with output_count reset. */
    if (!rt->output_count) rt->output_bytes = 0;
    if (len == SIZE_MAX) return false;
    if (rt->output_count == rt->output_cap) {
        size_t new_cap = rt->output_cap ? rt->output_cap * 2 : 16;
        KeelOutputEvent *next = (KeelOutputEvent *)realloc(rt->outputs, new_cap * sizeof(KeelOutputEvent));
        if (!next) return false;
        rt->outputs = next;
        rt->output_cap = new_cap;
    }
    char *copy = (char *)malloc(len + 1);
    if (!copy) return false;
    if (len > 0) memcpy(copy, data, len);
    if (newline) copy[len++] = '\n';
    rt->outputs[rt->output_count++] = (KeelOutputEvent){is_stderr, is_binary, copy, len};
    rt->output_bytes += len;
    return true;
}

typedef enum { IO_UNIT, IO_STRING, IO_BYTES, IO_LINE, IO_EOF } IoPayload;

static int32_t finish_io_result(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *error,
                                IoPayload kind, const char *data, size_t len) {
    size_t mark = rt->temp_root_count;
    KeelVal value = keel_val_unit();
    if (error) {
        value = keel_val_obj(&keel_alloc_string(rt, error, strlen(error))->hdr);
    } else if (kind == IO_BYTES) {
        value = keel_val_obj(&keel_alloc_bytes_copy(rt, (const uint8_t *)data, len)->hdr);
    } else if (kind == IO_EOF) {
        value = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
    } else if (kind == IO_STRING || kind == IO_LINE) {
        value = keel_val_obj(&keel_alloc_string(rt, data, len)->hdr);
        if (kind == IO_LINE) {
            size_t text = keel_gc_root_push(rt, value);
            value = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", text)->hdr);
        }
    }
    size_t root = keel_gc_root_push(rt, value);
    KeelObjVariant *result = keel_alloc_variant1(rt, "Result", error ? "Err" : "Ok", root);
    frame->hdr.slots[dst] = keel_val_obj(&result->hdr);
    keel_gc_root_pop(rt, mark);
    return KEEL_OK;
}

#ifdef _WIN32
static const char *file_read_error(DWORD code) {
    switch (code) {
    case ERROR_FILE_NOT_FOUND:
    case ERROR_PATH_NOT_FOUND:
    case ERROR_INVALID_DRIVE: return "missing";
    case ERROR_ACCESS_DENIED:
    case ERROR_SHARING_VIOLATION:
    case ERROR_PRIVILEGE_NOT_HELD: return "denied";
    default: return "io error";
    }
}

static int32_t read_file_bytes_win(KeelRt *rt, KeelFrame *frame, int32_t dst, KeelObjString *path) {
    if (!path->len || memchr(path->data, '\0', path->len))
        return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);

    wchar_t local[MAX_PATH];
    wchar_t *wide = local;
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, local, MAX_PATH)) {
        int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, NULL, 0);
        if (!n) return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);
        wide = malloc((size_t)n * sizeof(*wide));
        if (!wide || !MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, wide, n)) {
            free(wide);
            return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);
        }
    }
    HANDLE file = CreateFileW(wide, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    DWORD open_error = GetLastError();
    if (wide != local) free(wide);
    if (file == INVALID_HANDLE_VALUE)
        return finish_io_result(rt, frame, dst, file_read_error(open_error), IO_UNIT, NULL, 0);

    const char *error = NULL;
    size_t mark = rt->temp_root_count;
    size_t root = keel_gc_root_push(rt, keel_val_unit());
    size_t len = 0, cap = 0;
    const size_t limit = SIZE_MAX - sizeof(KeelObjByteBuf) - 7;
    LARGE_INTEGER size;
    bool is_pipe = (GetFileType(file) == FILE_TYPE_PIPE);
    if (GetFileSizeEx(file, &size) && size.QuadPart > 0) {
        if ((uint64_t)size.QuadPart > limit) error = "io error";
        else cap = (size_t)size.QuadPart;
    }
    KeelObjByteBuf *buf = NULL;
    if (cap) {
        buf = keel_alloc_byte_buf(rt, cap);
        rt->temp_roots[root] = keel_val_obj(&buf->hdr);
    }
    /* A size is only a hint. Probe EOF before growing, including on pipes
     * and zero-size files. A short successful read need not be the last. */
    uint8_t extra[8192];
    while (!error) {
        size_t space = cap - len;
        uint8_t *out = space ? buf->data + len : extra;
        size_t want = space ? space : sizeof(extra);
        if (want > 0x40000000u) want = 0x40000000u;
        DWORD got = 0;
        if (!ReadFile(file, out, (DWORD)want, &got, NULL)) {
            DWORD code = GetLastError();
            if (code == ERROR_BROKEN_PIPE || code == ERROR_HANDLE_EOF) break;
            if (code != ERROR_MORE_DATA || !got) {
                error = file_read_error(code);
                break;
            }
        }
        if (!got) { if (is_pipe) continue; break; }
        if (!space) {
            if (got > limit - len) { error = "io error"; break; }
            cap = cap > limit / 2 ? limit : cap * 2;
            if (cap < len + got) cap = len + got;
            if (cap < sizeof(extra)) cap = sizeof(extra);
            buf = keel_alloc_byte_buf(rt, cap);
            KeelObjByteBuf *old = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[root]);
            if (len) memcpy(buf->data, old->data, len);
            memcpy(buf->data + len, extra, got);
            rt->temp_roots[root] = keel_val_obj(&buf->hdr);
        }
        len += got;
    }
    if (!CloseHandle(file) && !error) error = file_read_error(GetLastError());
    if (!error) {
        KeelObjBytes *bytes = len ? keel_alloc_bytes_view(rt, root, 0, len)
                                 : keel_alloc_bytes_copy(rt, NULL, 0);
        rt->temp_roots[root] = keel_val_obj(&bytes->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", root)->hdr);
    }
    keel_gc_root_pop(rt, mark);
    return error ? finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0) : KEEL_OK;
}
#endif

/* A single OS read can return a partial header, or several frames. fread with
   a full buffer size would wait for more bytes on a still-open pipe. */
static bool refill_stdin(KeelRt *rt) {
    enum { chunk = 8192 };
    if (rt->stdin_pos < rt->stdin_len || rt->stdin_eof) return true;
    if (!rt->stdin_buf) {
        rt->stdin_buf = malloc(chunk);
        if (!rt->stdin_buf) return false;
    }
#ifdef _WIN32
    HANDLE h = GetStdHandle(STD_INPUT_HANDLE);
    DWORD n = 0;
    if (!ReadFile(h, rt->stdin_buf, chunk, &n, NULL)) {
        DWORD e = GetLastError();
        if (e != ERROR_BROKEN_PIPE && e != ERROR_HANDLE_EOF) return false;
        n = 0;
    }
#else
    ssize_t n;
    do { n = read(STDIN_FILENO, rt->stdin_buf, chunk); } while (n < 0 && errno == EINTR);
    if (n < 0) return false;
#endif
    rt->stdin_pos = 0;
    rt->stdin_len = (size_t)n;
    rt->stdin_eof = n == 0;
    return true;
}

static int32_t read_stdin_result(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                 IoPayload kind, int64_t remaining) {
    KeelStrBuf data;
    keel_sb_init(&data);
    const char *error = remaining < 0 ? "io error" : NULL;
    while (remaining > 0) {
        if (!refill_stdin(rt)) { error = "io error"; break; }
        if (rt->stdin_eof) {
            if (kind == IO_LINE && !data.len) kind = IO_EOF;
            break;
        }
        const char *start = rt->stdin_buf + rt->stdin_pos;
        size_t n = rt->stdin_len - rt->stdin_pos;
        if ((int64_t)n > remaining) n = (size_t)remaining;
        const char *lf = kind == IO_LINE ? memchr(start, '\n', n) : NULL;
        if (lf) n = (size_t)(lf - start);
        keel_sb_append_mem(&data, start, n);
        rt->stdin_pos += n;
        if (lf) {
            rt->stdin_pos++;
            if (data.len && data.data[data.len - 1] == '\r') data.len--;
            break;
        }
        remaining -= (int64_t)n;
    }
    if (!error && kind != IO_BYTES && !utf8_is_valid((const uint8_t *)data.data, data.len))
        error = "invalid UTF-8";
    int32_t status = finish_io_result(rt, frame, dst, error, kind, data.data, data.len);
    keel_sb_free(&data);
    return status;
}

static const char *output_data(KeelObjHdr *obj, bool binary, size_t *len) {
    if (!obj) return NULL;
    if (binary && obj->kind == KEEL_OBJ_BYTES) {
        KeelObjBytes *b = (KeelObjBytes *)obj;
        *len = b->len;
        return b->len ? (const char *)b->buf->data + b->start : "";
    }
    if (!binary && obj->kind == KEEL_OBJ_STRING) {
        KeelObjString *s = (KeelObjString *)obj;
        *len = s->len;
        return s->data;
    }
    return NULL;
}

int32_t keel_rt_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                      const int32_t *args, int32_t argc, int32_t span_id) {
    if (rt->ctfe_budget != NULL) {
        return keel_raise_fatal_span_id(rt, "IO operation is not allowed in constant evaluation", span_id);
    }

    bool binary = strcmp(op, "write_stdout_bytes") == 0;
    if ((binary || strcmp(op, "println") == 0 || strcmp(op, "eprintln") == 0) && argc == 1) {
        bool is_stderr = op[0] == 'e';
        size_t len;
        const char *data = output_data(keel_val_as_obj(frame->hdr.slots[args[0]]), binary, &len);
        if (!data) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        const char *error = NULL;
        if (rt->capture_output) {
            if (!rt_record_output(rt, is_stderr, binary, data, len, !binary)) error = "io error";
        } else {
            FILE *stream = is_stderr ? stderr : stdout;
#ifdef _WIN32
            if (rt->embedded_mode) {
                HANDLE h = GetStdHandle(is_stderr ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
                if (fflush(stream) || !win32_write_all_handle(h, (const uint8_t *)data, len) ||
                    (!binary && !win32_write_all_handle(h, (const uint8_t *)"\n", 1)))
                    error = "io error";
                return finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0);
            }
            _setmode(_fileno(stream), _O_BINARY);
#endif
            if (fwrite(data, 1, len, stream) != len ||
                (!binary && fputc('\n', stream) == EOF) || fflush(stream) != 0)
                error = "io error";
        }
        return finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0);
    }

    if (strcmp(op, "read_stdin") == 0 && argc == 0)
        return read_stdin_result(rt, frame, dst, IO_STRING, INT64_MAX);
    if (strcmp(op, "read_stdin_line") == 0 && argc == 0)
        return read_stdin_result(rt, frame, dst, IO_LINE, INT64_MAX);
    if (strcmp(op, "read_stdin_bytes") == 0 && argc == 1) {
        KeelVal count = frame->hdr.slots[args[0]];
        if (count.tag != KEEL_VAL_INT)
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        return read_stdin_result(rt, frame, dst, IO_BYTES, count.payload);
    }

#ifdef _WIN32
    if (argc == 1 && strcmp(op, "read_file_bytes") == 0) {
        KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!o || o->kind != KEEL_OBJ_STRING)
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        return read_file_bytes_win(rt, frame, dst, (KeelObjString *)o);
    }
#endif
    /* POSIX host dispatch already reads open/fstat/read into a rooted byte buffer. */
    bool os_handled = false;
    int32_t os_status = keel_host_os_op(rt, frame, dst, op, args, argc, span_id, &os_handled);
    if (os_handled) return os_status;

    bool reading = strcmp(op, "read_file") == 0 || strcmp(op, "read_file_bytes") == 0;
    binary = strcmp(op, "read_file_bytes") == 0 || strcmp(op, "write_file_bytes") == 0;
    if (!(reading ? argc == 1 : (binary || strcmp(op, "write_file") == 0) && argc == 2))
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);

    KeelObjHdr *ph = keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ph || ph->kind != KEEL_OBJ_STRING)
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
    KeelObjString *path = (KeelObjString *)ph;
    const char *data = NULL;
    size_t len = 0;
    if (!reading) {
        data = output_data(keel_val_as_obj(frame->hdr.slots[args[1]]), binary, &len);
        if (!data) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
    }
    KeelStrBuf contents;
    keel_sb_init(&contents);
    const char *error = NULL;
    if ((binary && !path->len) || memchr(path->data, '\0', path->len)) {
        error = "io error";
    } else {
        FILE *file = io_open(path->data, reading);
        if (!file) {
            error = io_error(errno, reading);
        } else {
            if (reading) {
                char chunk[8192];
                size_t n;
                do {
                    n = fread(chunk, 1, sizeof(chunk), file);
                    if (ferror(file)) { error = io_error(errno, true); break; }
                    keel_sb_append_mem(&contents, chunk, n);
                } while (n == sizeof(chunk));
            } else {
                if (fwrite(data, 1, len, file) != len)
                    error = io_error(errno, false);
            }
            if (fclose(file) != 0 && !error) error = io_error(errno, reading);
        }
    }
    if (!error && reading && !binary && !utf8_is_valid((const uint8_t *)contents.data, contents.len))
        error = "invalid UTF-8";

    IoPayload kind = !reading ? IO_UNIT : binary ? IO_BYTES : IO_STRING;
    int32_t status = finish_io_result(rt, frame, dst, error, kind, contents.data, contents.len);
    keel_sb_free(&contents);
    return status;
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
