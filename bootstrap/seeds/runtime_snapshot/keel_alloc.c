#include "keel_rt_internal.h"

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
    t->key_kind = KEEL_LIST_ELEM_VAL;
    t->item_kind = KEEL_LIST_ELEM_VAL;
    t->bcap = 0;
    t->bused = 0;
    t->ecap = 0;
    t->eused = 0;
    t->free_head = KEEL_TABLE_EMPTY_IDX;
    t->ord_head = KEEL_TABLE_EMPTY_IDX;
    t->ord_tail = KEEL_TABLE_EMPTY_IDX;
    t->len = 0;
    t->meta = NULL;
    t->keys = NULL;
    t->items = NULL;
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
KeelVal keel_ops_box_slot(KeelRt *rt, KeelVal *slot, const char *owner, const char *tag, KeelVal item) {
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
