#include "keel_rt_internal.h"

/* ============================================================================
 * String, ByteBuilder & Slice Runtime ABI Operations
 * ============================================================================ */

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

void keel_byte_builder_reserve_rooted(KeelRt *rt, size_t bb_root, size_t count, size_t *out_off) {
    KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[bb_root]);
    if (count > SIZE_MAX - bb->used) abort();
    size_t total = bb->used + count;
    size_t cap = bb->buf ? bb->buf->cap : 0;
    if (total > cap) {
        size_t new_cap = (cap > SIZE_MAX / 2) ? total : cap * 2;
        if (new_cap < 64) new_cap = 64;
        if (new_cap < total) new_cap = total;
        if (bb->buf != NULL && bb->buf == rt->bb_scratch && bb == rt->bb_scratch_owner) {
            (void)keel_bb_scratch_grow(rt, bb, new_cap);
        } else {
            KeelObjByteBuf *nb = keel_alloc_byte_buf(rt, new_cap);
            bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[bb_root]);
            if (bb->buf && bb->used > 0) {
                memcpy(nb->data, bb->buf->data, bb->used);
            }
            bb->buf = nb;
            keel_gc_write_barrier_obj(rt, &bb->hdr, &nb->hdr);
        }
    }
    *out_off = bb->used;
    bb->used = total;
}

static void bb_scratch_release_after_freeze(KeelRt *rt, KeelObjByteBuilder *bb) {
    if (rt->bb_scratch_cap > (4u * 1024u * 1024u)) {
        free(rt->bb_scratch);
        rt->bb_scratch = NULL;
        rt->bb_scratch_cap = 0;
    }
    if (rt->bb_scratch_owner == bb) {
        rt->bb_scratch_owner = NULL;
        rt->bb_scratch_owner_arena_off = SIZE_MAX;
    }
}

static int32_t str_op_freeze_to_string(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                       int32_t builder_slot, bool unwrap, int32_t span_id) {
    KeelObjBuilder *b = (KeelObjBuilder *)keel_val_as_obj(frame->hdr.slots[builder_slot]);
    if (!b || b->hdr.kind != KEEL_OBJ_BUILDER || b->frozen) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: freeze_to_string", span_id);
    }
    KeelVal inner = b->inner;
    b->frozen = 1;
    b->inner = keel_val_unit();
    KeelObjHdr *io = keel_val_as_obj(inner);
    if (!io || io->kind != KEEL_OBJ_BYTE_BUILDER) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: freeze_to_string", span_id);
    }
    KeelObjByteBuilder *bb = (KeelObjByteBuilder *)io;
    size_t len = bb->used;
    KeelObjByteBuf *buf = bb->buf;
    /* Drop the buffer edge before any allocation may trigger GC, so a frozen
     * ByteBuilder still sitting in the stack arena never promotes a dead buf. */
    bb->buf = NULL;
    bb->used = 0;
    bool was_scratch = (buf != NULL && buf == rt->bb_scratch);
    const uint8_t *ptr = (buf && len > 0) ? buf->data : (const uint8_t *)"";

    if (keel_utf8_is_valid(ptr, len)) {
        if (unwrap) {
            if (len <= (SIZE_MAX - sizeof(KeelObjString) - 8u)) {
                size_t ssz = (sizeof(KeelObjString) + len + 1u + 7u) & ~(size_t)7u;
                uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
                uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
                if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= ssz) {
                    uint8_t *cur = rt->hdr.nursery_cur;
                    rt->hdr.nursery_cur = cur + ssz;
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
                    if (was_scratch) bb_scratch_release_after_freeze(rt, bb);
                    frame->hdr.slots[builder_slot] = keel_val_unit();
                    frame->hdr.slots[dst] = keel_val_obj(&str->hdr);
                    return KEEL_OK;
                }
            }
        } else {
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
                    if (was_scratch) bb_scratch_release_after_freeze(rt, bb);
                    frame->hdr.slots[builder_slot] = keel_val_unit();
                    frame->hdr.slots[dst] = keel_val_obj(&res->hdr);
                    return KEEL_OK;
                }
            }
        }
        size_t mark = rt->temp_root_count;
        size_t r_buf = 0;
        if (!was_scratch && buf != NULL && len > 0) {
            r_buf = keel_gc_root_push(rt, keel_val_obj(&buf->hdr));
        }
        KeelObjString *str = keel_alloc_string(rt, NULL, len);
        if (len > 0) {
            if (was_scratch) {
                memcpy(str->data, rt->bb_scratch->data, len);
            } else {
                buf = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
                memcpy(str->data, buf->data, len);
            }
        }
        str->data[len] = '\0';
        keel_gc_root_pop(rt, mark);
        if (was_scratch) bb_scratch_release_after_freeze(rt, bb);
        frame->hdr.slots[builder_slot] = keel_val_unit();
        if (unwrap) {
            frame->hdr.slots[dst] = keel_val_obj(&str->hdr);
        } else {
            KeelVal *out = &frame->hdr.slots[dst];
            *out = keel_ops_box_slot(rt, out, "Result", "Ok", keel_val_obj(&str->hdr));
        }
        return KEEL_OK;
    }

    if (was_scratch) bb_scratch_release_after_freeze(rt, bb);
    frame->hdr.slots[builder_slot] = keel_val_unit();
    if (unwrap) {
        return keel_raise_panic(rt, frame, "invalid UTF-8", span_id);
    }
    KeelObjString *err_msg = keel_alloc_string(rt, "invalid UTF-8", 13);
    KeelVal *out = &frame->hdr.slots[dst];
    *out = keel_ops_box_slot(rt, out, "Result", "Err", keel_val_obj(&err_msg->hdr));
    return KEEL_OK;
}

int32_t keel_rt_str_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                       const int32_t *args, int32_t argc, int32_t span_id) {
    /* Hot-path fast dispatch for tight byte/string loops */
    if (op[0] == 'f' && argc == 1) {
        if (strcmp(op, "freeze_to_string_unwrap") == 0) {
            return str_op_freeze_to_string(rt, frame, dst, args[0], true, span_id);
        }
        if (strcmp(op, "freeze_to_string") == 0) {
            return str_op_freeze_to_string(rt, frame, dst, args[0], false, span_id);
        }
    }
    if (op[0] == 'b' && argc == 2 && strcmp(op, "byte_at") == 0) {
        KeelObjByteBuf *buf = NULL;
        size_t start = 0, len = 0;
        KeelVal idx_v = frame->hdr.slots[args[1]];
        if (!keel_get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len) || idx_v.tag != KEEL_VAL_INT) {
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
        if (frozen || !keel_ops_obj_length(u, &len)) {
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
        const size_t bsz = (sizeof(KeelObjBytes) + 7u) & ~(size_t)7u;
        if (len == 0) {
            uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
            uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
            if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= bsz) {
                uint8_t *cur = rt->hdr.nursery_cur;
                rt->hdr.nursery_cur = cur + bsz;
                KeelObjBytes *b = (KeelObjBytes *)cur;
                b->hdr.kind = KEEL_OBJ_BYTES;
                b->hdr.flags = 0;
                b->hdr.reserved = 0;
                b->hdr.reserved2 = 0;
                b->hdr.obj_size = bsz;
                b->hdr.gc_next = NULL;
                b->buf = NULL;
                b->start = 0;
                b->len = 0;
                frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
                return KEEL_OK;
            }
        } else if (len <= (SIZE_MAX - offsetof(KeelObjByteBuf, data) - 7u - bsz)) {
            size_t bufsz = (offsetof(KeelObjByteBuf, data) + len + 7u) & ~(size_t)7u;
            if (bufsz < ((sizeof(KeelObjByteBuf) + 7u) & ~(size_t)7u)) {
                bufsz = (sizeof(KeelObjByteBuf) + 7u) & ~(size_t)7u;
            }
            uintptr_t ncur = (uintptr_t)rt->hdr.nursery_cur;
            uintptr_t nlim = (uintptr_t)rt->hdr.nursery_limit;
            if (ncur != 0 && nlim > ncur && (size_t)(nlim - ncur) >= bufsz + bsz) {
                uint8_t *cur = rt->hdr.nursery_cur;
                rt->hdr.nursery_cur = cur + bufsz + bsz;
                KeelObjByteBuf *buf = (KeelObjByteBuf *)cur;
                buf->hdr.kind = KEEL_OBJ_BYTE_BUF;
                buf->hdr.flags = 0;
                buf->hdr.reserved = 0;
                buf->hdr.reserved2 = 0;
                buf->hdr.obj_size = bufsz;
                buf->hdr.gc_next = NULL;
                buf->cap = len;
                memcpy(buf->data, s->data, len);
                KeelObjBytes *b = (KeelObjBytes *)(cur + bufsz);
                b->hdr.kind = KEEL_OBJ_BYTES;
                b->hdr.flags = 0;
                b->hdr.reserved = 0;
                b->hdr.reserved2 = 0;
                b->hdr.obj_size = bsz;
                b->hdr.gc_next = NULL;
                b->buf = buf;
                b->start = 0;
                b->len = len;
                frame->hdr.slots[dst] = keel_val_obj(&b->hdr);
                return KEEL_OK;
            }
        }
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
        } else {
            b->buf = NULL;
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
        if (!keel_get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: to_string", span_id);
        }
        const uint8_t *ptr = (buf && len > 0) ? (buf->data + start) : (const uint8_t *)"";
        if (keel_utf8_is_valid(ptr, len)) {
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
                keel_get_byte_view(frame->hdr.slots[args[0]], &buf, &start, &len);
                memcpy(str->data, buf->data + start, len);
            }
            /* Never steal a slice's backing store. keel_alloc_string owns
             * the trailing NUL and the ABI exposes the complete Result. */
            KeelVal *out = &frame->hdr.slots[dst];
            *out = keel_ops_box_slot(rt, out, "Result", "Ok", keel_val_obj(&str->hdr));
        } else {
            KeelObjString *err_msg = keel_alloc_string(rt, "invalid UTF-8", 13);
            KeelVal *out = &frame->hdr.slots[dst];
            *out = keel_ops_box_slot(rt, out, "Result", "Err", keel_val_obj(&err_msg->hdr));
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
        keel_byte_builder_reserve_rooted(rt, r_bb, 1, &off);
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
            keel_byte_builder_reserve_rooted(rt, r_bb, slen, &off);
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
            !keel_get_byte_view(frame->hdr.slots[args[1]], &sbuf, &sstart, &slen)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: push_slice", span_id);
        }
        if (slen > 0) {
            size_t mark = rt->temp_root_count;
            size_t r_bb = keel_gc_root_push(rt, u);
            size_t off = 0;
            keel_byte_builder_reserve_rooted(rt, r_bb, slen, &off);
            KeelObjByteBuilder *bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
            keel_get_byte_view(frame->hdr.slots[args[1]], &sbuf, &sstart, &slen);
            if (sbuf == bb->buf) {
                memmove(bb->buf->data + off, sbuf->data + sstart, slen);
            } else {
                memcpy(bb->buf->data + off, sbuf->data + sstart, slen);
            }
            keel_gc_root_pop(rt, mark);
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: str_op", span_id);
}


int32_t keel_rt_slice_borrow(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t recv_slot,
                             int32_t range_slot, int32_t span_id) {
    KeelObjByteBuf *buf = NULL;
    size_t vstart = 0, vlen = 0;
    KeelObjRange *rg = (KeelObjRange *)keel_val_as_obj(frame->hdr.slots[range_slot]);
    if (!keel_get_byte_view(frame->hdr.slots[recv_slot], &buf, &vstart, &vlen) ||
        !rg || rg->hdr.kind != KEEL_OBJ_RANGE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Slice_borrow", span_id);
    }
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
            !keel_get_byte_view(frame->hdr.slots[args[1]], &buf, &start, &len)) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: write_bytes", span_id);
        }
        const uint8_t *ptr = (buf && len > 0) ? (buf->data + start) : NULL;
        hs->state = keel_fnv_write_bytes(hs->state, 0x42, ptr, len);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    return keel_rt_str_op(rt, frame, dst, op, args, argc, span_id);
}
