#include "keel_rt_internal.h"

/* ============================================================================
 * List & Hash Table Operations
 * ============================================================================ */

void keel_list_widen_to_val_rooted(KeelRt *rt, size_t list_root, size_t min_cap) {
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

void keel_table_share(KeelRt *rt, KeelObjTable *dst, KeelObjTable *src) {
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
    keel_table_share(rt, t, copy);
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
