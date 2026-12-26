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

static inline int64_t fnv_byte_inline(int64_t h, uint8_t b) {
    uint64_t uh = (uint64_t)h;
    uh = (uh ^ (uint64_t)b) * (uint64_t)KEEL_FNV_PRIME;
    return (int64_t)uh;
}

static inline int64_t fnv_word_inline(int64_t h, int64_t n) {
    uint64_t u = (uint64_t)n;
    uint64_t uh = (uint64_t)h;
    uh = (uh ^ (u & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 8) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 16) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 24) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 32) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 40) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 48) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    uh = (uh ^ ((u >> 56) & 0xffu)) * (uint64_t)KEEL_FNV_PRIME;
    return (int64_t)uh;
}

static inline int64_t fnv_write_int_inline(int64_t h, int64_t n) {
    return fnv_word_inline(fnv_byte_inline(h, 3), n);
}

static inline int64_t fnv_write_bytes_inline(int64_t h, uint8_t tag, const uint8_t *data, size_t len) {
    uint64_t uh = (uint64_t)fnv_word_inline(fnv_byte_inline(h, tag), (int64_t)len);
    for (size_t i = 0; i < len; i++) {
        uh = (uh ^ (uint64_t)data[i]) * (uint64_t)KEEL_FNV_PRIME;
    }
    return (int64_t)uh;
}

static inline int64_t fast_str_hash(const uint8_t *data, size_t len) {
    uint64_t h = (uint64_t)len * 0x9e3779b97f4a7c15ULL ^ 0xbf58476d1ce4e5b9ULL;
    size_t i = 0;
    while (i + 8u <= len) {
        uint64_t w = 0;
        memcpy(&w, data + i, 8u);
        h = (h ^ w) * 0x94d049bb133111ebULL;
        h ^= h >> 31;
        i += 8u;
    }
    if (i < len) {
        uint64_t tail = 0;
        memcpy(&tail, data + i, len - i);
        h = (h ^ tail) * 0x94d049bb133111ebULL;
        h ^= h >> 31;
    }
    return (int64_t)h;
}

static inline bool try_hash_key_fast(KeelVal key, int64_t *out_h) {
    if (key.tag == KEEL_VAL_INT) {
        *out_h = key.payload;
        return true;
    }
    if (key.tag == KEEL_VAL_OBJ && key.payload != 0) {
        KeelObjHdr *o = (KeelObjHdr *)(uintptr_t)key.payload;
        if (o->kind == KEEL_OBJ_STRING) {
            const KeelObjString *s = (const KeelObjString *)o;
            *out_h = fast_str_hash((const uint8_t *)s->data, s->len);
            return true;
        }
    }
    return keel_try_hash_sync(KEEL_FNV_OFFSET, key, out_h, 0);
}

int64_t keel_table_canonical_key_hash(const KeelObjTable *t, uint32_t slot) {
    if (t->key_kind == KEEL_LIST_ELEM_I64) {
        return fnv_write_int_inline(KEEL_FNV_OFFSET, ((const KeelObjI64Array *)t->keys)->items[slot]);
    }
    KeelVal k = ((const KeelObjValArray *)t->keys)->items[slot];
    if (k.tag == KEEL_VAL_INT) {
        return fnv_write_int_inline(KEEL_FNV_OFFSET, k.payload);
    }
    if (k.tag == KEEL_VAL_OBJ && k.payload != 0) {
        KeelObjHdr *ko = (KeelObjHdr *)(uintptr_t)k.payload;
        if (ko->kind == KEEL_OBJ_STRING) {
            const KeelObjString *s = (const KeelObjString *)ko;
            return fnv_write_bytes_inline(KEEL_FNV_OFFSET, 0x53, (const uint8_t *)s->data, s->len);
        }
    }
    return keel_table_hash_get(t, slot);
}

static inline KeelVal table_alloc_opt_none(KeelRt *rt) {
    if (rt->worker_id == 0) {
        size_t sz = (sizeof(KeelObjVariant) + 7u) & ~(size_t)7u;
        uint8_t *cur = rt->hdr.nursery_cur;
        uint8_t *lim = rt->hdr.nursery_limit;
        if (cur != NULL && lim > cur && (size_t)(lim - cur) >= sz) {
            rt->hdr.nursery_cur = cur + sz;
            KeelObjVariant *v = (KeelObjVariant *)cur;
            v->hdr.kind = KEEL_OBJ_VARIANT;
            v->hdr.flags = 0;
            v->hdr.reserved = 0;
            v->hdr.reserved2 = 0;
            v->hdr.obj_size = sz;
            v->hdr.gc_next = NULL;
            v->owner = "Option";
            v->tag = "None";
            v->len = 0;
            return keel_val_obj(&v->hdr);
        }
    }
    return keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
}

static inline KeelVal table_alloc_opt_some(KeelRt *rt, KeelVal *dst_slot, KeelVal item) {
    if (rt->worker_id == 0) {
        size_t sz = (offsetof(KeelObjVariant, items) + sizeof(KeelVal) + 7u) & ~(size_t)7u;
        uint8_t *cur = rt->hdr.nursery_cur;
        uint8_t *lim = rt->hdr.nursery_limit;
        if (cur != NULL && lim > cur && (size_t)(lim - cur) >= sz) {
            rt->hdr.nursery_cur = cur + sz;
            KeelObjVariant *v = (KeelObjVariant *)cur;
            v->hdr.kind = KEEL_OBJ_VARIANT;
            v->hdr.flags = 0;
            v->hdr.reserved = 0;
            v->hdr.reserved2 = 0;
            v->hdr.obj_size = sz;
            v->hdr.gc_next = NULL;
            v->owner = "Option";
            v->tag = "Some";
            v->len = 1;
            v->items[0] = item;
            return keel_val_obj(&v->hdr);
        }
    }
    return keel_ops_box_slot(rt, dst_slot, "Option", "Some", item);
}

static inline int table_key_eq_fast(const KeelRt *rt, KeelVal a, KeelVal b) {
    if (a.tag != b.tag) return 0;
    if (a.tag == KEEL_VAL_INT || a.tag == KEEL_VAL_BOOL || a.tag == KEEL_VAL_RUNE) {
        return a.payload == b.payload ? 1 : 0;
    }
    if (a.tag == KEEL_VAL_OBJ) {
        KeelObjHdr *oa = (KeelObjHdr *)(uintptr_t)a.payload;
        KeelObjHdr *ob = (KeelObjHdr *)(uintptr_t)b.payload;
        if (oa == ob) {
            if (!oa || oa->kind == KEEL_OBJ_STRING || oa->kind == KEEL_OBJ_BYTES) return 1;
        }
        if (oa && ob && oa->kind == KEEL_OBJ_STRING && ob->kind == KEEL_OBJ_STRING) {
            const KeelObjString *sa = (const KeelObjString *)oa;
            const KeelObjString *sb = (const KeelObjString *)ob;
            if (sa->len != sb->len) return 0;
            return (sa->len == 0 || memcmp(sa->data, sb->data, sa->len) == 0) ? 1 : 0;
        }
    }
    return keel_try_equal_sync(rt, true, a, b, 0);
}

int keel_table_find_sync(const KeelRt *rt, const KeelObjTable *t, int64_t hash, KeelVal key,
                         uint32_t *out_bidx, uint32_t *out_slot, uint32_t *out_ins_bidx) {
    if (!t || t->bcap == 0) {
        if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
        if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
        if (out_ins_bidx) *out_ins_bidx = KEEL_TABLE_EMPTY_IDX;
        return 0;
    }
    uint32_t mask = t->bcap - 1u;
    uint64_t mixed = keel_table_mix_hash(hash);
    uint8_t tag = keel_table_ctrl_tag(mixed);
    uint32_t b = (uint32_t)(mixed & (uint64_t)mask);
    const uint8_t *ctrls = keel_table_ctrls(t);
    const uint32_t *bslots = keel_table_bslots(t);
    uint32_t first_tomb = KEEL_TABLE_EMPTY_IDX;

    if (t->key_kind == KEEL_LIST_ELEM_I64) {
        if (key.tag != KEEL_VAL_INT) {
            if (!out_ins_bidx) {
                if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
                if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
                return 0;
            }
            for (;;) {
                uint8_t c = ctrls[b];
                if (c == KEEL_TABLE_CTRL_EMPTY) {
                    if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
                    if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
                    *out_ins_bidx = (first_tomb != KEEL_TABLE_EMPTY_IDX) ? first_tomb : b;
                    return 0;
                }
                if (c == KEEL_TABLE_CTRL_TOMB && first_tomb == KEEL_TABLE_EMPTY_IDX) {
                    first_tomb = b;
                }
                b = (b + 1u) & mask;
            }
        }
        const int64_t *k_i64 = ((const KeelObjI64Array *)t->keys)->items;
        int64_t target = key.payload;
        for (;;) {
            uint8_t c = ctrls[b];
            if (c == tag) {
                uint32_t slot = bslots[b];
                if (k_i64[slot] == target) {
                    if (out_bidx) *out_bidx = b;
                    if (out_slot) *out_slot = slot;
                    return 1;
                }
            } else if (c == KEEL_TABLE_CTRL_EMPTY) {
                if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
                if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
                if (out_ins_bidx) {
                    *out_ins_bidx = (first_tomb != KEEL_TABLE_EMPTY_IDX) ? first_tomb : b;
                }
                return 0;
            } else if (c == KEEL_TABLE_CTRL_TOMB) {
                if (first_tomb == KEEL_TABLE_EMPTY_IDX) first_tomb = b;
            }
            b = (b + 1u) & mask;
        }
    }

    const KeelVal *k_vals = ((const KeelObjValArray *)t->keys)->items;
    if (key.tag == KEEL_VAL_OBJ && key.payload != 0 &&
        ((KeelObjHdr *)(uintptr_t)key.payload)->kind == KEEL_OBJ_STRING) {
        const KeelObjString *ks = (const KeelObjString *)(uintptr_t)key.payload;
        size_t klen = ks->len;
        const char *kdata = ks->data;
        for (;;) {
            uint8_t c = ctrls[b];
            if (c == tag) {
                uint32_t slot = bslots[b];
                if (keel_table_hash_get(t, slot) == hash) {
                    KeelVal kv = k_vals[slot];
                    if (kv.tag == KEEL_VAL_OBJ && kv.payload != 0) {
                        KeelObjHdr *ko = (KeelObjHdr *)(uintptr_t)kv.payload;
                        if (ko == &ks->hdr) {
                            if (out_bidx) *out_bidx = b;
                            if (out_slot) *out_slot = slot;
                            return 1;
                        }
                        if (ko->kind == KEEL_OBJ_STRING) {
                            const KeelObjString *s = (const KeelObjString *)ko;
                            if (s->len == klen && (klen == 0 || memcmp(s->data, kdata, klen) == 0)) {
                                if (out_bidx) *out_bidx = b;
                                if (out_slot) *out_slot = slot;
                                return 1;
                            }
                        }
                    }
                }
            } else if (c == KEEL_TABLE_CTRL_EMPTY) {
                if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
                if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
                if (out_ins_bidx) {
                    *out_ins_bidx = (first_tomb != KEEL_TABLE_EMPTY_IDX) ? first_tomb : b;
                }
                return 0;
            } else if (c == KEEL_TABLE_CTRL_TOMB) {
                if (first_tomb == KEEL_TABLE_EMPTY_IDX) first_tomb = b;
            }
            b = (b + 1u) & mask;
        }
    }

    for (;;) {
        uint8_t c = ctrls[b];
        if (c == tag) {
            uint32_t slot = bslots[b];
            if (keel_table_hash_get(t, slot) == hash) {
                int eq = table_key_eq_fast(rt, k_vals[slot], key);
                if (eq < 0) return -1;
                if (eq > 0) {
                    if (out_bidx) *out_bidx = b;
                    if (out_slot) *out_slot = slot;
                    return 1;
                }
            }
        } else if (c == KEEL_TABLE_CTRL_EMPTY) {
            if (out_bidx) *out_bidx = KEEL_TABLE_EMPTY_IDX;
            if (out_slot) *out_slot = KEEL_TABLE_EMPTY_IDX;
            if (out_ins_bidx) {
                *out_ins_bidx = (first_tomb != KEEL_TABLE_EMPTY_IDX) ? first_tomb : b;
            }
            return 0;
        } else if (c == KEEL_TABLE_CTRL_TOMB) {
            if (first_tomb == KEEL_TABLE_EMPTY_IDX) first_tomb = b;
        }
        b = (b + 1u) & mask;
    }
}

static void table_widen_keys_rooted(KeelRt *rt, size_t table_root) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    if (t->key_kind != KEEL_LIST_ELEM_I64 || !t->keys) return;
    uint32_t ecap = t->ecap;
    KeelObjValArray *nv = keel_alloc_val_array(rt, ecap);
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    const int64_t *old_k = ((const KeelObjI64Array *)t->keys)->items;
    for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
        nv->items[cur] = keel_val_int(old_k[cur]);
    }
    t->keys = &nv->hdr;
    t->key_kind = KEEL_LIST_ELEM_VAL;
    t->shared &= (uint8_t)~KEEL_TABLE_SHARED_KEYS;
    keel_gc_wb_obj(rt, &t->hdr, &nv->hdr);
}

static void table_widen_items_rooted(KeelRt *rt, size_t table_root) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    if (!t->is_map || t->item_kind != KEEL_LIST_ELEM_I64 || !t->items) return;
    uint32_t ecap = t->ecap;
    KeelObjValArray *nv = keel_alloc_val_array(rt, ecap);
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    const int64_t *old_v = ((const KeelObjI64Array *)t->items)->items;
    for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
        nv->items[cur] = keel_val_int(old_v[cur]);
    }
    t->items = &nv->hdr;
    t->item_kind = KEEL_LIST_ELEM_VAL;
    t->shared &= (uint8_t)~KEEL_TABLE_SHARED_ITEMS;
    keel_gc_wb_obj(rt, &t->hdr, &nv->hdr);
}

static void table_rehash_buckets_only_rooted(KeelRt *rt, size_t table_root, uint32_t new_bcap) {
    if (new_bcap < 8u || new_bcap > (1u << 28)) abort();
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    if (new_bcap == t->bcap && !(t->shared & KEEL_TABLE_SHARED_META)) {
        /* In-place tombstone compaction: zero allocations, preserves slot_meta & order links. */
        uint32_t *bslots = keel_table_bslots(t);
        uint8_t *ctrls = keel_table_ctrls(t);
        uint32_t mask = new_bcap - 1u;
        memset(ctrls, 0, new_bcap);
        for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
            int64_t h = keel_table_hash_get(t, cur);
            uint64_t mixed = keel_table_mix_hash(h);
            uint8_t tag = keel_table_ctrl_tag(mixed);
            uint32_t b = (uint32_t)(mixed & (uint64_t)mask);
            while (ctrls[b] != KEEL_TABLE_CTRL_EMPTY) {
                b = (b + 1u) & mask;
            }
            ctrls[b] = tag;
            bslots[b] = cur;
        }
        t->bused = t->len;
        return;
    }
    uint32_t ecap = t->ecap;
    KeelObjRawBuf *new_meta = keel_alloc_raw_buf(rt, keel_table_meta_bytes(ecap, new_bcap));
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);

    if (t->eused > 0) {
        memcpy(new_meta->data, t->meta->data, (size_t)t->eused * 16u);
    }
    uint32_t *new_bslots = (uint32_t *)(void *)(new_meta->data + (size_t)ecap * 16u);
    uint8_t *new_ctrls = new_meta->data + (size_t)ecap * 16u + (size_t)new_bcap * 4u;
    uint32_t mask = new_bcap - 1u;

    for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
        int64_t h = keel_table_hash_get(t, cur);
        uint64_t mixed = keel_table_mix_hash(h);
        uint8_t tag = keel_table_ctrl_tag(mixed);
        uint32_t b = (uint32_t)(mixed & (uint64_t)mask);
        while (new_ctrls[b] != KEEL_TABLE_CTRL_EMPTY) {
            b = (b + 1u) & mask;
        }
        new_ctrls[b] = tag;
        new_bslots[b] = cur;
    }

    t->bcap = new_bcap;
    t->bused = t->len;
    t->meta = new_meta;
    t->shared &= (uint8_t)~KEEL_TABLE_SHARED_META;
    keel_gc_wb_obj(rt, &t->hdr, &new_meta->hdr);
}

static void table_grow_rooted(KeelRt *rt, size_t table_root, uint32_t new_bcap, uint32_t new_ecap,
                              uint8_t new_k_kind, uint8_t new_v_kind) {
    if (new_bcap < 8u || new_bcap > (1u << 28) || new_ecap < 6u || new_ecap > (1u << 28)) abort();
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    bool is_map = (t->is_map != 0);

    size_t mark = rt->temp_root_count;
    KeelObjRawBuf *new_meta = keel_alloc_raw_buf(rt, keel_table_meta_bytes(new_ecap, new_bcap));
    size_t r_meta = keel_gc_root_push(rt, keel_val_obj(&new_meta->hdr));

    KeelObjHdr *new_keys = (new_k_kind == KEEL_LIST_ELEM_I64)
                               ? &keel_alloc_i64_array(rt, new_ecap)->hdr
                               : &keel_alloc_val_array(rt, new_ecap)->hdr;
    size_t r_keys = keel_gc_root_push(rt, keel_val_obj(new_keys));

    KeelObjHdr *new_items = NULL;
    if (is_map) {
        new_items = (new_v_kind == KEEL_LIST_ELEM_I64)
                        ? &keel_alloc_i64_array(rt, new_ecap)->hdr
                        : &keel_alloc_val_array(rt, new_ecap)->hdr;
    }

    /* Reload after possible GC */
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    new_meta = (KeelObjRawBuf *)keel_val_as_obj(rt->temp_roots[r_meta]);
    new_keys = keel_val_as_obj(rt->temp_roots[r_keys]);

    uint32_t *new_bslots = (uint32_t *)(void *)(new_meta->data + (size_t)new_ecap * 16u);
    uint8_t *new_ctrls = new_meta->data + (size_t)new_ecap * 16u + (size_t)new_bcap * 4u;
    uint32_t mask = new_bcap - 1u;

    bool k_wb = (new_k_kind == KEEL_LIST_ELEM_VAL) && keel_gc_owner_needs_wb(rt, new_keys);
    bool v_wb = is_map && (new_v_kind == KEEL_LIST_ELEM_VAL) && keel_gc_owner_needs_wb(rt, new_items);

    uint32_t dst = 0;
    if (t->meta && t->len > 0) {
        for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
            int64_t h = keel_table_hash_get(t, cur);
            uint64_t mixed = keel_table_mix_hash(h);
            uint8_t tag = keel_table_ctrl_tag(mixed);
            uint32_t b = (uint32_t)(mixed & (uint64_t)mask);
            while (new_ctrls[b] != KEEL_TABLE_CTRL_EMPTY) {
                b = (b + 1u) & mask;
            }
            new_ctrls[b] = tag;
            new_bslots[b] = dst;

            uint8_t *sm = new_meta->data + (size_t)dst * 16u;
            memcpy(sm, &h, sizeof(int64_t));
            uint32_t prev_i = (dst == 0) ? KEEL_TABLE_EMPTY_IDX : (dst - 1u);
            uint32_t next_i = KEEL_TABLE_EMPTY_IDX;
            *(uint32_t *)(void *)(sm + 8u) = prev_i;
            *(uint32_t *)(void *)(sm + 12u) = next_i;
            if (dst > 0) {
                *(uint32_t *)(void *)(new_meta->data + (size_t)(dst - 1u) * 16u + 12u) = dst;
            }

            if (new_k_kind == KEEL_LIST_ELEM_I64) {
                ((KeelObjI64Array *)new_keys)->items[dst] = ((const KeelObjI64Array *)t->keys)->items[cur];
            } else {
                KeelVal kv = keel_table_key_get(t, cur);
                ((KeelObjValArray *)new_keys)->items[dst] = kv;
                if (k_wb) keel_gc_write_barrier(rt, new_keys, kv);
            }
            if (is_map) {
                if (new_v_kind == KEEL_LIST_ELEM_I64) {
                    ((KeelObjI64Array *)new_items)->items[dst] = ((const KeelObjI64Array *)t->items)->items[cur];
                } else {
                    KeelVal vv = keel_table_item_get(t, cur);
                    ((KeelObjValArray *)new_items)->items[dst] = vv;
                    if (v_wb) keel_gc_write_barrier(rt, new_items, vv);
                }
            }
            dst++;
        }
    }

    t->key_kind = new_k_kind;
    t->item_kind = is_map ? new_v_kind : KEEL_LIST_ELEM_VAL;
    t->bcap = new_bcap;
    t->bused = dst;
    t->ecap = new_ecap;
    t->eused = dst;
    t->free_head = KEEL_TABLE_EMPTY_IDX;
    t->ord_head = (dst > 0) ? 0u : KEEL_TABLE_EMPTY_IDX;
    t->ord_tail = (dst > 0) ? (dst - 1u) : KEEL_TABLE_EMPTY_IDX;
    t->len = dst;
    t->meta = new_meta;
    t->keys = new_keys;
    t->items = new_items;
    t->shared = 0;
    keel_gc_wb_obj(rt, &t->hdr, &new_meta->hdr);
    keel_gc_wb_obj(rt, &t->hdr, new_keys);
    if (new_items) keel_gc_wb_obj(rt, &t->hdr, new_items);
    keel_gc_root_pop(rt, mark);
}

static inline void table_place_entry(KeelRt *rt, KeelObjTable *t, uint32_t bidx, bool reusing_tomb,
                                     uint8_t tag, int64_t hash, KeelVal key, KeelVal item) {
    uint32_t slot;
    if (t->free_head != KEEL_TABLE_EMPTY_IDX) {
        slot = t->free_head;
        t->free_head = keel_table_ord_next_get(t, slot);
    } else {
        slot = t->eused++;
    }

    keel_table_ctrls(t)[bidx] = tag;
    keel_table_bslots(t)[bidx] = slot;
    keel_table_hash_set(t, slot, hash);

    if (t->key_kind == KEEL_LIST_ELEM_I64) {
        ((KeelObjI64Array *)t->keys)->items[slot] = key.payload;
    } else {
        KeelObjValArray *ka = (KeelObjValArray *)t->keys;
        ka->items[slot] = key;
        keel_gc_write_barrier(rt, &ka->hdr, key);
    }
    if (t->is_map) {
        if (t->item_kind == KEEL_LIST_ELEM_I64) {
            ((KeelObjI64Array *)t->items)->items[slot] = item.payload;
        } else {
            KeelObjValArray *va = (KeelObjValArray *)t->items;
            va->items[slot] = item;
            keel_gc_write_barrier(rt, &va->hdr, item);
        }
    }

    uint32_t old_tail = t->ord_tail;
    keel_table_ord_prev_set(t, slot, old_tail);
    keel_table_ord_next_set(t, slot, KEEL_TABLE_EMPTY_IDX);
    if (old_tail != KEEL_TABLE_EMPTY_IDX) {
        keel_table_ord_next_set(t, old_tail, slot);
    } else {
        t->ord_head = slot;
    }
    t->ord_tail = slot;
    t->len++;
    if (!reusing_tomb) {
        t->bused++;
    }
}

void keel_table_set_item_rooted(KeelRt *rt, size_t table_root, uint32_t slot, size_t val_root) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    KeelVal nv = rt->temp_roots[val_root];
    if (t->item_kind == KEEL_LIST_ELEM_I64) {
        if (nv.tag == KEEL_VAL_INT) {
            if (t->shared & KEEL_TABLE_SHARED_ITEMS) {
                t = keel_table_detach_parts(rt, t, KEEL_TABLE_SHARED_ITEMS);
                nv = rt->temp_roots[val_root];
            }
            ((KeelObjI64Array *)t->items)->items[slot] = nv.payload;
            return;
        }
        table_widen_items_rooted(rt, table_root);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
        nv = rt->temp_roots[val_root];
    } else if (t->shared & KEEL_TABLE_SHARED_ITEMS) {
        t = keel_table_detach_parts(rt, t, KEEL_TABLE_SHARED_ITEMS);
        nv = rt->temp_roots[val_root];
    }
    KeelObjValArray *va = (KeelObjValArray *)t->items;
    va->items[slot] = nv;
    keel_gc_write_barrier(rt, &va->hdr, nv);
}

void keel_table_insert_new_rooted(KeelRt *rt, size_t table_root, int64_t hash,
                                  size_t key_root, size_t item_root, uint32_t hint_bidx) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    KeelVal key = rt->temp_roots[key_root];
    KeelVal item = rt->temp_roots[item_root];
    uint32_t bidx = hint_bidx;
    bool reusing_tomb = false;

    if (t->bcap == 0) {
        uint8_t kk = (key.tag == KEEL_VAL_INT) ? KEEL_LIST_ELEM_I64 : KEEL_LIST_ELEM_VAL;
        uint8_t vk = (t->is_map && item.tag == KEEL_VAL_INT) ? KEEL_LIST_ELEM_I64 : KEEL_LIST_ELEM_VAL;
        table_grow_rooted(rt, table_root, 8u, 6u, kk, vk);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
        bidx = KEEL_TABLE_EMPTY_IDX;
    } else {
        uint8_t *ctrls = keel_table_ctrls(t);
        bool hint_tomb = (bidx != KEEL_TABLE_EMPTY_IDX && bidx < t->bcap && ctrls[bidx] == KEEL_TABLE_CTRL_TOMB);
        bool need_b = !hint_tomb && ((uint64_t)(t->bused + 1u) * 4u > (uint64_t)t->bcap * 3u);
        bool need_e = (t->free_head == KEEL_TABLE_EMPTY_IDX && t->eused >= t->ecap);
        bool need_widen_k = (t->key_kind == KEEL_LIST_ELEM_I64 && key.tag != KEEL_VAL_INT);
        bool need_widen_v = (t->is_map && t->item_kind == KEEL_LIST_ELEM_I64 && item.tag != KEEL_VAL_INT);

        if (need_e) {
            uint32_t new_bcap = need_b
                                    ? (((uint64_t)t->len * 8u >= (uint64_t)t->bcap * 5u) ? (t->bcap * 2u) : t->bcap)
                                    : t->bcap;
            uint32_t new_ecap = (t->ecap < 16u) ? 16u : (t->ecap * 2u);
            uint8_t kk = need_widen_k ? KEEL_LIST_ELEM_VAL : t->key_kind;
            uint8_t vk = need_widen_v ? KEEL_LIST_ELEM_VAL : t->item_kind;
            table_grow_rooted(rt, table_root, new_bcap, new_ecap, kk, vk);
            t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
            bidx = KEEL_TABLE_EMPTY_IDX;
        } else {
            if (need_widen_k) {
                table_widen_keys_rooted(rt, table_root);
                t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
            }
            if (need_widen_v) {
                table_widen_items_rooted(rt, table_root);
                t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
            }
            if (need_b) {
                uint32_t new_bcap = ((uint64_t)t->len * 8u >= (uint64_t)t->bcap * 5u)
                                        ? (t->bcap * 2u)
                                        : t->bcap;
                table_rehash_buckets_only_rooted(rt, table_root, new_bcap);
                t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
                bidx = KEEL_TABLE_EMPTY_IDX;
            }
            uint8_t need_detach = (uint8_t)(t->shared & KEEL_TABLE_SHARED_ALL);
            if (need_detach) {
                t = keel_table_detach_parts(rt, t, need_detach);
            }
        }
    }

    uint64_t mixed = keel_table_mix_hash(hash);
    uint8_t tag = keel_table_ctrl_tag(mixed);
    uint8_t *ctrls = keel_table_ctrls(t);

    if (bidx == KEEL_TABLE_EMPTY_IDX) {
        uint32_t mask = t->bcap - 1u;
        uint32_t b = (uint32_t)(mixed & (uint64_t)mask);
        while ((ctrls[b] & KEEL_TABLE_CTRL_FULL) != 0) {
            b = (b + 1u) & mask;
        }
        reusing_tomb = (ctrls[b] == KEEL_TABLE_CTRL_TOMB);
        bidx = b;
    } else {
        reusing_tomb = (ctrls[bidx] == KEEL_TABLE_CTRL_TOMB);
    }

    table_place_entry(rt, t, bidx, reusing_tomb, tag, hash,
                      rt->temp_roots[key_root], rt->temp_roots[item_root]);
}

void keel_table_share(KeelRt *rt, KeelObjTable *dst, KeelObjTable *src) {
    dst->key_kind = src->key_kind;
    dst->item_kind = src->item_kind;
    dst->bcap = src->bcap;
    dst->bused = src->bused;
    dst->ecap = src->ecap;
    dst->eused = src->eused;
    dst->free_head = src->free_head;
    dst->ord_head = src->ord_head;
    dst->ord_tail = src->ord_tail;
    dst->len = src->len;
    dst->meta = src->meta;
    dst->keys = src->keys;
    dst->items = src->items;
    if (src->meta) keel_gc_wb_obj(rt, &dst->hdr, &src->meta->hdr);
    if (src->keys) keel_gc_wb_obj(rt, &dst->hdr, src->keys);
    if (src->items) keel_gc_wb_obj(rt, &dst->hdr, src->items);
}

static KeelObjHdr *clone_array_rooted(KeelRt *rt, size_t table_root, bool is_items, uint8_t kind) {
    KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    KeelObjHdr *src = is_items ? t->items : t->keys;
    if (!src) return NULL;
    uint32_t ecap = t->ecap;
    if (kind == KEEL_LIST_ELEM_I64) {
        KeelObjI64Array *dst = keel_alloc_i64_array(rt, ecap);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
        src = is_items ? t->items : t->keys;
        if (t->eused > 0) {
            memcpy(dst->items, ((const KeelObjI64Array *)src)->items, (size_t)t->eused * sizeof(int64_t));
        }
        return &dst->hdr;
    }
    KeelObjValArray *dst = keel_alloc_val_array(rt, ecap);
    t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[table_root]);
    src = is_items ? t->items : t->keys;
    if (t->eused > 0) {
        memcpy(dst->items, ((const KeelObjValArray *)src)->items, (size_t)t->eused * sizeof(KeelVal));
        if (keel_gc_owner_needs_wb(rt, &dst->hdr)) {
            for (uint32_t i = 0; i < t->eused; i++) {
                keel_gc_write_barrier(rt, &dst->hdr, dst->items[i]);
                if (!keel_gc_owner_needs_wb(rt, &dst->hdr)) break;
            }
        }
    }
    return &dst->hdr;
}

/* Clone only the requested shared backing arrays (`META`, `KEYS`, `ITEMS`).
 * Existing-key value overwrites only detach `ITEMS`, leaving `META` and `KEYS` shared. */
KeelObjTable *keel_table_detach_parts(KeelRt *rt, KeelObjTable *t, uint8_t parts) {
    uint8_t todo = (uint8_t)(t->shared & parts);
    if (!todo) return t;
    if (!t->meta || t->bcap == 0) {
        t->shared &= (uint8_t)~parts;
        return t;
    }
    size_t mark = rt->temp_root_count;
    size_t r_table = keel_gc_root_push(rt, keel_val_obj(&t->hdr));

    if (todo & KEEL_TABLE_SHARED_META) {
        size_t meta_bytes = t->meta->byte_len;
        KeelObjRawBuf *new_meta = keel_alloc_raw_buf(rt, meta_bytes);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_table]);
        memcpy(new_meta->data, t->meta->data, meta_bytes);
        t->meta = new_meta;
        t->shared &= (uint8_t)~KEEL_TABLE_SHARED_META;
        keel_gc_wb_obj(rt, &t->hdr, &new_meta->hdr);
    }
    if (todo & KEEL_TABLE_SHARED_KEYS) {
        KeelObjHdr *nk = clone_array_rooted(rt, r_table, false, t->key_kind);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_table]);
        t->keys = nk;
        t->shared &= (uint8_t)~KEEL_TABLE_SHARED_KEYS;
        if (nk) keel_gc_wb_obj(rt, &t->hdr, nk);
    }
    if ((todo & KEEL_TABLE_SHARED_ITEMS) && t->is_map) {
        KeelObjHdr *nv = clone_array_rooted(rt, r_table, true, t->item_kind);
        t = (KeelObjTable *)keel_val_as_obj(rt->temp_roots[r_table]);
        t->items = nv;
        t->shared &= (uint8_t)~KEEL_TABLE_SHARED_ITEMS;
        if (nv) keel_gc_wb_obj(rt, &t->hdr, nv);
    } else if (todo & KEEL_TABLE_SHARED_ITEMS) {
        t->shared &= (uint8_t)~KEEL_TABLE_SHARED_ITEMS;
    }

    keel_gc_root_pop(rt, mark);
    return t;
}

void keel_table_remove_entry(KeelObjTable *t, uint32_t bidx, uint32_t slot) {
    uint32_t prev = keel_table_ord_prev_get(t, slot);
    uint32_t next = keel_table_ord_next_get(t, slot);
    if (prev != KEEL_TABLE_EMPTY_IDX) {
        keel_table_ord_next_set(t, prev, next);
    } else {
        t->ord_head = next;
    }
    if (next != KEEL_TABLE_EMPTY_IDX) {
        keel_table_ord_prev_set(t, next, prev);
    } else {
        t->ord_tail = prev;
    }

    /* Push removed slot onto intrusive free list */
    keel_table_ord_prev_set(t, slot, KEEL_TABLE_EMPTY_IDX);
    keel_table_ord_next_set(t, slot, t->free_head);
    t->free_head = slot;

    /* Clear dead references so GC does not retain removed keys/values */
    if (t->key_kind == KEEL_LIST_ELEM_VAL) {
        ((KeelObjValArray *)t->keys)->items[slot] = keel_val_unit();
    } else {
        ((KeelObjI64Array *)t->keys)->items[slot] = 0;
    }
    if (t->is_map) {
        if (t->item_kind == KEEL_LIST_ELEM_VAL) {
            ((KeelObjValArray *)t->items)->items[slot] = keel_val_unit();
        } else {
            ((KeelObjI64Array *)t->items)->items[slot] = 0;
        }
    }

    uint8_t *ctrls = keel_table_ctrls(t);
    uint32_t mask = t->bcap - 1u;
    if (ctrls[(bidx + 1u) & mask] == KEEL_TABLE_CTRL_EMPTY) {
        ctrls[bidx] = KEEL_TABLE_CTRL_EMPTY;
        t->bused--;
        uint32_t back = (bidx - 1u) & mask;
        while (ctrls[back] == KEEL_TABLE_CTRL_TOMB) {
            ctrls[back] = KEEL_TABLE_CTRL_EMPTY;
            t->bused--;
            back = (back - 1u) & mask;
        }
    } else {
        ctrls[bidx] = KEEL_TABLE_CTRL_TOMB;
    }
    t->len--;
}

int32_t keel_table_collection_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                                 const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc,
                                 KeelObjTable *t, bool *handled) {
    char c0 = op[0];
    if (c0 == 'e' && argc == 1 && t->is_map && strcmp(op, "entries") == 0) {
        *handled = true;
        size_t n = t->len;
        if (n == 0) {
            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_list(rt, 0)->hdr);
            return KEEL_OK;
        }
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
                va->hdr.reserved = rt->worker_id;
                va->hdr.reserved2 = 0;
                va->hdr.obj_size = vsz;
                va->hdr.gc_next = NULL;
                va->cap = n;
                KeelObjList *lst = (KeelObjList *)(cur + vsz);
                lst->hdr.kind = KEEL_OBJ_LIST;
                lst->hdr.flags = 0;
                lst->hdr.reserved = rt->worker_id;
                lst->hdr.reserved2 = 0;
                lst->hdr.obj_size = lsz;
                lst->hdr.gc_next = NULL;
                lst->len = n;
                lst->arr = &va->hdr;
                lst->elem_kind = KEEL_LIST_ELEM_VAL;
                uint8_t *tcur = cur + vsz + lsz;
                uint32_t slot = t->ord_head;
                size_t idx = 0;
                while (slot != KEEL_TABLE_EMPTY_IDX && idx < n) {
                    KeelObjTuple *tup = (KeelObjTuple *)tcur;
                    tcur += tsz;
                    tup->hdr.kind = KEEL_OBJ_TUPLE;
                    tup->hdr.flags = 0;
                    tup->hdr.reserved = rt->worker_id;
                    tup->hdr.reserved2 = 0;
                    tup->hdr.obj_size = tsz;
                    tup->hdr.gc_next = NULL;
                    tup->len = 2;
                    tup->items[0] = keel_table_key_get(t, slot);
                    tup->items[1] = keel_table_item_get(t, slot);
                    va->items[idx++] = keel_val_obj(&tup->hdr);
                    slot = keel_table_ord_next_get(t, slot);
                }
                if (slot == KEEL_TABLE_EMPTY_IDX && idx == n) {
                    frame->hdr.slots[dst] = keel_val_obj(&lst->hdr);
                    return KEEL_OK;
                }
                rt->hdr.nursery_cur = cur;
            }
        }
        bool frozen = false;
        size_t mark = rt->temp_root_count;
        KeelObjList *lst = keel_alloc_list(rt, n);
        size_t r_list = keel_gc_root_push(rt, keel_val_obj(&lst->hdr));
        t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen));
        uint32_t slot = t->ord_head;
        size_t idx = 0;
        while (slot != KEEL_TABLE_EMPTY_IDX) {
            KeelObjTuple *tup = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, tsz);
            t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen));
            KeelVal k = keel_table_key_get(t, slot);
            KeelVal v = keel_table_item_get(t, slot);
            tup->len = 2;
            tup->items[0] = k;
            tup->items[1] = v;
            keel_gc_write_barrier(rt, &tup->hdr, k);
            keel_gc_write_barrier(rt, &tup->hdr, v);
            slot = keel_table_ord_next_get(t, slot);
            lst = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_list]);
            KeelObjValArray *va = (KeelObjValArray *)lst->arr;
            va->items[idx++] = keel_val_obj(&tup->hdr);
            keel_gc_wb_obj(rt, &va->hdr, &tup->hdr);
        }
        lst = (KeelObjList *)keel_val_as_obj(rt->temp_roots[r_list]);
        lst->len = idx;
        frame->hdr.slots[dst] = rt->temp_roots[r_list];
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }

    if (c0 == 's' && argc == 1 && strcmp(op, "snapshot") == 0) {
        *handled = true;
        bool frozen = false;
        KeelObjTable *copy = keel_alloc_table(rt, t->is_map != 0);
        t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(frame->hdr.slots[args[0]], &frozen));
        if (t->len) {
            keel_table_share(rt, copy, t);
            uint8_t sflags = (uint8_t)(KEEL_TABLE_SHARED_META | KEEL_TABLE_SHARED_KEYS |
                                       (t->is_map ? KEEL_TABLE_SHARED_ITEMS : 0u));
            t->shared |= sflags;
            copy->shared = sflags;
        }
        frame->hdr.slots[dst] = keel_val_obj(&copy->hdr);
        return KEEL_OK;
    }

    int op_kind = -1;
    if (argc >= 2) {
        if (c0 == 'g' && strcmp(op, "get") == 0) op_kind = 0;
        else if (c0 == 'c' && strcmp(op, "contains") == 0) op_kind = 1;
        else if (c0 == 'i' && strcmp(op, "insert") == 0) op_kind = 2;
        else if (c0 == 'r' && strcmp(op, "remove") == 0) op_kind = 3;
    }
    if (op_kind < 0) {
        *handled = false;
        return KEEL_OK;
    }
    *handled = true;

    KeelVal key = frame->hdr.slots[args[1]];
    int64_t h = 0;
    if (try_hash_key_fast(key, &h)) {
        uint32_t found_bidx = KEEL_TABLE_EMPTY_IDX;
        uint32_t found_slot = KEEL_TABLE_EMPTY_IDX;
        uint32_t ins_bidx = KEEL_TABLE_EMPTY_IDX;
        int r = keel_table_find_sync(rt, t, h, key, &found_bidx, &found_slot, op_kind == 2 ? &ins_bidx : NULL);
        if (r >= 0) {
            if (op_kind == 1) { /* contains */
                frame->hdr.slots[dst] = keel_val_bool(r > 0);
                return KEEL_OK;
            }
            if (op_kind == 0) { /* get */
                if (r == 0) {
                    frame->hdr.slots[dst] = table_alloc_opt_none(rt);
                } else {
                    KeelVal *out = &frame->hdr.slots[dst];
                    *out = table_alloc_opt_some(rt, out, keel_table_item_get(t, found_slot));
                }
                return KEEL_OK;
            }
            if (op_kind == 2) { /* insert */
                if (!t->is_map) {
                    bool fresh = (r == 0);
                    if (fresh) {
                        bool fast_ok = false;
                        if (t->bcap > 0 && !t->shared && ins_bidx != KEEL_TABLE_EMPTY_IDX &&
                            (t->free_head != KEEL_TABLE_EMPTY_IDX || t->eused < t->ecap) &&
                            (t->key_kind != KEEL_LIST_ELEM_I64 || key.tag == KEEL_VAL_INT)) {
                            uint8_t *ctrls = keel_table_ctrls(t);
                            bool reusing_tomb = (ctrls[ins_bidx] == KEEL_TABLE_CTRL_TOMB);
                            if (reusing_tomb || (uint64_t)(t->bused + 1u) * 4u <= (uint64_t)t->bcap * 3u) {
                                uint8_t tag = keel_table_ctrl_tag(keel_table_mix_hash(h));
                                table_place_entry(rt, t, ins_bidx, reusing_tomb, tag, h, key, keel_val_unit());
                                fast_ok = true;
                            }
                        }
                        if (!fast_ok) {
                            size_t mark = rt->temp_root_count;
                            size_t r_t = keel_gc_root_push(rt, keel_val_obj(&t->hdr));
                            size_t r_k = keel_gc_root_push(rt, key);
                            size_t r_u = keel_gc_root_push(rt, keel_val_unit());
                            keel_table_insert_new_rooted(rt, r_t, h, r_k, r_u, ins_bidx);
                            keel_gc_root_pop(rt, mark);
                        }
                        keel_bump_mut_version(frame->hdr.slots[args[0]]);
                    }
                    frame->hdr.slots[dst] = keel_val_bool(fresh);
                    return KEEL_OK;
                } else {
                    KeelVal new_val = (argc >= 3) ? frame->hdr.slots[args[2]] : keel_val_unit();
                    if (r > 0) {
                        /* Existing-key overwrite: only ITEMS array mutates; META & KEYS stay shared! */
                        KeelVal old = keel_table_item_get(t, found_slot);
                        if (!t->shared && (t->item_kind != KEEL_LIST_ELEM_I64 || new_val.tag == KEEL_VAL_INT)) {
                            if (t->item_kind == KEEL_LIST_ELEM_I64) {
                                ((KeelObjI64Array *)t->items)->items[found_slot] = new_val.payload;
                            } else {
                                KeelObjValArray *va = (KeelObjValArray *)t->items;
                                va->items[found_slot] = new_val;
                                keel_gc_write_barrier(rt, &va->hdr, new_val);
                            }
                        } else {
                            size_t mark = rt->temp_root_count;
                            size_t r_t = keel_gc_root_push(rt, keel_val_obj(&t->hdr));
                            size_t r_v = keel_gc_root_push(rt, new_val);
                            size_t r_old = keel_gc_root_push(rt, old);
                            keel_table_set_item_rooted(rt, r_t, found_slot, r_v);
                            old = rt->temp_roots[r_old];
                            keel_gc_root_pop(rt, mark);
                        }
                        keel_bump_mut_version(frame->hdr.slots[args[0]]);
                        KeelVal *out = &frame->hdr.slots[dst];
                        *out = table_alloc_opt_some(rt, out, old);
                        return KEEL_OK;
                    }
                    bool fast_ok = false;
                    if (t->bcap > 0 && !t->shared && ins_bidx != KEEL_TABLE_EMPTY_IDX &&
                        (t->free_head != KEEL_TABLE_EMPTY_IDX || t->eused < t->ecap) &&
                        (t->key_kind != KEEL_LIST_ELEM_I64 || key.tag == KEEL_VAL_INT) &&
                        (t->item_kind != KEEL_LIST_ELEM_I64 || new_val.tag == KEEL_VAL_INT)) {
                        uint8_t *ctrls = keel_table_ctrls(t);
                        bool reusing_tomb = (ctrls[ins_bidx] == KEEL_TABLE_CTRL_TOMB);
                        if (reusing_tomb || (uint64_t)(t->bused + 1u) * 4u <= (uint64_t)t->bcap * 3u) {
                            uint8_t tag = keel_table_ctrl_tag(keel_table_mix_hash(h));
                            table_place_entry(rt, t, ins_bidx, reusing_tomb, tag, h, key, new_val);
                            fast_ok = true;
                        }
                    }
                    if (!fast_ok) {
                        size_t mark = rt->temp_root_count;
                        size_t r_t = keel_gc_root_push(rt, keel_val_obj(&t->hdr));
                        size_t r_k = keel_gc_root_push(rt, key);
                        size_t r_v = keel_gc_root_push(rt, new_val);
                        keel_table_insert_new_rooted(rt, r_t, h, r_k, r_v, ins_bidx);
                        keel_gc_root_pop(rt, mark);
                    }
                    keel_bump_mut_version(frame->hdr.slots[args[0]]);
                    frame->hdr.slots[dst] = table_alloc_opt_none(rt);
                    return KEEL_OK;
                }
            }
            /* op_kind == 3: remove */
            bool is_map = (t->is_map != 0);
            if (r == 0) {
                frame->hdr.slots[dst] = is_map
                    ? table_alloc_opt_none(rt)
                    : keel_val_bool(false);
                return KEEL_OK;
            }
            if (t->shared) {
                t = keel_table_detach_parts(rt, t, KEEL_TABLE_SHARED_ALL);
            }
            KeelVal old_item = is_map ? keel_table_item_get(t, found_slot) : keel_val_unit();
            keel_table_remove_entry(t, found_bidx, found_slot);
            keel_bump_mut_version(frame->hdr.slots[args[0]]);
            if (!is_map) {
                frame->hdr.slots[dst] = keel_val_bool(true);
            } else {
                KeelVal *out = &frame->hdr.slots[dst];
                *out = table_alloc_opt_some(rt, out, old_item);
            }
            return KEEL_OK;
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

/* ============================================================================
 * Portable FNV-1a 64-bit Hashing & Structural/Key Equality (Sync Fast Paths)
 * ============================================================================ */

int64_t keel_fnv_byte(int64_t h, uint8_t b) {
    return fnv_byte_inline(h, b);
}

int64_t keel_fnv_word(int64_t h, int64_t n) {
    return fnv_word_inline(h, n);
}

int64_t keel_fnv_write_int(int64_t h, int64_t n) {
    return fnv_write_int_inline(h, n);
}

int64_t keel_fnv_write_bytes(int64_t h, uint8_t tag, const uint8_t *data, size_t len) {
    return fnv_write_bytes_inline(h, tag, data, len);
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
            if (t->meta) {
                for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
                    int64_t kh = keel_table_canonical_key_hash(t, cur);
                    if (!t->is_map) {
                        sum += (uint64_t)kh;
                    } else {
                        int64_t eh = 0;
                        if (!keel_try_hash_sync(fnv_word_inline(KEEL_FNV_OFFSET, kh),
                                                keel_table_item_get(t, cur), &eh, depth + 1)) {
                            return false;
                        }
                        sum += (uint64_t)eh;
                    }
                }
            }
            int64_t acc = fnv_word_inline(fnv_byte_inline(h, t->is_map ? 0x16 : 0x15), (int64_t)t->len);
            *out_h = fnv_word_inline(acc, (int64_t)sum);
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
            if (!ta->meta || !tb->meta) return 0;
            const uint8_t *ctrls_b = keel_table_ctrls(tb);
            const uint32_t *bslots_b = keel_table_bslots(tb);
            uint32_t mask_b = tb->bcap - 1u;
            for (uint32_t cur = ta->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(ta, cur)) {
                int64_t kh = keel_table_hash_get(ta, cur);
                KeelVal ka = keel_table_key_get(ta, cur);
                uint64_t mixed = keel_table_mix_hash(kh);
                uint8_t tag = keel_table_ctrl_tag(mixed);
                uint32_t b = (uint32_t)(mixed & (uint64_t)mask_b);
                uint32_t found = KEEL_TABLE_EMPTY_IDX;
                for (;;) {
                    uint8_t c = ctrls_b[b];
                    if (c == KEEL_TABLE_CTRL_EMPTY) break;
                    if (c == tag) {
                        uint32_t sb = bslots_b[b];
                        if (keel_table_hash_get(tb, sb) == kh) {
                            int kr = keel_try_equal_sync(rt, true, keel_table_key_get(tb, sb), ka, depth + 1);
                            if (kr < 0) return -1;
                            if (kr > 0) {
                                found = sb;
                                break;
                            }
                        }
                    }
                    b = (b + 1u) & mask_b;
                }
                if (found == KEEL_TABLE_EMPTY_IDX) return 0;
                if (ta->is_map) {
                    int vr = keel_try_equal_sync(rt, key_mode, keel_table_item_get(ta, cur),
                                                 keel_table_item_get(tb, found), depth + 1);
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
