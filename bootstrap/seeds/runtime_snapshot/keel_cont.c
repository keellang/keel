#include "keel_rt_internal.h"

/* ============================================================================
 * Continuation Starters
 * ============================================================================ */

int32_t keel_start_cont_hash(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                             int32_t span_id, size_t val_root, int64_t init_h,
                             size_t out_hs_root, bool has_out_hs) {
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_HASH, 6, caller->depth, span_id);
    /* The HashState this continuation may allocate is released when it pops. */
    keel_stack_arena_mark_frame(rt, cf, rt->stack_arena_used);
    cf->hdr.slots[0] = rt->temp_roots[val_root];
    cf->hdr.slots[1] = keel_val_int(init_h);
    cf->hdr.slots[5] = has_out_hs ? rt->temp_roots[out_hs_root] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = 0;
    cf->cont_aux1 = has_out_hs ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_equal(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                              int32_t span_id, bool key_mode, bool negate,
                              size_t a_root, size_t b_root) {
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_EQUAL, 6, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[a_root];
    cf->hdr.slots[1] = rt->temp_roots[b_root];
    cf->hdr.slots[3] = keel_val_bool(true);
    cf->cont_state = 0;
    cf->cont_aux0 = key_mode ? 1 : 0;
    cf->cont_aux1 = negate ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_table_op(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                 int32_t span_id, const char *op,
                                 size_t recv_root, size_t key_root, size_t val_root, bool has_val) {
    /* slots: [0]=recv, [1]=key, [2]=val, [3]=hash_val, [4]=cur_entry, [5]=eq_res */
    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_TABLE_OP, 6, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[recv_root];
    cf->hdr.slots[1] = rt->temp_roots[key_root];
    cf->hdr.slots[2] = has_val ? rt->temp_roots[val_root] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = has_val ? 1 : 0;
    cf->cont_op = op;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_list_iter(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                  int32_t span_id, bool collect_map,
                                  size_t recv_root, size_t cb_root) {
    /* slots: [0]=recv, [1]=cb, [2]=mapped_list, [3]=cb_result */
    size_t mark = rt->temp_root_count;
    size_t r_mapped = 0;
    if (collect_map) {
        bool frozen = false;
        KeelObjList *l = (KeelObjList *)keel_val_as_obj(keel_unwrap_contents(rt->temp_roots[recv_root], &frozen));
        KeelObjList *ml = keel_alloc_list(rt, l ? l->len : 0);
        r_mapped = keel_gc_root_push(rt, keel_val_obj(&ml->hdr));
    }
    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_LIST_ITER, 4, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[recv_root];
    cf->hdr.slots[1] = rt->temp_roots[cb_root];
    cf->hdr.slots[2] = collect_map ? rt->temp_roots[r_mapped] : keel_val_unit();
    cf->cont_state = 0;
    cf->cont_aux0 = collect_map ? 1 : 0;
    cf->cont_aux1 = 0; /* current index */
    cf->cont_i64 = 0;  /* saved version */
    keel_gc_root_pop(rt, mark);
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

static int32_t push_par_reduce_node(KeelRt *rt, KeelFrame *caller, int32_t resume_dst, int32_t next_pc,
                                    int32_t span_id, size_t list_root, size_t cb_root,
                                    int32_t start, int32_t count, bool wrap_some) {
    /* slots: [0]=list, [1]=cb, [2]=left_val, [3]=right_val, [4]=combined_val */
    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_PAR_REDUCE, 5, caller->depth, span_id);
    cf->hdr.slots[0] = rt->temp_roots[list_root];
    cf->hdr.slots[1] = rt->temp_roots[cb_root];
    cf->cont_state = 0;
    cf->cont_aux0 = start;
    cf->cont_aux1 = count;
    cf->cont_i64 = wrap_some ? 1 : 0;
    if (span_id >= 0) caller->last_span = span_id;
    if (next_pc >= 0) caller->hdr.pc = next_pc;
    caller->resume_dst = resume_dst;
    keel_task_push_frame(rt->current_task, cf);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_start_cont_par_reduce(KeelRt *rt, KeelFrame *caller, int32_t dst, int32_t next_pc,
                                   int32_t span_id, size_t list_root, size_t cb_root) {
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(rt->temp_roots[list_root]);
    if (!l || l->hdr.kind != KEEL_OBJ_LIST) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Par_reduce", span_id);
    }
    if (l->len == 0) {
        caller->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        return KEEL_OK;
    }
    if (l->len == 1) {
        size_t mark = rt->temp_root_count;
        size_t r_el = keel_gc_root_push(rt, keel_list_get(l, 0));
        KeelObjVariant *sv = keel_alloc_variant1(rt, "Option", "Some", r_el);
        caller->hdr.slots[dst] = keel_val_obj(&sv->hdr);
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }
    return push_par_reduce_node(rt, caller, dst, next_pc, span_id, list_root, cb_root,
                                0, (int32_t)l->len, true);
}

/* ============================================================================
 * Continuation Step Implementations
 * ============================================================================ */

static int32_t cont_finish_hash(KeelFrame *f, int64_t h) {
    if (f->cont_aux1) {
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(f->hdr.slots[5]);
        if (hs) hs->state = h;
        f->hdr.result = keel_val_unit();
    } else {
        f->hdr.result = keel_val_int(h);
    }
    return KEEL_STEP_DONE;
}

int32_t keel_cont_step_hash(KeelRt *rt, KeelFrame *f) {
    for (;;) {
        if (f->cont_state == 0) {
            KeelVal v = f->hdr.slots[0];
            int64_t h = f->hdr.slots[1].payload;
            int64_t sync_h = 0;
            if (keel_try_hash_sync(h, v, &sync_h, 0)) {
                return cont_finish_hash(f, sync_h);
            }
            KeelObjHdr *o = keel_val_as_obj(v);
            if (!o) return keel_raise_fatal_span_id(rt, "invalid verified IR: value has no inherent Hashable", f->last_span);

            if (o->kind == KEEL_OBJ_TUPLE || o->kind == KEEL_OBJ_LIST) {
                size_t len = (o->kind == KEEL_OBJ_TUPLE) ? ((KeelObjTuple *)o)->len : ((KeelObjList *)o)->len;
                uint8_t tag = (o->kind == KEEL_OBJ_TUPLE) ? 0x18 : 0x14;
                f->hdr.slots[1] = keel_val_int(keel_fnv_word(keel_fnv_byte(h, tag), (int64_t)len));
                f->hdr.slots[2] = keel_val_int(0);
                f->cont_state = 1;
                continue;
            }
            if (o->kind == KEEL_OBJ_VARIANT) {
                KeelObjVariant *va = (KeelObjVariant *)o;
                if (strcmp(va->owner, "Option") == 0) {
                    if (strcmp(va->tag, "None") == 0) return cont_finish_hash(f, keel_fnv_byte(h, 0x10));
                    f->hdr.slots[0] = va->items[0];
                    f->hdr.slots[1] = keel_val_int(keel_fnv_byte(h, 0x11));
                    continue;
                }
                if (strcmp(va->owner, "Result") == 0) {
                    uint8_t tb = strcmp(va->tag, "Ok") == 0 ? 0x12 : 0x13;
                    f->hdr.slots[0] = va->items[0];
                    f->hdr.slots[1] = keel_val_int(keel_fnv_byte(h, tb));
                    continue;
                }
            }
            if (o->kind == KEEL_OBJ_RECORD || o->kind == KEEL_OBJ_VARIANT) {
                const char *owner = (o->kind == KEEL_OBJ_RECORD)
                                        ? rt->mod->schemas[((KeelObjRecord *)o)->schema_id].name
                                        : ((KeelObjVariant *)o)->owner;
                char fn_stack[256];
                char *fn_name = keel_format_owner_method(owner, "hash", fn_stack, sizeof(fn_stack));
                int32_t fn_id = keel_find_fn_by_name(rt, fn_name);
                if (fn_id < 0) {
                    int32_t st = keel_raise_fatal_fmt2(rt, "unknown function ", fn_name, keel_get_span(rt, f->last_span));
                    if (fn_name != fn_stack) free(fn_name);
                    return st;
                }
                if (fn_name != fn_stack) free(fn_name);
                KeelObjHashState *hs = (KeelObjHashState *)keel_gc_alloc_scoped(
                    rt, KEEL_OBJ_HASH_STATE, sizeof(KeelObjHashState));
                hs->state = h;
                f->hdr.slots[4] = keel_val_obj(&hs->hdr);
                f->cont_state = 3;
                KeelVal call_args[2];
                call_args[0] = f->hdr.slots[0];
                call_args[1] = f->hdr.slots[4];
                return keel_push_llvm_call(rt, f, fn_id, call_args, 2, f->depth + 1, f->last_span, -1, -1);
            }
            if (o->kind == KEEL_OBJ_TABLE) {
                KeelObjTable *t = (KeelObjTable *)o;
                if (!t->is_map) {
                    uint64_t sum = 0;
                    if (t->meta) {
                        for (uint32_t cur = t->ord_head; cur != KEEL_TABLE_EMPTY_IDX; cur = keel_table_ord_next_get(t, cur)) {
                            sum += (uint64_t)keel_table_canonical_key_hash(t, cur);
                        }
                    }
                    int64_t acc = keel_fnv_word(keel_fnv_byte(h, 0x15), (int64_t)t->len);
                    return cont_finish_hash(f, keel_fnv_word(acc, (int64_t)sum));
                }
                f->hdr.slots[2] = keel_val_int(t->ord_head == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)t->ord_head);
                f->hdr.slots[3] = keel_val_int(0);
                f->cont_aux0 = 0;
                f->cont_state = 2;
                continue;
            }
            return keel_raise_fatal_span_id(rt, "invalid verified IR: value has no inherent Hashable", f->last_span);
        }

        if (f->cont_state == 1) {
            KeelObjHdr *o = keel_val_as_obj(f->hdr.slots[0]);
            size_t len = (o->kind == KEEL_OBJ_TUPLE) ? ((KeelObjTuple *)o)->len : ((KeelObjList *)o)->len;
            size_t idx = (size_t)f->hdr.slots[2].payload;
            if (idx >= len) {
                return cont_finish_hash(f, f->hdr.slots[1].payload);
            }
            KeelVal elem = (o->kind == KEEL_OBJ_TUPLE)
                               ? ((KeelObjTuple *)o)->items[idx]
                               : keel_list_get((KeelObjList *)o, idx);
            f->hdr.slots[2] = keel_val_int((int64_t)(idx + 1));
            int64_t h = f->hdr.slots[1].payload;
            int64_t next_h = 0;
            if (keel_try_hash_sync(h, elem, &next_h, 0)) {
                f->hdr.slots[1] = keel_val_int(next_h);
                continue;
            }
            size_t mark = rt->temp_root_count;
            size_t r_el = keel_gc_root_push(rt, elem);
            int32_t st = keel_start_cont_hash(rt, f, 1, -1, f->last_span, r_el, h, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 2) {
            if (f->cont_aux0 == 1) {
                uint64_t sum = (uint64_t)f->hdr.slots[3].payload + (uint64_t)f->hdr.slots[4].payload;
                f->hdr.slots[3] = keel_val_int((int64_t)sum);
                f->cont_aux0 = 0;
            }
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            int64_t cur_i = f->hdr.slots[2].payload;
            if (cur_i < 0) {
                int64_t acc = keel_fnv_word(keel_fnv_byte(f->hdr.slots[1].payload, 0x16), (int64_t)t->len);
                return cont_finish_hash(f, keel_fnv_word(acc, f->hdr.slots[3].payload));
            }
            uint32_t cur = (uint32_t)cur_i;
            uint32_t nxt = keel_table_ord_next_get(t, cur);
            f->hdr.slots[2] = keel_val_int(nxt == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)nxt);
            int64_t e0 = keel_fnv_word(KEEL_FNV_OFFSET, keel_table_canonical_key_hash(t, cur));
            KeelVal item = keel_table_item_get(t, cur);
            int64_t eh = 0;
            if (keel_try_hash_sync(e0, item, &eh, 0)) {
                uint64_t sum = (uint64_t)f->hdr.slots[3].payload + (uint64_t)eh;
                f->hdr.slots[3] = keel_val_int((int64_t)sum);
                continue;
            }
            f->cont_aux0 = 1;
            size_t mark = rt->temp_root_count;
            size_t r_it = keel_gc_root_push(rt, item);
            int32_t st = keel_start_cont_hash(rt, f, 4, -1, f->last_span, r_it, e0, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 3) {
            KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(f->hdr.slots[4]);
            return cont_finish_hash(f, hs ? hs->state : 0);
        }
        break;
    }
    return KEEL_STEP_DONE;
}

static int32_t cont_finish_eq(KeelFrame *f, bool eq) {
    bool res = f->cont_aux1 ? !eq : eq;
    f->hdr.result = keel_val_bool(res);
    return KEEL_STEP_DONE;
}

int32_t keel_cont_step_equal(KeelRt *rt, KeelFrame *f) {
    bool key_mode = (f->cont_aux0 != 0);
    for (;;) {
        if (f->cont_state == 0) {
            KeelVal a = f->hdr.slots[0];
            KeelVal b = f->hdr.slots[1];
            int sync = keel_try_equal_sync(rt, key_mode, a, b, 0);
            if (sync >= 0) return cont_finish_eq(f, sync != 0);

            KeelObjHdr *oa = keel_val_as_obj(a);
            KeelObjHdr *ob = keel_val_as_obj(b);
            if (!oa || !ob || oa->kind != ob->kind) return cont_finish_eq(f, false);

            if ((oa->kind == KEEL_OBJ_RECORD || oa->kind == KEEL_OBJ_VARIANT) && key_mode) {
                const char *na = (oa->kind == KEEL_OBJ_RECORD)
                                     ? rt->mod->schemas[((KeelObjRecord *)oa)->schema_id].name
                                     : ((KeelObjVariant *)oa)->owner;
                const char *nb = (ob->kind == KEEL_OBJ_RECORD)
                                     ? rt->mod->schemas[((KeelObjRecord *)ob)->schema_id].name
                                     : ((KeelObjVariant *)ob)->owner;
                if (strcmp(na, nb) != 0) return cont_finish_eq(f, false);
                if (strcmp(na, "Option") != 0 && strcmp(na, "Result") != 0) {
                    char fn_stack[256];
                    char *fn_name = keel_format_owner_method(na, "eq", fn_stack, sizeof(fn_stack));
                    int32_t fn_id = keel_find_fn_by_name(rt, fn_name);
                    if (fn_id < 0) {
                        int32_t st = keel_raise_fatal_fmt2(rt, "unknown function ", fn_name, keel_get_span(rt, f->last_span));
                        if (fn_name != fn_stack) free(fn_name);
                        return st;
                    }
                    if (fn_name != fn_stack) free(fn_name);
                    f->cont_state = 4;
                    KeelVal call_args[2] = { a, b };
                    return keel_push_llvm_call(rt, f, fn_id, call_args, 2, f->depth + 1, f->last_span, 3, -1);
                }
            }

            if (oa->kind == KEEL_OBJ_TUPLE || oa->kind == KEEL_OBJ_LIST ||
                oa->kind == KEEL_OBJ_RECORD || oa->kind == KEEL_OBJ_VARIANT) {
                size_t la = 0, lb = 0;
                if (oa->kind == KEEL_OBJ_TUPLE) { la = ((KeelObjTuple *)oa)->len; lb = ((KeelObjTuple *)ob)->len; }
                else if (oa->kind == KEEL_OBJ_LIST) { la = ((KeelObjList *)oa)->len; lb = ((KeelObjList *)ob)->len; }
                else if (oa->kind == KEEL_OBJ_RECORD) {
                    KeelObjRecord *ra = (KeelObjRecord *)oa, *rb = (KeelObjRecord *)ob;
                    if (strcmp(rt->mod->schemas[ra->schema_id].name, rt->mod->schemas[rb->schema_id].name) != 0)
                        return cont_finish_eq(f, false);
                    la = ra->len; lb = rb->len;
                } else {
                    KeelObjVariant *va = (KeelObjVariant *)oa, *vb = (KeelObjVariant *)ob;
                    if (strcmp(va->owner, vb->owner) != 0 || strcmp(va->tag, vb->tag) != 0)
                        return cont_finish_eq(f, false);
                    la = va->len; lb = vb->len;
                }
                if (la != lb) return cont_finish_eq(f, false);
                f->hdr.slots[2] = keel_val_int(0);
                f->hdr.slots[3] = keel_val_bool(true);
                f->cont_state = 1;
                continue;
            }

            if (oa->kind == KEEL_OBJ_TABLE) {
                KeelObjTable *ta = (KeelObjTable *)oa;
                KeelObjTable *tb = (KeelObjTable *)ob;
                if (ta->is_map != tb->is_map || ta->len != tb->len) return cont_finish_eq(f, false);
                if (ta->len == 0) return cont_finish_eq(f, true);
                f->hdr.slots[2] = keel_val_int(ta->ord_head == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)ta->ord_head);
                f->cont_state = 2;
                continue;
            }
            return cont_finish_eq(f, false);
        }

        if (f->cont_state == 1) {
            if (f->hdr.slots[3].payload == 0) return cont_finish_eq(f, false);
            KeelObjHdr *oa = keel_val_as_obj(f->hdr.slots[0]);
            KeelObjHdr *ob = keel_val_as_obj(f->hdr.slots[1]);
            size_t len = 0;
            if (oa->kind == KEEL_OBJ_TUPLE) len = ((KeelObjTuple *)oa)->len;
            else if (oa->kind == KEEL_OBJ_LIST) len = ((KeelObjList *)oa)->len;
            else if (oa->kind == KEEL_OBJ_RECORD) len = ((KeelObjRecord *)oa)->len;
            else len = ((KeelObjVariant *)oa)->len;

            size_t idx = (size_t)f->hdr.slots[2].payload;
            if (idx >= len) return cont_finish_eq(f, true);
            KeelVal ea, eb;
            if (oa->kind == KEEL_OBJ_TUPLE) { ea = ((KeelObjTuple *)oa)->items[idx]; eb = ((KeelObjTuple *)ob)->items[idx]; }
            else if (oa->kind == KEEL_OBJ_LIST) { ea = keel_list_get((KeelObjList *)oa, idx); eb = keel_list_get((KeelObjList *)ob, idx); }
            else if (oa->kind == KEEL_OBJ_RECORD) { ea = ((KeelObjRecord *)oa)->fields[idx]; eb = ((KeelObjRecord *)ob)->fields[idx]; }
            else { ea = ((KeelObjVariant *)oa)->items[idx]; eb = ((KeelObjVariant *)ob)->items[idx]; }

            f->hdr.slots[2] = keel_val_int((int64_t)(idx + 1));
            int r = keel_try_equal_sync(rt, key_mode, ea, eb, 0);
            if (r == 0) return cont_finish_eq(f, false);
            if (r > 0) continue;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, ea);
            size_t rb = keel_gc_root_push(rt, eb);
            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, key_mode, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 2) {
            int64_t cur_a_i = f->hdr.slots[2].payload;
            if (cur_a_i < 0) return cont_finish_eq(f, true);
            KeelObjTable *ta = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            KeelObjTable *tb = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[1]);
            if (tb->bcap == 0) return cont_finish_eq(f, false);
            int64_t h = keel_table_hash_get(ta, (uint32_t)cur_a_i);
            uint64_t mixed = keel_table_mix_hash(h);
            uint32_t start = (uint32_t)(mixed & (uint64_t)(tb->bcap - 1u));
            f->hdr.slots[4] = keel_val_int((int64_t)start);
            f->cont_state = 3;
            continue;
        }

        if (f->cont_state == 3) {
            KeelObjTable *ta = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            KeelObjTable *tb = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[1]);
            uint32_t cur_a = (uint32_t)f->hdr.slots[2].payload;
            uint32_t b_idx = (uint32_t)f->hdr.slots[4].payload;
            uint32_t mask_b = tb->bcap - 1u;
            int64_t h = keel_table_hash_get(ta, cur_a);
            uint8_t tag = keel_table_ctrl_tag(keel_table_mix_hash(h));
            const uint8_t *ctrls_b = keel_table_ctrls(tb);
            const uint32_t *bslots_b = keel_table_bslots(tb);

            for (;;) {
                uint8_t c = ctrls_b[b_idx];
                if (c == KEEL_TABLE_CTRL_EMPTY) {
                    return cont_finish_eq(f, false);
                }
                if (c == tag) {
                    uint32_t sb = bslots_b[b_idx];
                    if (keel_table_hash_get(tb, sb) == h) {
                        KeelVal kb = keel_table_key_get(tb, sb);
                        KeelVal ka = keel_table_key_get(ta, cur_a);
                        int kr = keel_try_equal_sync(rt, true, kb, ka, 0);
                        if (kr > 0) {
                            f->hdr.slots[4] = keel_val_int((int64_t)b_idx);
                            f->hdr.slots[3] = keel_val_bool(true);
                            f->cont_state = 5;
                            break;
                        }
                        if (kr < 0) {
                            f->hdr.slots[4] = keel_val_int((int64_t)b_idx);
                            f->cont_state = 5;
                            size_t mark = rt->temp_root_count;
                            size_t ra = keel_gc_root_push(rt, kb);
                            size_t rb = keel_gc_root_push(rt, ka);
                            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, true, false, ra, rb);
                            keel_gc_root_pop(rt, mark);
                            return st;
                        }
                    }
                }
                b_idx = (b_idx + 1u) & mask_b;
            }
            continue;
        }

        if (f->cont_state == 5) {
            KeelObjTable *ta = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            KeelObjTable *tb = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[1]);
            uint32_t cur_a = (uint32_t)f->hdr.slots[2].payload;
            uint32_t b_idx = (uint32_t)f->hdr.slots[4].payload;
            if (f->hdr.slots[3].payload == 0) {
                f->hdr.slots[4] = keel_val_int((int64_t)((b_idx + 1u) & (tb->bcap - 1u)));
                f->cont_state = 3;
                continue;
            }
            if (!ta->is_map) {
                uint32_t nxt = keel_table_ord_next_get(ta, cur_a);
                f->hdr.slots[2] = keel_val_int(nxt == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)nxt);
                f->cont_state = 2;
                continue;
            }
            uint32_t sb = keel_table_bslots(tb)[b_idx];
            KeelVal va = keel_table_item_get(ta, cur_a);
            KeelVal vb = keel_table_item_get(tb, sb);
            int vr = keel_try_equal_sync(rt, key_mode, va, vb, 0);
            if (vr == 0) return cont_finish_eq(f, false);
            if (vr > 0) {
                uint32_t nxt = keel_table_ord_next_get(ta, cur_a);
                f->hdr.slots[2] = keel_val_int(nxt == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)nxt);
                f->cont_state = 2;
                continue;
            }
            f->cont_state = 6;
            size_t mark = rt->temp_root_count;
            size_t ra = keel_gc_root_push(rt, va);
            size_t rb = keel_gc_root_push(rt, vb);
            int32_t st = keel_start_cont_equal(rt, f, 3, -1, f->last_span, key_mode, false, ra, rb);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 6) {
            if (f->hdr.slots[3].payload == 0) return cont_finish_eq(f, false);
            KeelObjTable *ta = (KeelObjTable *)keel_val_as_obj(f->hdr.slots[0]);
            uint32_t cur_a = (uint32_t)f->hdr.slots[2].payload;
            uint32_t nxt = keel_table_ord_next_get(ta, cur_a);
            f->hdr.slots[2] = keel_val_int(nxt == KEEL_TABLE_EMPTY_IDX ? -1 : (int64_t)nxt);
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 4) {
            if (f->hdr.slots[3].tag != KEEL_VAL_BOOL) {
                return keel_raise_fatal_span_id(rt, "invalid verified IR: Eq result", f->last_span);
            }
            return cont_finish_eq(f, f->hdr.slots[3].payload != 0);
        }
        break;
    }
    return KEEL_STEP_DONE;
}

int32_t keel_cont_step_table_op(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=recv, [1]=key, [2]=val, [3]=hash_int, [4]=cur_entry, [5]=eq_res */
    for (;;) {
        if (f->cont_state == 0) {
            int64_t h = 0;
            if (keel_try_hash_sync(KEEL_FNV_OFFSET, f->hdr.slots[1], &h, 0)) {
                f->hdr.slots[3] = keel_val_int(h);
                f->cont_state = 1;
                continue;
            }
            f->cont_state = 1;
            size_t mark = rt->temp_root_count;
            size_t rk = keel_gc_root_push(rt, f->hdr.slots[1]);
            int32_t st = keel_start_cont_hash(rt, f, 3, -1, f->last_span, rk, KEEL_FNV_OFFSET, 0, false);
            keel_gc_root_pop(rt, mark);
            return st;
        }

        if (f->cont_state == 1) {
            bool frozen = false;
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(f->hdr.slots[0], &frozen));
            if (!t || t->bcap == 0) {
                f->hdr.slots[4] = keel_val_int(-1);
                f->cont_i64 = -1;
                f->cont_state = 4;
                continue;
            }
            int64_t h = f->hdr.slots[3].payload;
            uint64_t mixed = keel_table_mix_hash(h);
            uint32_t start = (uint32_t)(mixed & (uint64_t)(t->bcap - 1u));
            f->hdr.slots[4] = keel_val_int((int64_t)start);
            f->cont_i64 = -1;
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 2) {
            bool frozen = false;
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(f->hdr.slots[0], &frozen));
            uint32_t bidx = (uint32_t)f->hdr.slots[4].payload;
            uint32_t mask = t->bcap - 1u;
            int64_t h = f->hdr.slots[3].payload;
            uint8_t tag = keel_table_ctrl_tag(keel_table_mix_hash(h));
            const uint8_t *ctrls = keel_table_ctrls(t);
            const uint32_t *bslots = keel_table_bslots(t);

            for (;;) {
                uint8_t c = ctrls[bidx];
                if (c == KEEL_TABLE_CTRL_EMPTY) {
                    f->hdr.slots[4] = keel_val_int(-1); /* Not found */
                    if (f->cont_i64 < 0) f->cont_i64 = (int64_t)bidx;
                    f->cont_state = 4;
                    break;
                }
                if (c == KEEL_TABLE_CTRL_TOMB) {
                    if (f->cont_i64 < 0) f->cont_i64 = (int64_t)bidx;
                } else if (c == tag) {
                    uint32_t slot = bslots[bidx];
                    if (keel_table_hash_get(t, slot) == h) {
                        KeelVal cur_key = keel_table_key_get(t, slot);
                        int eq = keel_try_equal_sync(rt, true, cur_key, f->hdr.slots[1], 0);
                        if (eq > 0) {
                            f->hdr.slots[4] = keel_val_int((int64_t)bidx); /* Found bidx in slot[4] */
                            f->cont_state = 4;
                            break;
                        }
                        if (eq < 0) {
                            f->hdr.slots[4] = keel_val_int((int64_t)bidx);
                            f->cont_state = 3;
                            size_t mark = rt->temp_root_count;
                            size_t ra = keel_gc_root_push(rt, cur_key);
                            size_t rb = keel_gc_root_push(rt, f->hdr.slots[1]);
                            int32_t st = keel_start_cont_equal(rt, f, 5, -1, f->last_span, true, false, ra, rb);
                            keel_gc_root_pop(rt, mark);
                            return st;
                        }
                    }
                }
                bidx = (bidx + 1u) & mask;
            }
            continue;
        }

        if (f->cont_state == 3) {
            if (f->hdr.slots[5].payload != 0) {
                f->cont_state = 4; /* Found bidx in slot[4] */
                continue;
            }
            bool frozen = false;
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(keel_unwrap_contents(f->hdr.slots[0], &frozen));
            uint32_t bidx = (uint32_t)f->hdr.slots[4].payload;
            f->hdr.slots[4] = keel_val_int((int64_t)((bidx + 1u) & (t->bcap - 1u)));
            f->cont_state = 2;
            continue;
        }

        if (f->cont_state == 4) {
            bool frozen = false;
            KeelVal recv = f->hdr.slots[0];
            KeelVal u = keel_unwrap_contents(recv, &frozen);
            KeelObjTable *t = (KeelObjTable *)keel_val_as_obj(u);
            int64_t found_i = f->hdr.slots[4].payload;
            bool has_found = (found_i >= 0);
            uint32_t found_bidx = has_found ? (uint32_t)found_i : KEEL_TABLE_EMPTY_IDX;
            uint32_t found_slot = has_found ? keel_table_bslots(t)[found_bidx] : KEEL_TABLE_EMPTY_IDX;
            uint32_t hint_bidx = (f->cont_i64 >= 0) ? (uint32_t)f->cont_i64 : KEEL_TABLE_EMPTY_IDX;
            int64_t h = f->hdr.slots[3].payload;
            const char *op = f->cont_op;
            bool mutated = false;

            if (strcmp(op, "contains") == 0) {
                f->hdr.result = keel_val_bool(has_found);
            } else if (strcmp(op, "get") == 0) {
                if (!has_found) {
                    f->hdr.result = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                } else {
                    size_t mark = rt->temp_root_count;
                    size_t r_it = keel_gc_root_push(rt, keel_table_item_get(t, found_slot));
                    f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_it)->hdr);
                    keel_gc_root_pop(rt, mark);
                }
            } else if (strcmp(op, "insert") == 0) {
                if (!t->is_map) {
                    bool fresh = !has_found;
                    if (fresh) {
                        size_t mark = rt->temp_root_count;
                        size_t r_t = keel_gc_root_push(rt, u);
                        size_t r_k = keel_gc_root_push(rt, f->hdr.slots[1]);
                        size_t r_u = keel_gc_root_push(rt, keel_val_unit());
                        keel_table_insert_new_rooted(rt, r_t, h, r_k, r_u, hint_bidx);
                        keel_gc_root_pop(rt, mark);
                        mutated = true;
                    }
                    f->hdr.result = keel_val_bool(fresh);
                } else {
                    size_t mark = rt->temp_root_count;
                    if (has_found) {
                        size_t r_t = keel_gc_root_push(rt, u);
                        size_t r_v = keel_gc_root_push(rt, f->hdr.slots[2]);
                        size_t r_old = keel_gc_root_push(rt, keel_table_item_get(t, found_slot));
                        keel_table_set_item_rooted(rt, r_t, found_slot, r_v);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_old)->hdr);
                    } else {
                        size_t r_t = keel_gc_root_push(rt, u);
                        size_t r_k = keel_gc_root_push(rt, f->hdr.slots[1]);
                        size_t r_v = keel_gc_root_push(rt, f->hdr.slots[2]);
                        keel_table_insert_new_rooted(rt, r_t, h, r_k, r_v, hint_bidx);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
                    }
                    keel_gc_root_pop(rt, mark);
                    mutated = true;
                }
            } else if (strcmp(op, "remove") == 0) {
                bool is_map = (t->is_map != 0);
                if (!has_found) {
                    f->hdr.result = is_map
                        ? keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr)
                        : keel_val_bool(false);
                } else {
                    if (t->shared) {
                        t = keel_table_detach_parts(rt, t, KEEL_TABLE_SHARED_ALL);
                    }
                    KeelVal old_it = is_map ? keel_table_item_get(t, found_slot) : keel_val_unit();
                    keel_table_remove_entry(t, found_bidx, found_slot);
                    mutated = true;
                    if (!is_map) {
                        f->hdr.result = keel_val_bool(true);
                    } else {
                        size_t mark = rt->temp_root_count;
                        size_t r_it = keel_gc_root_push(rt, old_it);
                        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_it)->hdr);
                        keel_gc_root_pop(rt, mark);
                    }
                }
            }
            if (mutated) {
                keel_bump_mut_version(f->hdr.slots[0]);
            }
            return KEEL_STEP_DONE;
        }
        break;
    }
    return KEEL_STEP_DONE;
}

int32_t keel_cont_step_list_iter(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=recv, [1]=cb, [2]=mapped_list, [3]=cb_result */
    bool collect_map = (f->cont_aux0 != 0);
    if (f->cont_state == 1) {
        KeelObjHdr *ro = keel_val_as_obj(f->hdr.slots[0]);
        if (ro && ro->kind == KEEL_OBJ_MUTABLE && ((KeelObjMutable *)ro)->version != f->cont_i64) {
            return keel_raise_panic(rt, f, "collection modified during iteration", f->last_span);
        }
        if (collect_map) {
            size_t mark = rt->temp_root_count;
            size_t r_ml = keel_gc_root_push(rt, f->hdr.slots[2]);
            size_t r_v = keel_gc_root_push(rt, f->hdr.slots[3]);
            keel_list_push_rooted(rt, r_ml, r_v);
            keel_gc_root_pop(rt, mark);
        }
        f->cont_aux1++;
    }

    bool frozen = false;
    KeelVal recv = f->hdr.slots[0];
    KeelObjList *l = (KeelObjList *)keel_val_as_obj(keel_unwrap_contents(recv, &frozen));
    if (frozen || !l || l->hdr.kind != KEEL_OBJ_LIST) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: list iter", f->last_span);
    }
    size_t idx = (size_t)f->cont_aux1;
    if (idx >= l->len) {
        f->hdr.result = collect_map ? f->hdr.slots[2] : keel_val_unit();
        return KEEL_STEP_DONE;
    }

    KeelObjHdr *ro = keel_val_as_obj(recv);
    f->cont_i64 = (ro && ro->kind == KEEL_OBJ_MUTABLE) ? ((KeelObjMutable *)ro)->version : 0;
    f->cont_state = 1;
    KeelVal item = keel_list_get(l, idx);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(f->hdr.slots[1]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: expected closure", f->last_span);
    }
    return keel_push_closure_call(rt, f, cl, &item, 1, f->depth + 1, f->last_span, 3, -1);
}

int32_t keel_cont_step_par_reduce(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=list, [1]=cb, [2]=left, [3]=right, [4]=combined */
    int32_t start = f->cont_aux0;
    int32_t count = f->cont_aux1;
    bool wrap_some = (f->cont_i64 != 0);

    if (f->cont_state == 0) {
        KeelObjList *l = (KeelObjList *)keel_val_as_obj(f->hdr.slots[0]);
        if (count == 1) {
            KeelVal res = keel_list_get(l, (size_t)start);
            if (wrap_some) {
                size_t mark = rt->temp_root_count;
                size_t r = keel_gc_root_push(rt, res);
                f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r)->hdr);
                keel_gc_root_pop(rt, mark);
            } else {
                f->hdr.result = res;
            }
            return KEEL_STEP_DONE;
        }
        int32_t half = count / 2;
        f->cont_state = 1;
        size_t mark = rt->temp_root_count;
        size_t rl = keel_gc_root_push(rt, f->hdr.slots[0]);
        size_t rc = keel_gc_root_push(rt, f->hdr.slots[1]);
        int32_t st = push_par_reduce_node(rt, f, 2, -1, f->last_span, rl, rc, start, half, false);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (f->cont_state == 1) {
        int32_t half = count / 2;
        f->cont_state = 2;
        size_t mark = rt->temp_root_count;
        size_t rl = keel_gc_root_push(rt, f->hdr.slots[0]);
        size_t rc = keel_gc_root_push(rt, f->hdr.slots[1]);
        int32_t st = push_par_reduce_node(rt, f, 3, -1, f->last_span, rl, rc, start + half, count - half, false);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (f->cont_state == 2) {
        f->cont_state = 3;
        KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(f->hdr.slots[1]);
        KeelVal args[2] = { f->hdr.slots[2], f->hdr.slots[3] };
        return keel_push_closure_call(rt, f, cl, args, 2, f->depth + 1, f->last_span, 4, -1);
    }

    /* state 3: combined result in slot[4] */
    if (wrap_some) {
        size_t mark = rt->temp_root_count;
        size_t r = keel_gc_root_push(rt, f->hdr.slots[4]);
        f->hdr.result = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r)->hdr);
        keel_gc_root_pop(rt, mark);
    } else {
        f->hdr.result = f->hdr.slots[4];
    }
    return KEEL_STEP_DONE;
}
