#include "keel_rt_internal.h"
#if !defined(_WIN32) && !defined(__wasi__)
#include <signal.h>
#endif

/* ============================================================================
 * Program Execution & CLI Main Entrypoint
 * ============================================================================ */

static bool run_single_fn_with_args(KeelRt *rt, int32_t fn_id, bool wrap_root_scope,
                                    bool allow_args, int user_argc, char **user_argv,
                                    KeelVal *out_val, KeelObjFailure **out_fail) {
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    bool pass_args = (wrap_root_scope && allow_args && desc->param_count == 1);
    if (desc->param_count != 0 && !pass_args) {
        keel_raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_no_span());
        *out_fail = rt->fatal_failure;
        return false;
    }

    size_t mark = rt->temp_root_count;
    size_t r_args = 0;
    if (pass_args) {
        KeelObjList *arg_list = keel_alloc_list(rt, user_argc > 0 ? (size_t)user_argc : 0);
        r_args = keel_gc_root_push(rt, keel_val_obj(&arg_list->hdr));
        for (int i = 0; i < user_argc; i++) {
            const char *s = user_argv[i] ? user_argv[i] : "";
            KeelObjString *str = keel_alloc_string(rt, s, strlen(s));
            size_t r_s = keel_gc_root_push(rt, keel_val_obj(&str->hdr));
            keel_list_push_rooted(rt, r_args, r_s);
            keel_gc_root_pop(rt, r_s);
        }
    }

    KeelObjScope *root_sc = keel_sched_alloc_scope(rt);
    size_t r_sc = keel_gc_root_push(rt, keel_val_obj(&root_sc->hdr));
    KeelObjTask *root = keel_sched_task_create_rooted(rt, r_sc);
    rt->root_task = root;

    if (wrap_root_scope) {
        KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, 0, -1);
        sf->hdr.slots[0] = keel_val_unit();
        sf->hdr.slots[1] = rt->temp_roots[r_sc];
        sf->cont_state = 0;
        sf->resume_dst = 2;
        keel_task_push_frame(root, sf);
    }

    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, -1);
    entry_f->fn_id = fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    if (pass_args) {
        entry_f->hdr.slots[desc->param_slots[0]] = rt->temp_roots[r_args];
    }
    keel_task_push_frame(root, entry_f);

    keel_sched_task_schedule_launch(rt, root);
    keel_gc_root_pop(rt, mark);

    keel_sched_run_until_done(rt);
    keel_exec_flush_logs_to_root(rt);

    if (rt->has_fatal) {
        *out_fail = rt->fatal_failure;
        rt->root_task = NULL;
        return false;
    }
    if (root->has_failure) {
        *out_fail = root->outcome_failure;
        rt->root_task = NULL;
        return false;
    }
    *out_val = root->outcome_val;
    rt->root_task = NULL;
    return true;
}

static bool run_single_fn(KeelRt *rt, int32_t fn_id, bool wrap_root_scope,
                          KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_single_fn_with_args(rt, fn_id, wrap_root_scope, false, 0, NULL, out_val, out_fail);
}

bool keel_sched_init_consts(KeelRt *rt, KeelObjFailure **out_fail) {
    /* 1. CTFE constant initialization in declaration order */
    for (int32_t i = 0; i < rt->const_count; i++) {
        if (rt->const_states[i] == KEEL_CONST_DONE) continue;
        int32_t budget = 10000;
        rt->ctfe_budget = &budget;
        keel_rt_sync_ticks_needed(rt);
        rt->const_states[i] = KEEL_CONST_ACTIVE;

        KeelVal cval = keel_val_unit();
        KeelObjFailure *cfail = NULL;
        bool ok = run_single_fn(rt, rt->mod->consts[i].fn_id, false, &cval, &cfail);
        rt->ctfe_budget = NULL;
        keel_rt_sync_ticks_needed(rt);

        if (!ok) {
            rt->const_states[i] = KEEL_CONST_UNINIT;
            if (rt->has_fatal) {
                *out_fail = rt->fatal_failure;
            } else {
                /* Wrap normal CTFE panic as E_CTFE: "constant <name> panicked: <primary>" */
                const char *cname = rt->mod->consts[i].name;
                KeelSpan at = cfail ? cfail->at : keel_no_span();
                size_t mark = rt->temp_root_count;
                size_t r_cf = keel_gc_root_push(rt, cfail ? keel_val_obj(&cfail->hdr) : keel_val_unit());
                KeelStrBuf sb;
                keel_sb_init(&sb);
                keel_sb_append_str(&sb, "constant ");
                keel_sb_append_str(&sb, cname);
                keel_sb_append_str(&sb, " panicked: ");
                cfail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cf]);
                if (cfail && cfail->primary) {
                    keel_sb_append_mem(&sb, cfail->primary->data, cfail->primary->len);
                }
                KeelObjFailure *wrapped = keel_alloc_failure(rt, sb.data, sb.len, at);
                keel_sb_free(&sb);
                /* Reload cfail after keel_alloc_failure may have triggered minor GC */
                cfail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cf]);
                if (cfail && cfail->bt_frames && cfail->bt_len > 0) {
                    wrapped->bt_frames = cfail->bt_frames;
                    wrapped->bt_len = cfail->bt_len;
                    wrapped->bt_omitted = cfail->bt_omitted;
                    keel_gc_write_barrier_obj(rt, &wrapped->hdr, &wrapped->bt_frames->hdr);
                }
                keel_gc_root_pop(rt, mark);
                rt->has_fatal = true;
                rt->fatal_failure = wrapped;
                *out_fail = wrapped;
            }
            return false;
        }
        rt->consts[i] = cval;
        rt->const_states[i] = KEEL_CONST_DONE;
    }
    return true;
}

bool keel_sched_call_fn_vals(KeelRt *rt, int32_t fn_id, size_t arg_root_base, int32_t argc,
                             KeelVal *out_val, KeelObjFailure **out_fail) {
    if (!rt || !rt->mod || fn_id < 0 || fn_id >= rt->mod->fn_count) {
        if (out_fail) *out_fail = NULL;
        return false;
    }
    const KeelFnDesc *desc = &rt->mod->fns[fn_id];
    if (argc < 0 || argc != desc->param_count) {
        keel_raise_fatal_fmt2(rt, "arity mismatch calling ", desc->name ? desc->name : "<fn>",
                         keel_no_span());
        if (out_fail) *out_fail = rt->fatal_failure;
        return false;
    }
    if ((size_t)argc > rt->temp_root_count || arg_root_base > rt->temp_root_count - (size_t)argc) {
        keel_raise_fatal_fmt2(rt, "invalid argument root slice for ", desc->name ? desc->name : "<fn>",
                         keel_no_span());
        if (out_fail) *out_fail = rt->fatal_failure;
        return false;
    }

    size_t mark = rt->temp_root_count;
    KeelObjScope *root_sc = keel_sched_alloc_scope(rt);
    size_t r_sc = keel_gc_root_push(rt, keel_val_obj(&root_sc->hdr));
    KeelObjTask *root = keel_sched_task_create_rooted(rt, r_sc);
    rt->root_task = root;

    KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, 0, -1);
    sf->hdr.slots[0] = keel_val_unit();
    sf->hdr.slots[1] = rt->temp_roots[r_sc];
    sf->cont_state = 0;
    sf->resume_dst = 2;
    keel_task_push_frame(root, sf);

    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, -1);
    entry_f->fn_id = fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    /* Read arguments via rt->temp_roots[arg_root_base + i] AFTER all allocations/pushes
     * so temp_roots reallocation and minor GCs cannot invalidate argument pointers. */
    for (int32_t i = 0; i < argc; i++) {
        entry_f->hdr.slots[desc->param_slots[i]] = rt->temp_roots[arg_root_base + (size_t)i];
    }
    keel_task_push_frame(root, entry_f);

    keel_sched_task_schedule_launch(rt, root);
    keel_gc_root_pop(rt, mark);

    keel_sched_run_until_done(rt);
    keel_exec_flush_logs_to_root(rt);

    if (rt->has_fatal) {
        if (out_fail) *out_fail = rt->fatal_failure;
        rt->root_task = NULL;
        return false;
    }
    if (root->has_failure) {
        if (out_fail) *out_fail = root->outcome_failure;
        rt->root_task = NULL;
        return false;
    }
    if (out_val) *out_val = root->outcome_val;
    rt->root_task = NULL;
    return true;
}

void keel_sched_reset_call_state(KeelRt *rt) {
    if (!rt) return;
    if (!rt->is_worker_shard && rt->exec && rt->exec->root_rt == rt) {
        keel_exec_shutdown_workers(rt->exec);
        keel_exec_reset_logs(rt->exec);
    }
    if (rt->ready_buf && rt->ready_len > 0) {
        for (size_t i = 0; i < rt->ready_len; i++) {
            size_t idx = (rt->ready_head + i) % rt->ready_cap;
            if (rt->ready_buf[idx].token) {
                keel_token_unlink_waiter(rt->ready_buf[idx].token);
                keel_token_release(rt->ready_buf[idx].token);
                rt->ready_buf[idx].token = NULL;
            }
        }
    }
    rt->ready_head = 0;
    rt->ready_len = 0;

    KeelObjTask *t = rt->active_tasks_head;
    while (t) {
        KeelObjTask *next = t->active_next;
        t->active_prev = NULL;
        t->active_next = NULL;
        t->in_active_list = 0;
        while (t->top_frame) {
            KeelFrame *tf = t->top_frame;
            if (tf->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
                keel_mutex_unlock_abandoned((KeelObjMutex *)keel_val_as_obj(tf->hdr.slots[0]));
            } else if (tf->kind == KEEL_FRAME_CONT_ASYNC_SCOPE) {
                if (tf->cont_pool_owned) {
                    keel_pool_shutdown(tf->cont_pool_owned);
                    keel_pool_release(tf->cont_pool_owned);
                    tf->cont_pool_owned = NULL;
                }
                if (tf->cont_pool_prev) {
                    keel_pool_release(tf->cont_pool_prev);
                    tf->cont_pool_prev = NULL;
                }
            }
            t->top_frame = tf->parent;
            keel_frame_free_rt(rt, tf);
        }
        keel_gc_free_task_aux(t);
        t = next;
    }
    rt->active_tasks_head = NULL;
    rt->active_tasks_tail = NULL;
    keel_reactor_reset_call_state(rt);
    rt->call_gen++;
    if (rt->call_gen == 0u) rt->call_gen = 1u;
    rt->root_task = NULL;
    rt->current_task = NULL;
    rt->sync_call_depth = 0;
    rt->sync_stack_base = 0;
    rt->step_yielded = false;
    rt->held_mutex_count = 0;
    rt->bt_parent_frame = NULL;
    rt->has_fatal = false;
    rt->fatal_failure = NULL;
    rt->ctfe_budget = NULL;
    keel_rt_sync_ticks_needed(rt);
    rt->trace_count = 0;
    rt->temp_root_count = 0;
    keel_stack_arena_release(rt, 0);
    rt->stack_arena_epoch++;
    for (size_t i = 0; i < rt->output_count; i++) {
        free(rt->outputs[i].data);
    }
    rt->output_count = 0;
}

void keel_sched_format_failure(const KeelRt *rt, const KeelObjFailure *fail, KeelStrBuf *out) {
    char num[128];
    keel_sb_append_str(out, "E_PANIC: ");
    if (fail && fail->primary && fail->primary->len > 0) {
        keel_sb_append_mem(out, fail->primary->data, fail->primary->len);
    } else if (!fail || !fail->primary) {
        keel_sb_append_str(out, "panic");
    }
    if (fail && fail->at.source && fail->at.source[0] != '\0') {
        keel_sb_append_str(out, "\n  at ");
        keel_sb_append_str(out, fail->at.source);
        snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32, fail->at.line, fail->at.col);
        keel_sb_append_str(out, num);
    }
    if (fail && fail->bt_frames && fail->bt_len > 0 && (!rt || rt->backtrace_enabled)) {
        const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
        keel_sb_append_str(out, "\nstack backtrace:");
        for (uint32_t i = 0; i < fail->bt_len; i++) {
            uint32_t display_idx = i;
            if (fail->bt_omitted > 0 && i == KEEL_BT_HEAD) {
                snprintf(num, sizeof(num), "\n  ... (%" PRIu32 " frames omitted) ...", fail->bt_omitted);
                keel_sb_append_str(out, num);
            }
            if (fail->bt_omitted > 0 && i >= KEEL_BT_HEAD) {
                display_idx = i + fail->bt_omitted;
            }
            snprintf(num, sizeof(num), "\n  #%" PRIu32 " ", display_idx);
            keel_sb_append_str(out, num);
            keel_format_symbol_name(frames[i].fn_name, out);
            if (frames[i].at.source && frames[i].at.source[0] != '\0') {
                keel_sb_append_str(out, " (");
                keel_sb_append_str(out, frames[i].at.source);
                snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32 ")", frames[i].at.line, frames[i].at.col);
                keel_sb_append_str(out, num);
            }
        }
        if (fail->bt_omitted > 0 && fail->bt_len == KEEL_BT_HEAD) {
            snprintf(num, sizeof(num), "\n  ... (%" PRIu32 " frames omitted) ...", fail->bt_omitted);
            keel_sb_append_str(out, num);
        }
    }
    if (fail && fail->sup_len > 0) {
        const KeelSpan *spans = fail->sup_spans
            ? (const KeelSpan *)(const void *)fail->sup_spans->data
            : NULL;
        for (size_t i = 0; i < fail->sup_len; i++) {
            KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
            keel_sb_append_str(out, "\nsuppressed: ");
            if (sm && sm->len > 0) {
                keel_sb_append_mem(out, sm->data, sm->len);
            }
            if (spans && spans[i].source && spans[i].source[0] != '\0') {
                keel_sb_append_str(out, "\n  at ");
                keel_sb_append_str(out, spans[i].source);
                snprintf(num, sizeof(num), ":%" PRId32 ":%" PRId32, spans[i].line, spans[i].col);
                keel_sb_append_str(out, num);
            }
        }
    }
}

static bool run_entry_internal(KeelRt *rt, const char *entry_name, bool allow_args,
                               int user_argc, char **user_argv,
                               KeelVal *out_val, KeelObjFailure **out_fail) {
    if (!keel_sched_init_consts(rt, out_fail)) {
        return false;
    }

    /* 2. Entry function lookup & execution */
    int32_t entry_id = keel_find_fn_by_name(rt, entry_name);
    if (entry_id < 0) {
        keel_raise_fatal_fmt2(rt, "unknown function ", entry_name, keel_no_span());
        *out_fail = rt->fatal_failure;
        return false;
    }
    return run_single_fn_with_args(rt, entry_id, true, allow_args, user_argc, user_argv, out_val, out_fail);
}

bool keel_rt_run_entry_args(KeelRt *rt, const char *entry_name, int user_argc, char **user_argv,
                            KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_entry_internal(rt, entry_name, true, user_argc, user_argv, out_val, out_fail);
}

bool keel_rt_run_entry(KeelRt *rt, const char *entry_name, KeelVal *out_val, KeelObjFailure **out_fail) {
    return run_entry_internal(rt, entry_name, false, 0, NULL, out_val, out_fail);
}

static void sb_append_span_json(KeelStrBuf *sb, KeelSpan sp) {
    char num[96];
    keel_sb_append_str(sb, "{\"source\":");
    const char *src = sp.source ? sp.source : "";
    keel_sb_append_json_str(sb, src, strlen(src));
    snprintf(num, sizeof(num), ",\"start\":%" PRId32 ",\"stop\":%" PRId32
                               ",\"line\":%" PRId32 ",\"col\":%" PRId32 "}",
             sp.start, sp.stop, sp.line, sp.col);
    keel_sb_append_str(sb, num);
}

static void emit_json_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail) {
    KeelStrBuf sb;
    keel_sb_init(&sb);
    bool json_backtrace = rt->json_backtrace;

    if (ok) {
        KeelStrBuf val_sb;
        keel_sb_init(&val_sb);
        keel_sb_show_value(rt, &val_sb, val);
        keel_sb_append_str(&sb, "{\"status\":\"ok\",\"value\":");
        keel_sb_append_json_str(&sb, val_sb.data ? val_sb.data : "", val_sb.len);
        keel_sb_free(&val_sb);
    } else {
        keel_sb_append_str(&sb, "{\"status\":\"panic\",\"failure\":{\"primary\":");
        if (fail && fail->primary) {
            keel_sb_append_json_str(&sb, fail->primary->data, fail->primary->len);
        } else {
            keel_sb_append_str(&sb, "\"panic\"");
        }
        keel_sb_append_str(&sb, ",\"at\":");
        sb_append_span_json(&sb, fail ? fail->at : keel_no_span());
        keel_sb_append_str(&sb, ",\"suppressed\":[");
        if (fail && fail->sup_len > 0) {
            const KeelSpan *spans = (const KeelSpan *)(const void *)fail->sup_spans->data;
            for (size_t i = 0; i < fail->sup_len; i++) {
                if (i > 0) keel_sb_append_char(&sb, ',');
                KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
                keel_sb_append_char(&sb, '[');
                keel_sb_append_json_str(&sb, sm->data, sm->len);
                keel_sb_append_char(&sb, ',');
                sb_append_span_json(&sb, spans[i]);
                keel_sb_append_char(&sb, ']');
            }
        }
        keel_sb_append_char(&sb, ']');
        if (json_backtrace && fail && fail->bt_frames && fail->bt_len > 0) {
            const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
            char num[96];
            keel_sb_append_str(&sb, ",\"backtrace\":[");
            for (uint32_t i = 0; i < fail->bt_len; i++) {
                if (i > 0) keel_sb_append_char(&sb, ',');
                KeelStrBuf fn_sb;
                keel_sb_init(&fn_sb);
                keel_format_symbol_name(frames[i].fn_name, &fn_sb);
                const char *source = frames[i].at.source ? frames[i].at.source : "";
                keel_sb_append_str(&sb, "{\"fn\":");
                keel_sb_append_json_str(&sb, fn_sb.data ? fn_sb.data : "", fn_sb.len);
                keel_sb_free(&fn_sb);
                keel_sb_append_str(&sb, ",\"source\":");
                keel_sb_append_json_str(&sb, source, strlen(source));
                snprintf(num, sizeof(num), ",\"line\":%" PRId32 ",\"col\":%" PRId32 "}",
                         frames[i].at.line, frames[i].at.col);
                keel_sb_append_str(&sb, num);
            }
            keel_sb_append_str(&sb, "],\"bt_omitted\":");
            snprintf(num, sizeof(num), "%" PRIu32, fail->bt_omitted);
            keel_sb_append_str(&sb, num);
        }
        keel_sb_append_char(&sb, '}');
    }

    keel_sb_append_str(&sb, ",\"trace\":[");
    for (size_t i = 0; i < rt->trace_count; i++) {
        if (i > 0) keel_sb_append_char(&sb, ',');
        KeelObjString *ts = (KeelObjString *)keel_val_as_obj(rt->traces[i]);
        keel_sb_append_json_str(&sb, ts->data, ts->len);
    }
    keel_sb_append_str(&sb, "],\"output\":[");
    for (size_t i = 0; i < rt->output_count; i++) {
        if (i > 0) keel_sb_append_char(&sb, ',');
        keel_sb_append_str(&sb, rt->outputs[i].is_stderr ? "[\"stderr\"," : "[\"stdout\",");
        if (rt->outputs[i].is_binary) {
            keel_sb_append_json_latin1(&sb, rt->outputs[i].data, rt->outputs[i].len);
        } else {
            keel_sb_append_json_str(&sb, rt->outputs[i].data, rt->outputs[i].len);
        }
        keel_sb_append_char(&sb, ']');
    }
    keel_sb_append_str(&sb, "],\"dbg\":[]}\n");

    fwrite(sb.data, 1, sb.len, stdout);
    fflush(stdout);
    keel_sb_free(&sb);
}

void keel_emit_text_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail,
                           FILE *out, FILE *err) {
    if (ok) {
        KeelStrBuf val_sb, tr_sb;
        keel_sb_init(&val_sb);
        keel_sb_init(&tr_sb);
        keel_sb_show_value(rt, &val_sb, val);
        for (size_t i = 0; i < rt->trace_count; i++) {
            if (i > 0) keel_sb_append_str(&tr_sb, ", ");
            KeelObjString *ts = (KeelObjString *)keel_val_as_obj(rt->traces[i]);
            keel_sb_append_ocaml_escaped(&tr_sb, (const uint8_t *)ts->data, ts->len);
        }
        fputs("value: ", out);
        if (val_sb.data && val_sb.len > 0) fwrite(val_sb.data, 1, val_sb.len, out);
        fputs("\ntrace: [", out);
        if (tr_sb.data && tr_sb.len > 0) fwrite(tr_sb.data, 1, tr_sb.len, out);
        fputs("]\n", out);
        fflush(out);
        keel_sb_free(&val_sb);
        keel_sb_free(&tr_sb);
    } else {
        fputs("E_PANIC: ", err);
        if (fail && fail->primary) {
            if (fail->primary->len > 0) {
                fwrite(fail->primary->data, 1, fail->primary->len, err);
            }
        } else {
            fputs("panic", err);
        }
        fputc('\n', err);
        if (fail && fail->at.source && fail->at.source[0] != '\0') {
            fprintf(err, "  at %s:%" PRId32 ":%" PRId32 "\n",
                    fail->at.source, fail->at.line, fail->at.col);
        }
        if (fail && fail->bt_frames && fail->bt_len > 0 && (!rt || rt->backtrace_enabled)) {
            const KeelBtFrame *frames = (const KeelBtFrame *)(const void *)fail->bt_frames->data;
            fputs("stack backtrace:\n", err);
            for (uint32_t i = 0; i < fail->bt_len; i++) {
                uint32_t display_idx = i;
                if (fail->bt_omitted > 0 && i == KEEL_BT_HEAD) {
                    fprintf(err, "  ... (%" PRIu32 " frames omitted) ...\n", fail->bt_omitted);
                }
                if (fail->bt_omitted > 0 && i >= KEEL_BT_HEAD) {
                    display_idx = i + fail->bt_omitted;
                }
                KeelStrBuf fn_sb;
                keel_sb_init(&fn_sb);
                keel_format_symbol_name(frames[i].fn_name, &fn_sb);
                fprintf(err, "  #%" PRIu32 " ", display_idx);
                if (fn_sb.data && fn_sb.len > 0) fwrite(fn_sb.data, 1, fn_sb.len, err);
                keel_sb_free(&fn_sb);
                if (frames[i].at.source && frames[i].at.source[0] != '\0') {
                    fprintf(err, " (%s:%" PRId32 ":%" PRId32 ")\n",
                            frames[i].at.source, frames[i].at.line, frames[i].at.col);
                } else {
                    fputc('\n', err);
                }
            }
            if (fail->bt_omitted > 0 && fail->bt_len == KEEL_BT_HEAD) {
                fprintf(err, "  ... (%" PRIu32 " frames omitted) ...\n", fail->bt_omitted);
            }
        }
        if (fail && fail->sup_len > 0) {
            const KeelSpan *spans = fail->sup_spans
                ? (const KeelSpan *)(const void *)fail->sup_spans->data
                : NULL;
            for (size_t i = 0; i < fail->sup_len; i++) {
                KeelObjString *sm = (KeelObjString *)keel_val_as_obj(fail->sup_msgs->items[i]);
                fputs("suppressed: ", err);
                if (sm && sm->len > 0) {
                    fwrite(sm->data, 1, sm->len, err);
                }
                fputc('\n', err);
                if (spans && spans[i].source && spans[i].source[0] != '\0') {
                    fprintf(err, "  at %s:%" PRId32 ":%" PRId32 "\n",
                            spans[i].source, spans[i].line, spans[i].col);
                }
            }
        }
        fflush(err);
    }
}

static void emit_text_output(const KeelRt *rt, bool ok, KeelVal val, const KeelObjFailure *fail) {
    keel_emit_text_output(rt, ok, val, fail, stdout, stderr);
}

static bool parse_env_bool(const char *name, bool *out) {
    const char *v = getenv(name);
    if (!v || v[0] == '\0' || strcmp(v, "0") == 0) {
        *out = false;
        return true;
    }
    if (strcmp(v, "1") == 0) {
        *out = true;
        return true;
    }
    fprintf(stderr, "invalid %s: %s (expected 0 or 1)\n", name, v);
    return false;
}

static bool parse_env_bool_default(const char *name, bool default_val, bool *out) {
    const char *v = getenv(name);
    if (!v || v[0] == '\0') {
        *out = default_val;
        return true;
    }
    if (strcmp(v, "0") == 0) {
        *out = false;
        return true;
    }
    if (strcmp(v, "1") == 0) {
        *out = true;
        return true;
    }
    fprintf(stderr, "invalid %s: %s (expected 0 or 1)\n", name, v);
    return false;
}

static bool has_suffix_cstr(const char *s, const char *suf) {
    size_t sl = strlen(s);
    size_t fl = strlen(suf);
    return sl >= fl && memcmp(s + (sl - fl), suf, fl) == 0;
}

int keel_rt_main_cli(const KeelModule *mod, const char *default_entry, int32_t cli_ret_kind,
                     int argc, char **argv) {
#if !defined(_WIN32) && !defined(__wasi__)
    signal(SIGPIPE, SIG_IGN);
#endif
    if (!mod || mod->abi_version != KEEL_NATIVE_ABI_VERSION) {
        fprintf(stderr, "keel native runtime: incompatible ABI version\n");
        return 2;
    }

    bool json_mode = false;
    bool gc_stats = false;
    bool backtrace_enabled = true;
    bool json_backtrace = false;
    if (!parse_env_bool("KEEL_RT_JSON", &json_mode)) return 2;
    if (!parse_env_bool("KEEL_RT_GC_STATS", &gc_stats)) return 2;
    if (!parse_env_bool_default("KEEL_RT_BACKTRACE", true, &backtrace_enabled)) return 2;
    if (!parse_env_bool_default("KEEL_RT_JSON_BACKTRACE", false, &json_backtrace)) return 2;

    const char *profile_path = getenv("KEEL_RT_PROFILE");
    bool profile_enabled = (profile_path != NULL && profile_path[0] != '\0');
    KeelProfFormat profile_fmt = KEEL_PROF_FMT_CHROME;
    KeelProfMetric profile_metric = KEEL_PROF_METRIC_TIME;
    uint64_t profile_max_events = 100000ULL;

    if (profile_enabled) {
        if (strcmp(profile_path, "-") == 0) {
            if (gc_stats) {
                fprintf(stderr, "cannot combine KEEL_RT_PROFILE=- with KEEL_RT_GC_STATS=1 on stderr\n");
                return 2;
            }
            if (!json_mode) {
                fprintf(stderr, "KEEL_RT_PROFILE=- requires KEEL_RT_JSON=1 (use a file path or fd:N to isolate profile output from stderr diagnostics)\n");
                return 2;
            }
        }
        const char *env_fmt = getenv("KEEL_RT_PROFILE_FORMAT");
        if (!env_fmt || env_fmt[0] == '\0') {
            if (has_suffix_cstr(profile_path, ".folded")) {
                profile_fmt = KEEL_PROF_FMT_FOLDED;
            } else if (has_suffix_cstr(profile_path, ".summary.json")) {
                profile_fmt = KEEL_PROF_FMT_SUMMARY;
            } else {
                profile_fmt = KEEL_PROF_FMT_CHROME;
            }
        } else if (strcmp(env_fmt, "chrome") == 0) {
            profile_fmt = KEEL_PROF_FMT_CHROME;
        } else if (strcmp(env_fmt, "folded") == 0) {
            profile_fmt = KEEL_PROF_FMT_FOLDED;
        } else if (strcmp(env_fmt, "summary") == 0) {
            profile_fmt = KEEL_PROF_FMT_SUMMARY;
        } else {
            fprintf(stderr, "invalid KEEL_RT_PROFILE_FORMAT: %s (expected chrome, folded, or summary)\n",
                    env_fmt);
            return 2;
        }

        const char *env_metric = getenv("KEEL_RT_PROFILE_METRIC");
        if (!env_metric || env_metric[0] == '\0' || strcmp(env_metric, "time") == 0) {
            profile_metric = KEEL_PROF_METRIC_TIME;
        } else if (strcmp(env_metric, "alloc_bytes") == 0) {
            profile_metric = KEEL_PROF_METRIC_ALLOC_BYTES;
        } else if (strcmp(env_metric, "alloc_objs") == 0) {
            profile_metric = KEEL_PROF_METRIC_ALLOC_OBJS;
        } else {
            fprintf(stderr, "invalid KEEL_RT_PROFILE_METRIC: %s (expected time, alloc_bytes, or alloc_objs)\n",
                    env_metric);
            return 2;
        }

        const char *env_max = getenv("KEEL_RT_PROFILE_MAX_EVENTS");
        if (env_max && env_max[0] != '\0') {
            errno = 0;
            char *end = NULL;
            unsigned long long parsed = strtoull(env_max, &end, 10);
            if (env_max[0] < '0' || env_max[0] > '9' || !end || *end != '\0' ||
                errno != 0 || parsed > 10000000ULL) {
                fprintf(stderr, "invalid KEEL_RT_PROFILE_MAX_EVENTS: %s\n", env_max);
                return 2;
            }
            profile_max_events = (uint64_t)parsed;
        }
    }

    int32_t ret_kind = cli_ret_kind & KEEL_CLI_RET_MASK;
    bool accepts_args = (cli_ret_kind & KEEL_CLI_FLAG_ACCEPTS_ARGS) != 0;

    const char *base_entry = (default_entry && default_entry[0] != '\0') ? default_entry : "main";
    const char *entry = base_entry;
    const char *env_entry = getenv("KEEL_RT_ENTRY");
    bool entry_overridden = false;
    if (env_entry && env_entry[0] != '\0') {
        entry_overridden = (strcmp(env_entry, base_entry) != 0);
        entry = env_entry;
    }

    if (!json_mode && ret_kind != KEEL_CLI_RET_EVAL && entry_overridden) {
        fprintf(stderr, "cannot override CLI entry function '%s' with '%s'\n", base_entry, entry);
        return 2;
    }

    int32_t max_call_depth = 512;
    const char *env_depth = getenv("KEEL_RT_MAX_CALL_DEPTH");
    if (env_depth && env_depth[0] != '\0') {
        errno = 0;
        char *end = NULL;
        long long parsed = strtoll(env_depth, &end, 10);
        if (env_depth[0] < '0' || env_depth[0] > '9' || !end || *end != '\0' ||
            errno != 0 || parsed <= 0 || parsed > INT32_MAX) {
            fprintf(stderr, "invalid KEEL_RT_MAX_CALL_DEPTH: %s\n", env_depth);
            return 2;
        }
        max_call_depth = (int32_t)parsed;
    }

    int user_argc = (argc > 1 && argv != NULL) ? (argc - 1) : 0;
    char **user_argv = (user_argc > 0) ? (argv + 1) : NULL;
    bool allow_args = accepts_args && !entry_overridden;

    if (allow_args) {
        for (int32_t i = 0; i < mod->fn_count; i++) {
            if (strcmp(mod->fns[i].name, entry) == 0) {
                if (mod->fns[i].param_count == 1) {
                    for (int a = 0; a < user_argc; a++) {
                        const char *s = user_argv[a] ? user_argv[a] : "";
                        if (!keel_utf8_is_valid((const uint8_t *)s, strlen(s))) {
                            fprintf(stderr, "invalid UTF-8 in CLI argument %d\n", a + 1);
                            return 2;
                        }
                    }
                }
                break;
            }
        }
    }

    KeelRt *rt = keel_rt_create(mod, max_call_depth, gc_stats);
    rt->backtrace_enabled = backtrace_enabled;
    rt->json_backtrace = json_backtrace;
    rt->capture_output = json_mode;
    if (profile_enabled) {
        char prof_err[256];
        prof_err[0] = '\0';
        rt->prof = keel_prof_create(mod, profile_path, profile_fmt, profile_metric,
                                    profile_max_events, prof_err, sizeof(prof_err));
        if (!rt->prof) {
            fprintf(stderr, "%s\n", prof_err[0] ? prof_err : "failed to initialize profiler");
            keel_rt_destroy(rt);
            return 2;
        }
        keel_rt_sync_nursery_limit(rt);
    }
    KeelVal val = keel_val_unit();
    KeelObjFailure *fail = NULL;
    bool ok = run_entry_internal(rt, entry, allow_args, user_argc, user_argv, &val, &fail);
    if (rt->prof) {
        /* Stop & finalize timing BEFORE any stdout/stderr diagnostic I/O. */
        keel_prof_stop(rt);
    }

    int exit_code = 0;
    if (json_mode) {
        emit_json_output(rt, ok, val, fail);
        exit_code = 0;
    } else if (ret_kind == KEEL_CLI_RET_EVAL) {
        emit_text_output(rt, ok, val, fail);
        exit_code = ok ? 0 : 1;
    } else if (!ok) {
        emit_text_output(rt, false, val, fail);
        exit_code = 1;
    } else {
        switch (ret_kind) {
        case KEEL_CLI_RET_UNIT:
            exit_code = 0;
            break;
        case KEEL_CLI_RET_INT: {
            int64_t code = (val.tag == KEEL_VAL_INT) ? val.payload : 1;
            if (code == 0) {
                exit_code = 0;
            } else {
                int b = (int)(code & 0xFF);
                exit_code = (b == 0) ? 1 : b;
            }
            break;
        }
        case KEEL_CLI_RET_RESULT: {
            if (val.tag == KEEL_VAL_OBJ && val.payload != 0) {
                KeelObjHdr *h = keel_val_as_obj(val);
                if (h->kind == KEEL_OBJ_VARIANT) {
                    KeelObjVariant *v = (KeelObjVariant *)h;
                    if (strcmp(v->tag, "Ok") == 0) {
                        exit_code = 0;
                        break;
                    }
                    if (strcmp(v->tag, "Err") == 0 && v->len >= 1) {
                        KeelVal msgv = v->items[0];
                        if (msgv.tag == KEEL_VAL_OBJ && msgv.payload != 0) {
                            KeelObjHdr *mh = keel_val_as_obj(msgv);
                            if (mh->kind == KEEL_OBJ_STRING) {
                                KeelObjString *ms = (KeelObjString *)mh;
                                if (ms->len > 0) fwrite(ms->data, 1, ms->len, stderr);
                                fputc('\n', stderr);
                                fflush(stderr);
                            }
                        }
                        exit_code = 1;
                        break;
                    }
                }
            }
            fprintf(stderr, "CLI entry returned invalid Result[Unit, String] value\n");
            exit_code = 1;
            break;
        }
        default:
            exit_code = 1;
            break;
        }
    }

    if (rt->prof) {
        char prof_err[256];
        prof_err[0] = '\0';
        if (!keel_prof_finish(rt, prof_err, sizeof(prof_err))) {
            fprintf(stderr, "%s\n", prof_err[0] ? prof_err : "failed writing profile output");
            exit_code = 2;
        }
    }

    if (gc_stats) {
        keel_gc_print_stats(rt, stderr);
    }

    keel_rt_destroy(rt);
    return exit_code;
}

int keel_rt_main(const KeelModule *mod, int argc, char **argv) {
    return keel_rt_main_cli(mod, "main", KEEL_CLI_RET_EVAL, argc, argv);
}
