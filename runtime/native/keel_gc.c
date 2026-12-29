#include "keel_rt_internal.h"

#define KEEL_DEFAULT_NURSERY_BYTES (32u * 1024u * 1024u)
#define KEEL_STRESS_NURSERY_BYTES  (256u * 1024u)
#define KEEL_DEFAULT_MAJOR_BYTES   (64u * 1024u * 1024u)
#define KEEL_DEFAULT_STACK_ARENA_BYTES (256u * 1024u)
#define KEEL_ARENA_MAX_CHUNK_BYTES     (64u * 1024u * 1024u)
#define KEEL_LARGE_OBJ_BYTES       (256u * 1024u)
#define KEEL_MIN_HEAP_BYTES        1024u

static size_t parse_env_size(const char *name, size_t fallback) {
    const char *val = getenv(name);
    if (!val || !val[0]) return fallback;
    unsigned char c0 = (unsigned char)val[0];
    if (c0 < '0' || c0 > '9') return fallback;
    errno = 0;
    char *end = NULL;
    unsigned long long parsed = strtoull(val, &end, 10);
    if (errno != 0 || !end || *end != '\0' || parsed == 0 || parsed > (unsigned long long)SIZE_MAX) {
        return fallback;
    }
    if (parsed < KEEL_MIN_HEAP_BYTES) return KEEL_MIN_HEAP_BYTES;
    return (size_t)parsed;
}

static uint64_t hash_cstr(const char *s) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= (uint64_t)(*p);
        h *= 0x100000001b3ULL;
    }
    return h;
}

static void init_fn_table(KeelRt *rt, const KeelModule *mod) {
    size_t cap = 16;
    size_t need = (size_t)(mod ? mod->fn_count : 0) * 2 + 8;
    while (cap < need) cap *= 2;
    rt->fn_table = (KeelFnHashEntry *)calloc(cap, sizeof(KeelFnHashEntry));
    if (!rt->fn_table) abort();
    rt->fn_table_cap = cap;
    if (!mod) return;
    for (int32_t i = 0; i < mod->fn_count; i++) {
        const char *name = mod->fns[i].name;
        if (!name) continue;
        size_t mask = cap - 1;
        size_t slot = (size_t)hash_cstr(name) & mask;
        while (rt->fn_table[slot].name != NULL) {
            slot = (slot + 1) & mask;
        }
        rt->fn_table[slot].name = name;
        rt->fn_table[slot].fn_id = i;
    }
}

int32_t keel_find_fn_by_name(const KeelRt *rt, const char *name) {
    if (!rt || !rt->fn_table || !name) return -1;
    size_t mask = rt->fn_table_cap - 1;
    size_t slot = (size_t)hash_cstr(name) & mask;
    while (rt->fn_table[slot].name != NULL) {
        if (strcmp(rt->fn_table[slot].name, name) == 0) {
            return rt->fn_table[slot].fn_id;
        }
        slot = (slot + 1) & mask;
    }
    return -1;
}

KeelRt *keel_rt_create(const KeelModule *mod, int32_t max_call_depth, bool gc_stats) {
    KeelRt *rt = (KeelRt *)calloc(1, sizeof(KeelRt));
    if (!rt) abort();
    rt->mod = mod;
    rt->max_call_depth = max_call_depth > 0 ? max_call_depth : 512;
    rt->gc_stats_enabled = gc_stats;
    const char *stress = getenv("KEEL_GC_STRESS");
    rt->gc_stress_enabled = stress && strcmp(stress, "1") == 0;
    keel_rt_sync_ticks_needed(rt);
#ifdef KEEL_DEBUG_GC
    const char *shadow = getenv("KEEL_GC_SHADOW_CHECK");
    rt->gc_shadow_check_enabled = shadow && strcmp(shadow, "1") == 0;
#endif
    rt->backtrace_enabled = true;
    rt->next_task_id = 1;

    rt->nursery_cap = parse_env_size("KEEL_GC_NURSERY_BYTES",
                                     rt->gc_stress_enabled ? KEEL_STRESS_NURSERY_BYTES : KEEL_DEFAULT_NURSERY_BYTES);
    rt->nursery_base = (uint8_t *)malloc(rt->nursery_cap);
    if (!rt->nursery_base) abort();
    rt->hdr.nursery_cur = rt->nursery_base;
    keel_rt_sync_nursery_limit(rt);

    rt->major_min_threshold = parse_env_size("KEEL_GC_MAJOR_BYTES", KEEL_DEFAULT_MAJOR_BYTES);
    rt->major_threshold = rt->major_min_threshold;

    /* Policy-based heap arena (KEEL_GC_POLICY=arena, optional KEEL_GC_ARENA_MAX_BYTES).
     * KEEL_GC_STRESS=1 always forces generational GC to exercise moving-GC invariants. */
    rt->arena_total_bytes = rt->nursery_cap;
    rt->gc_stats.arena_bytes_reserved = rt->nursery_cap;
    const char *gc_policy = getenv("KEEL_GC_POLICY");
    if (!rt->gc_stress_enabled && gc_policy && strcmp(gc_policy, "arena") == 0) {
        rt->gc_policy_arena = true;
        const char *arena_max_env = getenv("KEEL_GC_ARENA_MAX_BYTES");
        if (arena_max_env && arena_max_env[0] != '\0' && strcmp(arena_max_env, "0") != 0) {
            rt->arena_max_bytes = parse_env_size("KEEL_GC_ARENA_MAX_BYTES", 0);
        }
    }

    /* INV-062: KEEL_GC_STACK_ARENA=0 disables the scoped stack arena (A/B runs). */
    rt->stack_arena_epoch = 1;
    rt->bb_scratch_owner_arena_off = SIZE_MAX;
    const char *arena_env = getenv("KEEL_GC_STACK_ARENA");
    if (!(arena_env && strcmp(arena_env, "0") == 0)) {
        size_t cap = parse_env_size("KEEL_GC_STACK_ARENA_BYTES", KEEL_DEFAULT_STACK_ARENA_BYTES);
        rt->stack_arena_cap = cap & ~(size_t)7u;
        rt->stack_arena_base = (uint8_t *)malloc(rt->stack_arena_cap);
        if (!rt->stack_arena_base) abort();
    }
    init_fn_table(rt, mod);

    if (mod && mod->const_count > 0) {
        rt->const_count = mod->const_count;
        rt->consts = (KeelVal *)calloc((size_t)mod->const_count, sizeof(KeelVal));
        rt->const_states = (uint8_t *)calloc((size_t)mod->const_count, sizeof(uint8_t));
        if (!rt->consts || !rt->const_states) abort();
    }
    rt->next_wait_gen = 1u;
    rt->call_gen = 1u;
    rt->inbox = keel_mpsc_create();
    rt->wake = keel_shard_wake_create();
    keel_mpsc_set_wake(rt->inbox, rt->wake);
    KeelExecState *exec = keel_exec_create();
    exec->root_rt = rt;
    if (rt->gc_policy_arena && rt->arena_max_bytes > 0) {
        exec->arena_max_bytes = rt->arena_max_bytes;
        exec->arena_total_bytes = rt->arena_total_bytes;
    }
    keel_exec_attach_rt(exec, rt);
    keel_exec_detach_rt(exec); /* Transfer ownership strictly to rt */
    return rt;
}

void keel_gc_free_task_aux(KeelObjTask *task) {
    if (!task) return;
    KeelFrame *f = task->top_frame;
    while (f) {
        if (f->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
            keel_mutex_unlock_abandoned((KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]));
        } else if (f->kind == KEEL_FRAME_CONT_ASYNC_SCOPE) {
            if (f->cont_pool_owned) {
                keel_pool_shutdown(f->cont_pool_owned);
                keel_pool_release(f->cont_pool_owned);
                f->cont_pool_owned = NULL;
            }
            if (f->cont_pool_prev) {
                keel_pool_release(f->cont_pool_prev);
                f->cont_pool_prev = NULL;
            }
        }
        KeelFrame *parent = f->parent;
        keel_frame_free(f);
        f = parent;
    }
    task->top_frame = NULL;
    if (task->active_pool) {
        keel_pool_release(task->active_pool);
        task->active_pool = NULL;
    }
    if (task->active_wait) {
        KeelWaitToken *tok = task->active_wait;
        task->active_wait = NULL;
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_unlink_waiter(tok);
        keel_token_release(tok);
    }
    if (task->prof_depths) {
        keel_prof_free_task_depths(task->prof_depths);
        task->prof_depths = NULL;
    }
    if (task->shared) {
        KeelSharedTask *st = task->shared;
        task->shared = NULL;
        if (!task->is_remote_proxy) {
            keel_shared_task_abandon(st);
        }
        keel_shared_release(&st->hdr);
    }
}

void keel_gc_free_channel_aux(KeelObjChannel *ch) {
    if (!ch) return;
    if (ch->shared) {
        KeelSharedChannel *sc = ch->shared;
        ch->shared = NULL;
        keel_shared_release(&sc->hdr);
    }
}

void keel_gc_free_atomic_aux(KeelObjAtomic *a) {
    if (!a) return;
    if (a->shared) {
        KeelSharedAtomic *sa = a->shared;
        a->shared = NULL;
        keel_shared_release(&sa->hdr);
    }
}

static size_t old_large_bucket(size_t sz) {
    size_t b = 0;
    size_t x = (sz - 1u) >> 9;
    while (x > 0 && b + 1u < KEEL_OLD_LARGE_BUCKETS) {
        x >>= 1;
        b++;
    }
    return b;
}

static size_t old_large_pool_limit(const KeelRt *rt) {
    size_t base = rt->major_min_threshold;
    if (base > KEEL_OLD_LARGE_POOL_CAP / 2u) return KEEL_OLD_LARGE_POOL_CAP;
    return base * 2u;
}

static void old_large_pool_drain_list(KeelRt *rt, KeelObjHdr *cur) {
    while (cur) {
        KeelObjHdr *next = cur->gc_next;
        rt->old_large_pool_bytes -= cur->obj_size;
        free(cur);
        cur = next;
    }
}

static void old_large_pool_drain(KeelRt *rt) {
    if (!rt) return;
    for (size_t b = 0; b < KEEL_OLD_LARGE_BUCKETS; b++) {
        rt->old_large_bucket_hits[b] = 0u;
        KeelObjHdr *cur = rt->old_large_freelist[b];
        if (cur) {
            rt->old_large_freelist[b] = NULL;
            old_large_pool_drain_list(rt, cur);
        }
    }
}

/* Bound each bucket's retained idle blocks to its hit count since the last
 * major GC, preventing a single hit from pinning unrelated cached blocks. */
static void old_large_pool_trim_unused(KeelRt *rt) {
    if (!rt) return;
    for (size_t b = 0; b < KEEL_OLD_LARGE_BUCKETS; b++) {
        uint32_t keep = rt->old_large_bucket_hits[b];
        rt->old_large_bucket_hits[b] = 0u;
        KeelObjHdr **cursor = &rt->old_large_freelist[b];
        while (*cursor && keep > 0u) {
            cursor = &(*cursor)->gc_next;
            keep--;
        }
        if (*cursor) {
            KeelObjHdr *excess = *cursor;
            *cursor = NULL;
            old_large_pool_drain_list(rt, excess);
        }
    }
}

static KeelObjHdr *old_raw_alloc(KeelRt *rt, size_t sz, bool *from_slab) {
    if (rt && rt->worker_id == 0 && sz >= sizeof(KeelObjHdr) &&
        sz <= KEEL_OLD_SLAB_MAX_BYTES && (sz & 7u) == 0) {
        size_t cls = sz >> 3;
        KeelObjHdr *obj = rt->old_freelist[cls];
        if (obj) {
            rt->old_freelist[cls] = obj->gc_next;
            *from_slab = true;
            return obj;
        }
        KeelOldSlabChunk *chunk = rt->old_slabs;
        if (!chunk || sz > chunk->cap - chunk->used) {
            size_t hdr_sz = (sizeof(KeelOldSlabChunk) + 7u) & ~(size_t)7u;
            chunk = (KeelOldSlabChunk *)malloc(hdr_sz + KEEL_OLD_SLAB_CHUNK_SZ);
            if (!chunk && rt->old_large_pool_bytes != 0) {
                old_large_pool_drain(rt);
                chunk = (KeelOldSlabChunk *)malloc(hdr_sz + KEEL_OLD_SLAB_CHUNK_SZ);
            }
            if (!chunk) abort();
            chunk->next = rt->old_slabs;
            chunk->used = 0;
            chunk->cap = KEEL_OLD_SLAB_CHUNK_SZ;
            chunk->align_pad = 0;
            rt->old_slabs = chunk;
        }
        size_t hdr_sz = (sizeof(KeelOldSlabChunk) + 7u) & ~(size_t)7u;
        uint8_t *base = (uint8_t *)chunk + hdr_sz;
        obj = (KeelObjHdr *)(base + chunk->used);
        chunk->used += sz;
        *from_slab = true;
        return obj;
    }
    if (rt && rt->worker_id == 0 && !rt->gc_stress_enabled &&
        sz > KEEL_OLD_SLAB_MAX_BYTES && sz <= KEEL_OLD_LARGE_MAX_BYTES && (sz & 7u) == 0) {
        size_t bkt = old_large_bucket(sz);
        KeelObjHdr **prev = &rt->old_large_freelist[bkt];
        for (int probe = 0; *prev && probe < 16; probe++, prev = &(*prev)->gc_next) {
            KeelObjHdr *cand = *prev;
            if (cand->obj_size == sz) {
                *prev = cand->gc_next;
                cand->gc_next = NULL;
                rt->old_large_pool_bytes -= sz;
                if (rt->old_large_bucket_hits[bkt] < UINT32_MAX) {
                    rt->old_large_bucket_hits[bkt]++;
                }
                *from_slab = false;
                return cand;
            }
        }
    }
    *from_slab = false;
    KeelObjHdr *obj = (KeelObjHdr *)malloc(sz);
    if (!obj && rt && rt->worker_id == 0 && rt->old_large_pool_bytes != 0) {
        old_large_pool_drain(rt);
        obj = (KeelObjHdr *)malloc(sz);
    }
    if (!obj) abort();
    return obj;
}

static void free_old_obj_aux(KeelObjHdr *obj) {
    if (obj->kind == KEEL_OBJ_TASK) {
        keel_gc_free_task_aux((KeelObjTask *)obj);
    } else if (obj->kind == KEEL_OBJ_CHANNEL) {
        keel_gc_free_channel_aux((KeelObjChannel *)obj);
    } else if (obj->kind == KEEL_OBJ_MUTEX) {
        keel_gc_free_mutex_aux((KeelObjMutex *)obj);
    } else if (obj->kind == KEEL_OBJ_ATOMIC) {
        keel_gc_free_atomic_aux((KeelObjAtomic *)obj);
    } else if (obj->kind == KEEL_OBJ_SCOPE) {
        keel_gc_free_scope_aux((KeelObjScope *)obj);
    }
}

static void free_old_obj(KeelRt *rt, KeelObjHdr *obj) {
    free_old_obj_aux(obj);
    if (rt && obj->reserved2 == KEEL_OLD_SLAB_TAG) {
        size_t sz = obj->obj_size;
        size_t cls = sz >> 3;
        if (rt->worker_id != 0 || cls >= KEEL_OLD_SLAB_CLASSES || (sz & 7u) != 0) abort();
#ifdef KEEL_DEBUG_GC
        if (sz > sizeof(KeelObjHdr)) {
            memset((uint8_t *)obj + sizeof(KeelObjHdr), 0xDD, sz - sizeof(KeelObjHdr));
        }
#endif
        obj->kind = 0xDEu;
        obj->flags = 0xDEu;
        obj->gc_next = rt->old_freelist[cls];
        rt->old_freelist[cls] = obj;
        return;
    }
    if (rt && rt->worker_id == 0 && !rt->gc_stress_enabled && obj->reserved2 == 0u) {
        size_t sz = obj->obj_size;
        size_t limit = old_large_pool_limit(rt);
        if (sz > KEEL_OLD_SLAB_MAX_BYTES && sz <= KEEL_OLD_LARGE_MAX_BYTES &&
            (sz & 7u) == 0 && rt->old_large_pool_bytes <= limit &&
            sz <= limit - rt->old_large_pool_bytes) {
            size_t bkt = old_large_bucket(sz);
#ifdef KEEL_DEBUG_GC
            if (sz > sizeof(KeelObjHdr)) {
                memset((uint8_t *)obj + sizeof(KeelObjHdr), 0xDD, sz - sizeof(KeelObjHdr));
            }
#endif
            obj->kind = 0xDEu;
            obj->flags = 0xDEu;
            obj->gc_next = rt->old_large_freelist[bkt];
            rt->old_large_freelist[bkt] = obj;
            rt->old_large_pool_bytes += sz;
            return;
        }
    }
    free(obj);
}

static void arena_free_retired_chunks(KeelRt *rt) {
    if (!rt) return;
    KeelArenaChunk *c = rt->arena_chunks;
    while (c) {
        KeelArenaChunk *next = c->next;
        free(c->base);
        free(c);
        c = next;
    }
    rt->arena_chunks = NULL;
    rt->arena_chunk_count = 0;
    rt->arena_total_bytes = rt->nursery_cap;
}

bool keel_gc_arena_grow(KeelRt *rt, size_t min_bytes) {
    if (!rt || !rt->gc_policy_arena || rt->worker_id != 0 || rt->gc_stress_enabled) {
        return false;
    }
    size_t next_cap = rt->nursery_cap;
    if (next_cap < KEEL_ARENA_MAX_CHUNK_BYTES) {
        size_t doubled = (next_cap <= SIZE_MAX / 2u) ? (next_cap * 2u) : KEEL_ARENA_MAX_CHUNK_BYTES;
        next_cap = doubled > KEEL_ARENA_MAX_CHUNK_BYTES ? KEEL_ARENA_MAX_CHUNK_BYTES : doubled;
    }
    if (min_bytes > next_cap) {
        size_t aligned = 0;
        if (!keel_gc_checked_align8(min_bytes, &aligned)) return false;
        next_cap = aligned;
    }
    if (rt->arena_max_bytes > 0 &&
        (next_cap > rt->arena_max_bytes || rt->arena_total_bytes > rt->arena_max_bytes - next_cap)) {
        return false;
    }
    bool reserved_exec = false;
    if (rt->exec && rt->exec->arena_max_bytes > 0) {
        size_t cur = keel_atomic_load_size(&rt->exec->arena_total_bytes);
        for (;;) {
            if (next_cap > rt->exec->arena_max_bytes || cur > rt->exec->arena_max_bytes - next_cap) {
                return false;
            }
            if (keel_atomic_cas_size(&rt->exec->arena_total_bytes, &cur, cur + next_cap)) {
                reserved_exec = true;
                break;
            }
        }
    }
    KeelArenaChunk *node = (KeelArenaChunk *)malloc(sizeof(KeelArenaChunk));
    if (!node) {
        if (reserved_exec) {
            size_t cur = keel_atomic_load_size(&rt->exec->arena_total_bytes);
            while (cur >= next_cap && !keel_atomic_cas_size(&rt->exec->arena_total_bytes, &cur, cur - next_cap)) {}
        }
        return false;
    }
    uint8_t *next_base = (uint8_t *)malloc(next_cap);
    if (!next_base) {
        if (reserved_exec) {
            size_t cur = keel_atomic_load_size(&rt->exec->arena_total_bytes);
            while (cur >= next_cap && !keel_atomic_cas_size(&rt->exec->arena_total_bytes, &cur, cur - next_cap)) {}
        }
        free(node);
        return false;
    }
    node->base = rt->nursery_base;
    node->cap = rt->nursery_cap;
    node->next = rt->arena_chunks;
    rt->arena_chunks = node;
    rt->arena_chunk_count++;
    rt->nursery_base = next_base;
    rt->nursery_cap = next_cap;
    rt->hdr.nursery_cur = next_base;
    keel_rt_sync_nursery_limit(rt);
    rt->arena_total_bytes += next_cap;
    rt->gc_stats.arena_chunks_allocated++;
    if (rt->arena_total_bytes > rt->gc_stats.arena_bytes_reserved) {
        rt->gc_stats.arena_bytes_reserved = rt->arena_total_bytes;
    }
    return true;
}

void keel_rt_destroy(KeelRt *rt) {
    if (!rt) return;
    rt->tearing_down = 1u;
    if (!rt->is_worker_shard && rt->exec && rt->exec->root_rt == rt) {
        keel_exec_shutdown_workers(rt->exec);
    }
    if (rt->prof) {
        keel_prof_destroy(rt->prof);
        rt->prof = NULL;
    }
    /* Close & drain cross-shard MPSC inbox before releasing local tokens/tasks */
    if (rt->inbox) {
        keel_mpsc_close_and_drain(rt->inbox);
    }
    /* Free any pending ready-queue tokens that haven't been consumed */
    if (rt->ready_buf) {
        for (size_t i = 0; i < rt->ready_len; i++) {
            size_t idx = (rt->ready_head + i) % rt->ready_cap;
            if (rt->ready_buf[idx].token) {
                keel_token_unlink_waiter(rt->ready_buf[idx].token);
                keel_token_release(rt->ready_buf[idx].token);
                rt->ready_buf[idx].token = NULL;
            }
        }
        free(rt->ready_buf);
    }

    KeelObjHdr *cur = rt->old_head;
    while (cur) {
        KeelObjHdr *next = cur->gc_next;
        free_old_obj_aux(cur);
        if (cur->reserved2 != KEEL_OLD_SLAB_TAG) {
            free(cur);
        }
        cur = next;
    }
    KeelOldSlabChunk *chunk = rt->old_slabs;
    while (chunk) {
        KeelOldSlabChunk *next = chunk->next;
        free(chunk);
        chunk = next;
    }
    rt->old_slabs = NULL;
    old_large_pool_drain(rt);

    if (rt->inbox) {
        keel_mpsc_release(rt->inbox);
        rt->inbox = NULL;
    }
    if (rt->wake) {
        keel_shard_wake_stop(rt->wake);
        keel_shard_wake_release(rt->wake);
        rt->wake = NULL;
    }
    keel_frame_pool_destroy(rt);
    keel_wait_pool_destroy(rt);
    keel_reactor_destroy(rt);
    free(rt->stdin_buf);
    keel_host_release_locks(rt);
    arena_free_retired_chunks(rt);
    free(rt->nursery_base);
    free(rt->stack_arena_base);
    free(rt->bb_scratch);
    rt->bb_scratch = NULL;
    rt->bb_scratch_cap = 0;
    rt->bb_scratch_owner = NULL;
    rt->bb_scratch_owner_arena_off = SIZE_MAX;
    free(rt->remset);
    free(rt->worklist);
    free(rt->temp_roots);
    for (size_t i = 0; i < rt->output_count; i++) {
        free(rt->outputs[i].data);
    }
    free(rt->outputs);
    free(rt->traces);
    free(rt->consts);
    free(rt->const_states);
    free(rt->fn_table);
    KeelExecState *exec = rt->exec;
    rt->exec = NULL;
    if (exec) keel_exec_detach_rt(exec);
    free(rt);
}

void keel_gc_print_stats(const KeelRt *rt, FILE *out) {
    if (!rt || !out) return;
    fprintf(out,
            "[keel-gc] minor_gcs=%" PRIu64 " major_gcs=%" PRIu64
            " young_allocs=%" PRIu64 " young_bytes=%" PRIu64
            " old_direct_allocs=%" PRIu64
            " promoted_objs=%" PRIu64 " promoted_bytes=%" PRIu64
            " old_live_objs=%zu old_live_bytes=%zu"
            " major_swept_objs=%" PRIu64 " major_swept_bytes=%" PRIu64
            " write_barriers=%" PRIu64,
            rt->gc_stats.minor_gcs,
            rt->gc_stats.major_gcs,
            rt->gc_stats.young_allocs,
            rt->gc_stats.young_bytes,
            rt->gc_stats.old_direct_allocs,
            rt->gc_stats.promoted_objs,
            rt->gc_stats.promoted_bytes,
            rt->old_count,
            rt->old_bytes,
            rt->gc_stats.major_swept_objs,
            rt->gc_stats.major_swept_bytes,
            rt->gc_stats.write_barriers);
#ifdef KEEL_DEBUG_GC
    if (rt->gc_shadow_check_enabled) fprintf(out, " shadow_checks=%" PRIu64, rt->gc_shadow_checks);
#endif
    fprintf(out,
            " stack_arena_allocs=%" PRIu64 " stack_arena_bytes=%" PRIu64
            " stack_arena_fallbacks=%" PRIu64 " peak_stack_arena_bytes=%" PRIu64,
            rt->gc_stats.stack_arena_allocs,
            rt->gc_stats.stack_arena_bytes,
            rt->gc_stats.stack_arena_fallbacks,
            rt->gc_stats.peak_stack_arena_bytes);
    if (rt->gc_policy_arena || rt->gc_stats.arena_chunks_allocated > 0) {
        fprintf(out,
                " policy=arena arena_chunks=%" PRIu64 " arena_bytes=%" PRIu64,
                rt->gc_stats.arena_chunks_allocated,
                rt->gc_stats.arena_bytes_reserved);
    }
    fputc('\n', out);
}

/* ============================================================================
 * Remembered Set & Worklist Helpers
 * ============================================================================ */

static void grow_ptrs(KeelObjHdr ***items, size_t *cap) {
    size_t new_cap = *cap ? *cap * 2 : 128;
    if (new_cap <= *cap || new_cap > SIZE_MAX / sizeof(**items)) abort();
    KeelObjHdr **next = realloc(*items, new_cap * sizeof(*next));
    if (!next) abort();
    *items = next;
    *cap = new_cap;
}

void keel_gc_write_barrier_obj(KeelRt *rt, KeelObjHdr *owner, KeelObjHdr *child) {
    if (rt->worker_id != 0 && owner != NULL && owner->reserved != rt->worker_id) {
        abort();
    }
    KeelGcCoreRemset set = { rt->remset, rt->remset_count, rt->remset_cap };
    int result = keel_gc_core_write_barrier(&set, owner, child);
    if (result < 0) {
        grow_ptrs(&set.entries, &set.cap);
        result = keel_gc_core_write_barrier(&set, owner, child);
        if (result != 1) abort();
        rt->remset = set.entries;
        rt->remset_cap = set.cap;
    }
    if (result == 1) {
        rt->remset_count = set.count;
        rt->gc_stats.write_barriers++;
    }
}

/* ============================================================================
 * Object tracing. The same ordered slot walk drives both collectors and the
 * debug graph snapshot. A snapshot records edges without following them yet.
 * ============================================================================ */

#ifdef KEEL_DEBUG_GC
typedef struct ShadowGraph ShadowGraph;
static void shadow_edge(ShadowGraph *g, KeelObjHdr *obj);
static void shadow_word(ShadowGraph *g, int64_t word);
static void shadow_bytes(ShadowGraph *g, const void *bytes, size_t len);

#define SCALAR(x) do { if (trace->shadow) shadow_word(trace->shadow, (int64_t)(x)); } while (0)
#define CONTENTS(p, n) do { if (trace->shadow) shadow_bytes(trace->shadow, (p), (n)); } while (0)
#define NAME(s) do { if (trace->shadow) shadow_word(trace->shadow, (s) ? (int64_t)hash_cstr(s) : 0); } while (0)
#else
#define SCALAR(x) ((void)0)
#define CONTENTS(p, n) ((void)0)
#define NAME(s) ((void)0)
#endif

typedef struct GcTrace {
    KeelRt *rt;
    KeelGcCoreWorklist wl;
    KeelGcCoreOldList old;
    uint16_t worker_id;
    bool marking;
    /* Stack-arena range: pointers into it are never traced (INV-062). */
    uintptr_t arena_lo;
    size_t arena_cap;
#ifdef KEEL_DEBUG_GC
    ShadowGraph *shadow;
#endif
} GcTrace;

static GcTrace begin_trace(KeelRt *rt, bool marking) {
    GcTrace trace = {
        .rt = rt,
        .wl = { rt->worklist, 0, 0, rt->worklist_cap },
        .old = { rt->old_head, rt->old_count, rt->old_bytes },
        .worker_id = rt->worker_id,
        .marking = marking,
        .arena_lo = (uintptr_t)rt->stack_arena_base,
        .arena_cap = rt->stack_arena_cap
    };
    return trace;
}

static void end_trace(KeelRt *rt, const GcTrace *trace) {
    rt->worklist = trace->wl.items;
    rt->worklist_cap = trace->wl.cap;
    rt->old_head = trace->old.head;
    rt->old_count = trace->old.count;
    rt->old_bytes = trace->old.bytes;
}

static inline void visit_ptr(GcTrace *trace, KeelObjHdr **slot, KeelGcCoreFatHandle *handle) {
    /* Stack-arena objects never move, are never marked or swept, and may be
     * stale (a dead slot after BuilderFreeze or a frame/scope rewind). Their
     * children are scanned by the linear arena walk in visit_roots instead. */
    uintptr_t arena_off = (uintptr_t)*slot - trace->arena_lo;
    if (arena_off < trace->arena_cap) {
#ifdef KEEL_DEBUG_GC
        if (trace->shadow) shadow_word(trace->shadow, (int64_t)(arena_off ^ 0x5A5A0000u));
#endif
        return;
    }
#ifdef KEEL_DEBUG_GC
    if (trace->shadow) {
        shadow_edge(trace->shadow, *slot);
        return;
    }
#endif
    KeelGcCoreWorklist *wl = &trace->wl;
    if (trace->marking) {
        KeelObjHdr *target = *slot;
        if (target != NULL && target->reserved != trace->worker_id) {
            return;
        }
        if (keel_gc_core_mark_slot(target, wl) < 0) {
            grow_ptrs(&wl->items, &wl->cap);
            if (keel_gc_core_mark_slot(target, wl) != 1) abort();
        }
        return;
    }

    /* Pre-allocate copy only when target is a live un-forwarded young object
     * so keel_gc_core_forward_slot succeeds in a single call. */
    KeelObjHdr *target = handle ? handle->base_obj : *slot;
    KeelObjHdr *copy = NULL;
    bool from_slab = false;
    if (target != NULL && !(target->flags & (KEEL_GC_OLD | KEEL_GC_FORWARDED))) {
        if (wl->free_idx == wl->cap) grow_ptrs(&wl->items, &wl->cap);
        copy = old_raw_alloc(trace->rt, target->obj_size, &from_slab);
    }
    for (;;) {
        int result = handle
            ? keel_gc_core_rewrite_fat_handle(handle, copy, &trace->old, wl)
            : keel_gc_core_forward_slot(slot, copy, &trace->old, wl);
        if (result >= 0) {
            if (result == 1 && from_slab && copy != NULL) {
                copy->reserved2 = KEEL_OLD_SLAB_TAG;
            }
            return;
        }
        if (wl->free_idx == wl->cap) grow_ptrs(&wl->items, &wl->cap);
        if (!copy) {
            copy = old_raw_alloc(trace->rt, (*slot)->obj_size, &from_slab);
        }
    }
}

static inline void visit_val(GcTrace *trace, KeelVal *v) {
    SCALAR(v->tag);
    if (v->tag == KEEL_VAL_OBJ) {
        KeelObjHdr *old_p = keel_val_as_obj(*v);
        KeelObjHdr *p = old_p;
        visit_ptr(trace, &p, NULL);
        if (p != old_p) v->payload = (int64_t)(uintptr_t)p;
    } else {
        SCALAR(v->payload);
    }
}

#define VISIT_OBJ(T, field) do { \
    KeelObjHdr *_old_p = (KeelObjHdr *)(field); \
    KeelObjHdr *_p = _old_p; \
    visit_ptr(trace, &_p, NULL); \
    if (_p != _old_p) (field) = (T *)_p; \
} while (0)

static void visit_buffer(GcTrace *trace, KeelObjByteBuf **buf, size_t offset, size_t len) {
    /* Marshal typed buffer pointers without aliasing a runtime slice as
     * another struct. A builder describes the prefix [0, used). */
    KeelObjHdr *old_base = (KeelObjHdr *)*buf;
    KeelGcCoreFatHandle handle = { old_base, offset, len };
    SCALAR(handle.offset);
    SCALAR(handle.len);
    visit_ptr(trace, &handle.base_obj, &handle);
    if (handle.base_obj != old_base) *buf = (KeelObjByteBuf *)handle.base_obj;
}

static void visit_frame_chain(GcTrace *trace, KeelFrame *top) {
    for (KeelFrame *f = top; f != NULL; f = f->parent) {
        SCALAR(f->kind);
        SCALAR(f->fn_id);
        SCALAR(f->hdr.pc);
        SCALAR(f->hdr.slot_count);
        SCALAR(f->guard_count);
        for (int32_t i = 0; i < f->hdr.slot_count; i++) {
            visit_val(trace, &f->hdr.slots[i]);
        }
        visit_val(trace, &f->hdr.result);
        for (int32_t i = 0; i < f->guard_count; i++) {
            SCALAR(f->guards[i].kind);
            if (f->guards[i].kind == KEEL_GUARD_CLEANUP) {
                visit_val(trace, &f->guards[i].cleanup);
            }
        }
        VISIT_OBJ(KeelObjFailure, f->unwinding_failure);
    }
}

static void visit_task_fields(GcTrace *trace, KeelObjTask *t) {
    SCALAR(t->task_id);
    SCALAR((int64_t)(uintptr_t)t->shared);
    SCALAR(t->done);
    SCALAR(t->has_failure);
    SCALAR(t->launched);
    SCALAR(t->in_active_list);
    SCALAR(t->is_remote_proxy);
    VISIT_OBJ(KeelObjScope, t->scope);
    visit_val(trace, &t->outcome_val);
    VISIT_OBJ(KeelObjFailure, t->outcome_failure);
    VISIT_OBJ(KeelObjFailure, t->pending_cancel);
    visit_val(trace, &t->resume_val);
    VISIT_OBJ(KeelObjFailure, t->pending_panic);
    visit_frame_chain(trace, t->top_frame);
    if (t->active_wait) {
        VISIT_OBJ(KeelObjTask, t->active_wait->task);
    }
}

static void visit_obj_children(GcTrace *trace, KeelObjHdr *obj) {
    switch ((KeelObjKind)obj->kind) {
    case KEEL_OBJ_STRING:
        CONTENTS(((KeelObjString *)obj)->data, ((KeelObjString *)obj)->len);
        break;
    case KEEL_OBJ_BYTE_BUF:
        CONTENTS(((KeelObjByteBuf *)obj)->data, ((KeelObjByteBuf *)obj)->cap);
        break;
    case KEEL_OBJ_RANGE:
        SCALAR(((KeelObjRange *)obj)->start);
        SCALAR(((KeelObjRange *)obj)->stop);
        SCALAR(((KeelObjRange *)obj)->inclusive);
        break;
    case KEEL_OBJ_RAW_BUF:
        CONTENTS(((KeelObjRawBuf *)obj)->data, ((KeelObjRawBuf *)obj)->byte_len);
        break;
    case KEEL_OBJ_HASH_STATE:
        SCALAR(((KeelObjHashState *)obj)->state);
        break;
    case KEEL_OBJ_SIMD:
        SCALAR(((KeelObjSimd *)obj)->simd_kind);
        SCALAR(((KeelObjSimd *)obj)->lo);
        SCALAR(((KeelObjSimd *)obj)->hi);
        break;
    case KEEL_OBJ_BYTES: {
        KeelObjBytes *o = (KeelObjBytes *)obj;
        visit_buffer(trace, &o->buf, o->start, o->len);
        break;
    }
    case KEEL_OBJ_SLICE: {
        KeelObjSlice *o = (KeelObjSlice *)obj;
        visit_buffer(trace, &o->buf, o->start, o->len);
        break;
    }
    case KEEL_OBJ_BYTE_BUILDER: {
        KeelObjByteBuilder *o = (KeelObjByteBuilder *)obj;
        if (o->buf != NULL && o->buf == trace->rt->bb_scratch) {
            SCALAR(0);
            SCALAR(o->used);
            CONTENTS(o->buf->data, o->used);
            break;
        }
        visit_buffer(trace, &o->buf, 0, o->used);
        break;
    }
    case KEEL_OBJ_VAL_ARRAY: {
        KeelObjValArray *o = (KeelObjValArray *)obj;
        SCALAR(o->cap);
        for (size_t i = 0; i < o->cap; i++) {
            visit_val(trace, &o->items[i]);
        }
        break;
    }
    case KEEL_OBJ_I64_ARRAY:
        SCALAR(((KeelObjI64Array *)obj)->cap);
        CONTENTS(((KeelObjI64Array *)obj)->items, ((KeelObjI64Array *)obj)->cap * sizeof(int64_t));
        break;
    case KEEL_OBJ_F64_ARRAY:
        SCALAR(((KeelObjF64Array *)obj)->cap);
        CONTENTS(((KeelObjF64Array *)obj)->items, ((KeelObjF64Array *)obj)->cap * sizeof(uint64_t));
        break;
    case KEEL_OBJ_FAILURE: {
        KeelObjFailure *o = (KeelObjFailure *)obj;
        SCALAR(o->at.start);
        SCALAR(o->at.stop);
        SCALAR(o->at.line);
        SCALAR(o->at.col);
        SCALAR(o->sup_len);
        SCALAR(o->bt_len);
        SCALAR(o->bt_omitted);
        VISIT_OBJ(KeelObjString, o->primary);
        VISIT_OBJ(KeelObjValArray, o->sup_msgs);
        VISIT_OBJ(KeelObjRawBuf, o->sup_spans);
        VISIT_OBJ(KeelObjRawBuf, o->bt_frames);
        break;
    }
    case KEEL_OBJ_TUPLE: {
        KeelObjTuple *o = (KeelObjTuple *)obj;
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->items[i]);
        }
        break;
    }
    case KEEL_OBJ_VARIANT: {
        KeelObjVariant *o = (KeelObjVariant *)obj;
        NAME(o->owner);
        NAME(o->tag);
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->items[i]);
        }
        break;
    }
    case KEEL_OBJ_RECORD: {
        KeelObjRecord *o = (KeelObjRecord *)obj;
        SCALAR(o->schema_id);
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->fields[i]);
        }
        break;
    }
    case KEEL_OBJ_CLASS: {
        KeelObjClass *o = (KeelObjClass *)obj;
        SCALAR(o->schema_id);
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->fields[i]);
        }
        break;
    }
    case KEEL_OBJ_LIST: {
        KeelObjList *o = (KeelObjList *)obj;
        SCALAR(o->len);
        SCALAR(o->elem_kind);
        VISIT_OBJ(KeelObjHdr, o->arr);
        break;
    }
    case KEEL_OBJ_TABLE_ENTRY:
        /* Legacy kind (15); never allocated by the flat SoA table runtime. */
        break;
    case KEEL_OBJ_TABLE: {
        KeelObjTable *o = (KeelObjTable *)obj;
        SCALAR(o->is_map);
        SCALAR(o->shared);
        SCALAR(o->key_kind);
        SCALAR(o->item_kind);
        SCALAR(o->bcap);
        SCALAR(o->bused);
        SCALAR(o->ecap);
        SCALAR(o->eused);
        SCALAR(o->free_head);
        SCALAR(o->ord_head);
        SCALAR(o->ord_tail);
        SCALAR(o->len);
        VISIT_OBJ(KeelObjRawBuf, o->meta);
        VISIT_OBJ(KeelObjHdr, o->keys);
        VISIT_OBJ(KeelObjHdr, o->items);
        break;
    }
    case KEEL_OBJ_MUTABLE: {
        KeelObjMutable *o = (KeelObjMutable *)obj;
        SCALAR(o->version);
        visit_val(trace, &o->inner);
        break;
    }
    case KEEL_OBJ_BUILDER: {
        KeelObjBuilder *o = (KeelObjBuilder *)obj;
        SCALAR(o->frozen);
        visit_val(trace, &o->inner);
        break;
    }
    case KEEL_OBJ_CELL: {
        KeelObjCell *o = (KeelObjCell *)obj;
        visit_val(trace, &o->val);
        break;
    }
    case KEEL_OBJ_CLOSURE: {
        KeelObjClosure *o = (KeelObjClosure *)obj;
        SCALAR(o->fn_id);
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->captures[i]);
        }
        break;
    }
    case KEEL_OBJ_EVIDENCE: {
        KeelObjEvidence *o = (KeelObjEvidence *)obj;
        NAME(o->owner);
        SCALAR(o->len);
        for (size_t i = 0; i < o->len; i++) {
            visit_val(trace, &o->deps[i]);
        }
        break;
    }
    case KEEL_OBJ_ATOMIC:
        SCALAR((int64_t)(uintptr_t)((KeelObjAtomic *)obj)->shared);
        break;
    case KEEL_OBJ_MUTEX:
        SCALAR((int64_t)(uintptr_t)((KeelObjMutex *)obj)->shared);
        break;
    case KEEL_OBJ_GUARD: {
        KeelObjGuard *o = (KeelObjGuard *)obj;
        VISIT_OBJ(KeelObjMutex, o->mutex);
        visit_val(trace, &o->val);
        SCALAR(o->local_dirty);
        break;
    }
    case KEEL_OBJ_CHANNEL:
        SCALAR((int64_t)(uintptr_t)((KeelObjChannel *)obj)->shared);
        break;
    case KEEL_OBJ_SCOPE: {
        KeelObjScope *o = (KeelObjScope *)obj;
        SCALAR(o->len);
        VISIT_OBJ(KeelObjValArray, o->tasks);
        SCALAR(o->is_imported);
        break;
    }
    case KEEL_OBJ_TASK: {
        visit_task_fields(trace, (KeelObjTask *)obj);
        break;
    }
    }
}

static void visit_roots(KeelRt *rt, GcTrace *trace, bool trace_active_task_fields) {
    if (rt->worker_id == 0) {
        for (int32_t i = 0; i < rt->const_count; i++) {
            visit_val(trace, &rt->consts[i]);
        }
    }
    for (size_t i = 0; i < rt->trace_count; i++) {
        visit_val(trace, &rt->traces[i]);
    }
    for (size_t i = 0; i < rt->temp_root_count; i++) {
        visit_val(trace, &rt->temp_roots[i]);
    }
    VISIT_OBJ(KeelObjFailure, rt->fatal_failure);
    VISIT_OBJ(KeelObjTask, rt->root_task);
    VISIT_OBJ(KeelObjTask, rt->current_task);

    for (KeelObjTask *t = rt->active_tasks_head; t != NULL; t = t->active_next) {
        KeelObjHdr *th = &t->hdr;
        visit_ptr(trace, &th, NULL);
        if (trace_active_task_fields) {
            /* Active tasks live in old gen and their frames are mutated directly
             * by compiled LLVM IR without write barriers; always scan them. */
            visit_task_fields(trace, t);
        }
    }

    if (rt->ready_buf) {
        for (size_t i = 0; i < rt->ready_len; i++) {
            size_t idx = (rt->ready_head + i) % rt->ready_cap;
            KeelReadyAction *act = &rt->ready_buf[idx];
            SCALAR(act->kind);
            VISIT_OBJ(KeelObjTask, act->task);
            visit_val(trace, &act->resume_val);
            VISIT_OBJ(KeelObjFailure, act->cancel_err);
            if (act->token) {
                VISIT_OBJ(KeelObjTask, act->token->task);
            }
        }
    }

    /* INV-062: every object in [0, stack_arena_used) is live by stack discipline.
     * Scan its children as roots in BOTH minor and major collections, because the
     * OLD|REMEMBERED header makes the write barrier a no-op for these owners. */
    for (size_t off = 0; off < rt->stack_arena_used;) {
        KeelObjHdr *obj = (KeelObjHdr *)(rt->stack_arena_base + off);
        SCALAR(obj->kind);
        visit_obj_children(trace, obj);
        off += obj->obj_size;
    }
}

#undef SCALAR
#undef CONTENTS
#undef NAME
#undef VISIT_OBJ

#ifdef KEEL_DEBUG_GC
/* Node zero represents the ordered root slots. Real objects get positive
 * pre-order IDs. Zero in an edge or in the address table denotes NULL. */
typedef struct ShadowNode {
    KeelObjHdr *obj;
    uint8_t kind;
    int64_t digest;
    size_t first, count;
    size_t parent, next;
} ShadowNode;

typedef struct ShadowEdge {
    KeelObjHdr *target;
    size_t id;
} ShadowEdge;

struct ShadowGraph {
    ShadowNode *nodes;
    ShadowEdge *edges;
    size_t *ids;
    size_t node_count, node_cap;
    size_t edge_count, edge_cap;
    size_t id_cap;
};

static void *shadow_grow(void *ptr, size_t *cap, size_t elem_size) {
    size_t next = *cap ? *cap * 2 : 32;
    if (next <= *cap || next > SIZE_MAX / elem_size) abort();
    void *items = realloc(ptr, next * elem_size);
    if (!items) abort();
    *cap = next;
    return items;
}

/* The visitor emits a whole node at a time. Children are numbered later,
 * on descent, so siblings cannot take IDs ahead of a child's descendants. */
static void shadow_edge(ShadowGraph *g, KeelObjHdr *obj) {
    if (g->edge_count == g->edge_cap) {
        g->edges = shadow_grow(g->edges, &g->edge_cap, sizeof(*g->edges));
    }
    g->edges[g->edge_count++] = (ShadowEdge){ obj, 0 };
}

static void shadow_word(ShadowGraph *g, int64_t word) {
    ShadowNode *node = &g->nodes[g->node_count - 1];
    node->digest = keel_fnv_word(node->digest, word);
}

static void shadow_bytes(ShadowGraph *g, const void *bytes, size_t len) {
    ShadowNode *node = &g->nodes[g->node_count - 1];
    node->digest = keel_fnv_write_bytes(node->digest, node->kind, bytes, len);
}

static size_t shadow_bucket(const ShadowGraph *g, const KeelObjHdr *obj) {
    size_t mask = g->id_cap - 1;
    size_t i = ((uintptr_t)obj >> 3) & mask;
    while (g->ids[i] && g->nodes[g->ids[i]].obj != obj) i = (i + 1) & mask;
    return i;
}

static size_t shadow_intern(ShadowGraph *g, KeelObjHdr *obj) {
    if (g->node_count >= g->id_cap / 2) {
        free(g->ids);
        g->id_cap = g->id_cap ? g->id_cap * 2 : 64;
        g->ids = calloc(g->id_cap, sizeof(*g->ids));
        if (!g->ids) abort();
        for (size_t i = 1; i < g->node_count; i++) {
            g->ids[shadow_bucket(g, g->nodes[i].obj)] = i;
        }
    }
    size_t bucket = shadow_bucket(g, obj);
    if (!g->ids[bucket]) g->ids[bucket] = g->node_count;
    return g->ids[bucket];
}

static void shadow_add_node(KeelRt *rt, ShadowGraph *g, size_t parent, KeelObjHdr *obj) {
    if (g->node_count == g->node_cap) {
        g->nodes = shadow_grow(g->nodes, &g->node_cap, sizeof(*g->nodes));
    }
    ShadowNode *node = &g->nodes[g->node_count++];
    *node = (ShadowNode){ .obj = obj, .kind = obj ? obj->kind : 0, .digest = KEEL_FNV_OFFSET,
                          .first = g->edge_count, .parent = parent };
    GcTrace trace = { .rt = rt, .worker_id = rt->worker_id, .shadow = g,
                      .arena_lo = (uintptr_t)rt->stack_arena_base,
                      .arena_cap = rt->stack_arena_cap };
    if (obj) {
        if (rt->worker_id != 0 && obj->reserved == 0) {
            /* Shared immutable parent old-gen leaf: verify exact pointer identity
             * without reading mutable OS-locked fields across concurrent workers. */
            shadow_word(g, (int64_t)(uintptr_t)obj);
        } else {
            shadow_word(g, (int64_t)obj->obj_size);
            visit_obj_children(&trace, obj);
        }
    } else {
        visit_roots(rt, &trace, false);
    }
    node->count = g->edge_count - node->first;
}

static ShadowGraph shadow_snapshot(KeelRt *rt, const char *phase, bool after) {
    ShadowGraph g = {0};
    if (!rt->gc_shadow_check_enabled) return g;
    shadow_add_node(rt, &g, 0, NULL);
    size_t id = 0;
    for (;;) {
        ShadowNode *node = &g.nodes[id];
        if (node->next == node->count) {
            if (id == 0) break;
            id = node->parent;
            continue;
        }
        size_t child = node->next++;
        ShadowEdge *edge = &g.edges[node->first + child];
        KeelObjHdr *obj = edge->target;
        if (!obj) continue;

        /* Reject stale nursery addresses before reading a poisoned header. */
        uintptr_t offset = (uintptr_t)obj - (uintptr_t)rt->nursery_base;
        if (offset < rt->nursery_cap && (after || offset >= keel_rt_nursery_used(rt))) {
            fprintf(stderr, "[keel-gc] %s node %zu child %zu: stale nursery pointer %p (+%" PRIuPTR ")\n",
                    phase, id, child, (void *)obj, offset);
            abort();
        }
        /* Stack-arena objects are valid non-nursery objects, but visit_ptr folds
         * them into their parent's digest (their children are root edges), so
         * one must never surface here as a graph edge (INV-062). */
        if (keel_stack_arena_contains(rt, obj)) {
            fprintf(stderr, "[keel-gc] %s node %zu child %zu: stack-arena pointer %p traced as edge\n",
                    phase, id, child, (void *)obj);
            abort();
        }
        if (obj->kind == 0xDEu || obj->flags == 0xDEu || (obj->flags & KEEL_GC_FORWARDED) ||
            (after && !(obj->flags & KEEL_GC_OLD))) {
            fprintf(stderr, "[keel-gc] %s node %zu child %zu: invalid object %p kind=%u flags=0x%02x\n",
                    phase, id, child, (void *)obj, (unsigned)obj->kind, (unsigned)obj->flags);
            abort();
        }
        if (rt->worker_id == 0) {
            if (obj->reserved != 0) {
                fprintf(stderr, "[keel-gc] %s node %zu child %zu: uncleared worker tag %u on %p\n",
                        phase, id, child, (unsigned)obj->reserved, (void *)obj);
                abort();
            }
        } else if (obj->reserved != rt->worker_id) {
            if (obj->reserved != 0 || !(obj->flags & KEEL_GC_OLD)) {
                fprintf(stderr, "[keel-gc] %s worker %u node %zu child %zu: entangled object %p owner=%u flags=0x%02x\n",
                        phase, (unsigned)rt->worker_id, id, child, (void *)obj,
                        (unsigned)obj->reserved, (unsigned)obj->flags);
                abort();
            }
        }
        edge->id = shadow_intern(&g, obj);
        if (edge->id == g.node_count) {
            size_t parent = id;
            id = edge->id;
            shadow_add_node(rt, &g, parent, obj);
        }
    }
    free(g.ids);
    g.ids = NULL;
    return g;
}

static void shadow_check(KeelRt *rt, ShadowGraph *before, const char *phase) {
    if (!rt->gc_shadow_check_enabled) return;
    ShadowGraph after = shadow_snapshot(rt, phase, true);
    if (before->node_count != after.node_count) {
        fprintf(stderr, "[keel-gc] %s reachable objects: %zu -> %zu\n",
                phase, before->node_count - 1, after.node_count - 1);
        abort();
    }
    for (size_t i = 0; i < after.node_count; i++) {
        const ShadowNode *a = &before->nodes[i], *b = &after.nodes[i];
        if (a->kind != b->kind || a->digest != b->digest || a->count != b->count) {
            fprintf(stderr, "[keel-gc] %s node %zu: kind %u -> %u, digest %" PRIx64 " -> %" PRIx64
                            ", children %zu -> %zu\n", phase, i, (unsigned)a->kind, (unsigned)b->kind,
                    (uint64_t)a->digest, (uint64_t)b->digest, a->count, b->count);
            abort();
        }
        for (size_t j = 0; j < a->count; j++) {
            size_t from = before->edges[a->first + j].id;
            size_t to = after.edges[b->first + j].id;
            if (from != to) {
                fprintf(stderr, "[keel-gc] %s node %zu child %zu: DFS id %zu -> %zu\n",
                        phase, i, j, from, to);
                abort();
            }
        }
    }
    free(before->nodes);
    free(before->edges);
    free(after.nodes);
    free(after.edges);
    rt->gc_shadow_checks++;
}
#endif

/* ============================================================================
 * Minor GC: Cheney Copying Nursery -> Old Generation
 * ============================================================================ */

static void keel_gc_minor_only(KeelRt *rt) {
    keel_gc_compact_top_frame_arena(rt);
#ifdef KEEL_DEBUG_GC
    ShadowGraph before = shadow_snapshot(rt, "before minor", false);
#endif
    KeelFrame *prof_saved = NULL;
    uint64_t prof_t0 = 0;
    uint64_t prom_objs_before = rt->gc_stats.promoted_objs;
    uint64_t prom_bytes_before = rt->gc_stats.promoted_bytes;
    if (rt->prof) {
        prof_t0 = keel_prof_gc_begin(rt, &prof_saved);
    }

    GcTrace trace = begin_trace(rt, false);

    /* 1. Scan all roots and active task frame stacks */
    visit_roots(rt, &trace, true);

    /* 2. Scan remembered set (old -> young pointers) and clear it */
    for (size_t i = 0; i < rt->remset_count; i++) {
        KeelObjHdr *old_obj = rt->remset[i];
        old_obj->flags &= (uint8_t)~KEEL_GC_REMEMBERED;
        visit_obj_children(&trace, old_obj);
    }
    rt->remset_count = 0;

    /* 3. Cheney BFS scan of newly promoted objects */
    KeelObjHdr *obj;
    while ((obj = keel_gc_core_cheney_next(&trace.wl)) != NULL) {
        visit_obj_children(&trace, obj);
    }
    rt->gc_stats.promoted_objs += trace.old.count - rt->old_count;
    rt->gc_stats.promoted_bytes += trace.old.bytes - rt->old_bytes;
    end_trace(rt, &trace);
    if (rt->old_bytes > rt->gc_stats.peak_old_bytes) {
        rt->gc_stats.peak_old_bytes = rt->old_bytes;
    }

    if (rt->gc_stress_enabled) {
        KeelGcCoreArena arena = { rt->nursery_base, rt->nursery_cap, keel_rt_nursery_used(rt) };
        keel_gc_core_poison_nursery(&arena, 0xDEu);
    }
    /* Any retired arena chunks have had all live objects evacuated to old gen. */
    if (rt->arena_chunks != NULL) {
        arena_free_retired_chunks(rt);
    }
    rt->hdr.nursery_cur = rt->nursery_base;
    keel_rt_sync_nursery_limit(rt);
    rt->gc_stats.minor_gcs++;
#ifdef KEEL_DEBUG_GC
    shadow_check(rt, &before, "after minor");
#endif

    if (rt->prof) {
        keel_prof_gc_end(rt, prof_saved, false, prof_t0,
                         rt->gc_stats.promoted_objs - prom_objs_before,
                         rt->gc_stats.promoted_bytes - prom_bytes_before);
    }
}

void keel_gc_evacuate_nursery(KeelRt *rt) {
    keel_gc_minor_only(rt);
}

void keel_gc_minor(KeelRt *rt) {
    keel_gc_minor_only(rt);
    if (rt->old_bytes >= rt->major_threshold) {
        keel_gc_major(rt);
    }
}

/* ============================================================================
 * Major GC: Mark-Sweep Old Generation
 * ============================================================================ */

void keel_gc_major(KeelRt *rt) {
    keel_gc_compact_top_frame_arena(rt);
#ifdef KEEL_DEBUG_GC
    ShadowGraph before = shadow_snapshot(rt, "before major", false);
#endif
    if (keel_rt_nursery_used(rt) > 0 || rt->remset_count > 0) {
        keel_gc_minor_only(rt);
    }

    KeelFrame *prof_saved = NULL;
    uint64_t prof_t0 = 0;
    uint64_t swept_objs_before = rt->gc_stats.major_swept_objs;
    uint64_t swept_bytes_before = rt->gc_stats.major_swept_bytes;
    if (rt->prof) {
        prof_t0 = keel_prof_gc_begin(rt, &prof_saved);
    }

    GcTrace trace = begin_trace(rt, true);
    visit_roots(rt, &trace, false);
    while (trace.wl.free_idx > 0) {
        KeelObjHdr *obj = trace.wl.items[--trace.wl.free_idx];
        visit_obj_children(&trace, obj);
    }

    old_large_pool_trim_unused(rt);

    KeelObjHdr **cursor = &trace.old.head;
    while (*cursor) {
        int advance;
        KeelObjHdr *dead = keel_gc_core_sweep_step(cursor, &trace.old, &advance);
        if (advance) cursor = &(*cursor)->gc_next;
        if (dead) free_old_obj(rt, dead);
    }
    rt->gc_stats.major_swept_objs += rt->old_count - trace.old.count;
    rt->gc_stats.major_swept_bytes += rt->old_bytes - trace.old.bytes;
    end_trace(rt, &trace);
    rt->gc_stats.major_gcs++;
#ifdef KEEL_DEBUG_GC
    shadow_check(rt, &before, "after major");
#endif
    size_t next_thresh = (rt->old_bytes <= SIZE_MAX / 2) ? (rt->old_bytes * 2) : SIZE_MAX;
    if (next_thresh < rt->major_min_threshold) {
        next_thresh = rt->major_min_threshold;
    }
    rt->major_threshold = next_thresh;

    if (rt->prof) {
        keel_prof_gc_end(rt, prof_saved, true, prof_t0,
                         rt->gc_stats.major_swept_objs - swept_objs_before,
                         rt->gc_stats.major_swept_bytes - swept_bytes_before);
    }
}

/* ============================================================================
 * Allocation Entrypoints
 * ============================================================================ */

KeelObjHdr *keel_gc_alloc_old(KeelRt *rt, KeelObjKind kind, size_t size) {
    size_t sz = 0;
    if (!keel_gc_checked_align8(size, &sz)) abort();
    if (rt->old_bytes >= rt->major_threshold) {
        bool defer_major = rt->gc_policy_arena && rt->worker_id == 0 && !rt->gc_stress_enabled &&
            (rt->arena_max_bytes == 0 ||
             (rt->old_bytes <= rt->arena_max_bytes &&
              rt->arena_total_bytes <= rt->arena_max_bytes - rt->old_bytes));
        if (defer_major) {
            rt->major_threshold = (rt->old_bytes <= SIZE_MAX / 2u) ? (rt->old_bytes * 2u) : SIZE_MAX;
        } else {
            keel_gc_major(rt);
        }
    }
    bool from_slab = false;
    KeelObjHdr *obj = old_raw_alloc(rt, sz, &from_slab);
#ifndef KEEL_DEBUG_GC
    if (kind == KEEL_OBJ_BYTE_BUF && sz >= sizeof(KeelObjByteBuf)) {
        /* Every KeelObjByteBuf allocator initializes [0, len) before exposure. */
        memset(obj, 0, sizeof(KeelObjByteBuf));
    } else
#endif
    {
        memset(obj, 0, sz);
    }
    obj->kind = (uint8_t)kind;
    obj->flags = KEEL_GC_OLD;
    obj->reserved = rt->worker_id;
    obj->reserved2 = from_slab ? KEEL_OLD_SLAB_TAG : 0u;
    obj->obj_size = sz;
    obj->gc_next = rt->old_head;
    rt->old_head = obj;

    rt->old_bytes += sz;
    if (rt->old_bytes > rt->gc_stats.peak_old_bytes) {
        rt->gc_stats.peak_old_bytes = rt->old_bytes;
    }
    rt->old_count++;
    rt->gc_stats.old_direct_allocs++;
    if (rt->prof) {
        keel_prof_record_alloc(rt, sz);
    }
    return obj;
}

static void maybe_grow_worker_nursery(KeelRt *rt, size_t need_bytes) {
    if (rt->worker_id == 0 || rt->gc_stress_enabled) return;
    if (rt->nursery_cap >= rt->worker_nursery_max) return;
    size_t target = rt->nursery_cap;
    while (target < rt->worker_nursery_max && target / 2 < need_bytes) {
        if (target > rt->worker_nursery_max / 2) {
            target = rt->worker_nursery_max;
            break;
        }
        target *= 2;
    }
    if (target == rt->nursery_cap && need_bytes <= rt->nursery_cap) {
        target = (rt->nursery_cap > rt->worker_nursery_max / 2)
            ? rt->worker_nursery_max
            : rt->nursery_cap * 2;
    }
    if (target <= rt->nursery_cap) return;
    uint8_t *nb = (uint8_t *)malloc(target);
    if (!nb) abort();
    free(rt->nursery_base);
    rt->nursery_base = nb;
    rt->nursery_cap = target;
    rt->hdr.nursery_cur = nb;
    keel_rt_sync_nursery_limit(rt);
}

static inline bool is_large_leaf_kind(KeelObjKind kind) {
    return kind == KEEL_OBJ_BYTE_BUF ||
           kind == KEEL_OBJ_STRING ||
           kind == KEEL_OBJ_RAW_BUF ||
           kind == KEEL_OBJ_I64_ARRAY ||
           kind == KEEL_OBJ_F64_ARRAY;
}

KeelObjHdr *keel_gc_alloc_young(KeelRt *rt, KeelObjKind kind, size_t size) {
    size_t sz = 0;
    if (!keel_gc_checked_align8(size, &sz)) abort();
    size_t used = keel_rt_nursery_used(rt);
    if (rt->gc_stress_enabled && used > 0) {
        keel_gc_minor(rt);
        used = 0;
    }
    size_t large_limit = rt->nursery_cap / 2;
    if (rt->worker_id == 0 && !rt->gc_stress_enabled &&
        is_large_leaf_kind(kind) &&
        rt->nursery_cap >= (4u * 1024u * 1024u) && large_limit > KEEL_LARGE_OBJ_BYTES) {
        large_limit = KEEL_LARGE_OBJ_BYTES;
    }
    if (sz > large_limit) {
        if (rt->worker_id != 0 && !rt->gc_stress_enabled && sz <= rt->worker_nursery_max / 2) {
            keel_gc_minor(rt);
            used = 0;
            maybe_grow_worker_nursery(rt, sz);
        } else {
            return keel_gc_alloc_old(rt, kind, sz);
        }
    }
    if (sz > rt->nursery_cap - used) {
        if (rt->gc_policy_arena && rt->worker_id == 0 && !rt->gc_stress_enabled &&
            keel_gc_arena_grow(rt, sz)) {
            used = 0;
        } else {
            keel_gc_minor(rt);
            used = 0;
            maybe_grow_worker_nursery(rt, sz);
        }
    }
    KeelGcCoreArena arena = { rt->nursery_base, rt->nursery_cap, used };
    KeelObjHdr *obj = NULL;
#ifndef KEEL_DEBUG_GC
    if (kind == KEEL_OBJ_BYTE_BUF && !rt->gc_stress_enabled && sz >= sizeof(KeelObjByteBuf)) {
        /* Every KeelObjByteBuf allocator initializes [0, len) before exposure. */
        KeelObjByteBuf *bb = (KeelObjByteBuf *)(rt->nursery_base + used);
        obj = &bb->hdr;
        obj->kind = (uint8_t)kind;
        obj->flags = 0;
        obj->reserved = rt->worker_id;
        obj->reserved2 = 0;
        obj->obj_size = sz;
        obj->gc_next = NULL;
        bb->cap = 0;
        arena.used = used + sz;
    } else
#endif
    {
        obj = keel_gc_core_nursery_alloc(&arena, (uint8_t)kind, sz);
        if (!obj) abort();
        obj->reserved = rt->worker_id;
    }
    rt->hdr.nursery_cur = rt->nursery_base + arena.used;
    keel_rt_sync_nursery_limit(rt);
    if (arena.used > rt->gc_stats.peak_nursery_bytes) {
        rt->gc_stats.peak_nursery_bytes = arena.used;
    }

    rt->gc_stats.young_allocs++;
    rt->gc_stats.young_bytes += sz;
    if (rt->prof) {
        keel_prof_record_alloc(rt, sz);
    }
    return obj;
}

void *keel_rt_alloc_young_slow(KeelRt *rt, int32_t kind, int32_t size) {
    if (!rt || size <= 0) abort();
    return (void *)keel_gc_alloc_young(rt, (KeelObjKind)kind, (size_t)size);
}

static size_t arena_obj_keep_end(const KeelRt *rt, size_t min_off, const KeelObjHdr *o) {
    uintptr_t off = (uintptr_t)o - (uintptr_t)rt->stack_arena_base;
    if (off < min_off || off >= rt->stack_arena_used) return min_off;
    size_t end = (size_t)off + o->obj_size;
    if (o->kind == KEEL_OBJ_BUILDER) {
        const KeelObjHdr *io = keel_val_as_obj(((const KeelObjBuilder *)o)->inner);
        if (io) {
            uintptr_t io_off = (uintptr_t)io - (uintptr_t)rt->stack_arena_base;
            if (io_off >= min_off && io_off < rt->stack_arena_used) {
                size_t io_end = (size_t)io_off + io->obj_size;
                if (io_end > end) end = io_end;
            }
        }
    }
    return end;
}

static bool arena_val_keep_end(const KeelRt *rt, size_t min_off, KeelVal v, size_t *keep) {
    const KeelObjHdr *o = keel_val_as_obj(v);
    if (!o) return true;
    size_t end = arena_obj_keep_end(rt, min_off, o);
    if (end > *keep) *keep = end;
    if (o->kind == KEEL_OBJ_CLOSURE) {
        const KeelObjClosure *cl = (const KeelObjClosure *)o;
        for (size_t k = 0; k < cl->len; k++) {
            const KeelObjHdr *c = keel_val_as_obj(cl->captures[k]);
            if (!c) continue;
            if (c->kind == KEEL_OBJ_CLOSURE) return false; /* nested closure: keep all */
            size_t cend = arena_obj_keep_end(rt, min_off, c);
            if (cend > *keep) *keep = cend;
        }
    }
    return true;
}

/* Reclaim unreferenced frozen builders/slices above the highest stack-arena
 * object still reachable from `top_frame` (and `temp_roots`). Never touches
 * `[0, top_frame->arena_mark)`, so ancestor frames stay untouched (INV-062). */
void keel_gc_compact_top_frame_arena(KeelRt *rt) {
    if (!rt->stack_arena_base || rt->stack_arena_used == 0 || !rt->current_task) return;
    const KeelFrame *f = rt->current_task->top_frame;
    if (!f || f->kind != KEEL_FRAME_LLVM || f->arena_epoch != rt->stack_arena_epoch) return;
    size_t min_off = f->arena_mark;
    if (min_off >= rt->stack_arena_used) return;
    size_t keep = min_off;
    for (int32_t i = 0; i < f->hdr.slot_count; i++) {
        if (!arena_val_keep_end(rt, min_off, f->hdr.slots[i], &keep)) return;
    }
    if (!arena_val_keep_end(rt, min_off, f->hdr.result, &keep)) return;
    for (int32_t i = 0; i < f->guard_count; i++) {
        if (f->guards[i].kind == KEEL_GUARD_CLEANUP) {
            if (!arena_val_keep_end(rt, min_off, f->guards[i].cleanup, &keep)) return;
        }
    }
    for (size_t i = 0; i < rt->temp_root_count; i++) {
        if (!arena_val_keep_end(rt, min_off, rt->temp_roots[i], &keep)) return;
    }
    keel_stack_arena_release(rt, keep);
}

#define KEEL_BB_SCRATCH_INIT_CAP   256u
#define KEEL_BB_SCRATCH_MAX_RETAIN (4u * 1024u * 1024u)

KeelObjByteBuf *keel_bb_scratch_acquire(KeelRt *rt, KeelObjByteBuilder *bb) {
    if (!rt || !bb || rt->gc_stress_enabled || rt->bb_scratch_owner != NULL) return NULL;
    if (!keel_stack_arena_contains(rt, bb)) return NULL;
    if (!rt->bb_scratch) {
        size_t sz = keel_flex_alloc_size(sizeof(KeelObjByteBuf), offsetof(KeelObjByteBuf, data),
                                         KEEL_BB_SCRATCH_INIT_CAP, 1, 0);
        size_t aligned = 0;
        if (!keel_gc_checked_align8(sz, &aligned)) abort();
        KeelObjByteBuf *nb = (KeelObjByteBuf *)malloc(aligned);
        if (!nb) return NULL;
        nb->hdr.kind = KEEL_OBJ_BYTE_BUF;
        nb->hdr.flags = KEEL_GC_OLD | KEEL_GC_REMEMBERED;
        nb->hdr.reserved = rt->worker_id;
        nb->hdr.reserved2 = 0;
        nb->hdr.obj_size = aligned;
        nb->hdr.gc_next = NULL;
        nb->cap = KEEL_BB_SCRATCH_INIT_CAP;
        rt->bb_scratch = nb;
        rt->bb_scratch_cap = KEEL_BB_SCRATCH_INIT_CAP;
    }
    rt->bb_scratch_owner = bb;
    rt->bb_scratch_owner_arena_off = (size_t)((const uint8_t *)bb - rt->stack_arena_base);
    return rt->bb_scratch;
}

KeelObjByteBuf *keel_bb_scratch_grow(KeelRt *rt, KeelObjByteBuilder *bb, size_t new_cap) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjByteBuf), offsetof(KeelObjByteBuf, data),
                                     new_cap, 1, 0);
    size_t aligned = 0;
    if (!keel_gc_checked_align8(sz, &aligned)) abort();
    KeelObjByteBuf *nb = (KeelObjByteBuf *)realloc(rt->bb_scratch, aligned);
    if (!nb) abort();
    nb->hdr.kind = KEEL_OBJ_BYTE_BUF;
    nb->hdr.flags = KEEL_GC_OLD | KEEL_GC_REMEMBERED;
    nb->hdr.reserved = rt->worker_id;
    nb->hdr.reserved2 = 0;
    nb->hdr.obj_size = aligned;
    nb->hdr.gc_next = NULL;
    nb->cap = new_cap;
    rt->bb_scratch = nb;
    rt->bb_scratch_cap = new_cap;
    bb->buf = nb;
    return nb;
}

KeelObjByteBuf *keel_bb_scratch_detach(KeelRt *rt, KeelObjByteBuilder *bb) {
    if (!rt || !bb || !bb->buf || bb->buf != rt->bb_scratch) return bb ? bb->buf : NULL;
    size_t used = bb->used;
    size_t mark = rt->temp_root_count;
    size_t r_bb = keel_gc_root_push(rt, keel_val_obj(&bb->hdr));
    KeelObjByteBuf *nb = NULL;
    if (used > 0) {
        nb = keel_alloc_byte_buf(rt, used);
        memcpy(nb->data, rt->bb_scratch->data, used);
    }
    bb = (KeelObjByteBuilder *)keel_val_as_obj(rt->temp_roots[r_bb]);
    bb->buf = nb;
    if (nb) keel_gc_write_barrier_obj(rt, &bb->hdr, &nb->hdr);
    if (rt->bb_scratch_cap > KEEL_BB_SCRATCH_MAX_RETAIN) {
        free(rt->bb_scratch);
        rt->bb_scratch = NULL;
        rt->bb_scratch_cap = 0;
    }
    if (rt->bb_scratch_owner == bb) {
        rt->bb_scratch_owner = NULL;
        rt->bb_scratch_owner_arena_off = SIZE_MAX;
    }
    keel_gc_root_pop(rt, mark);
    return nb;
}

KeelObjHdr *keel_gc_alloc_scoped_slow(KeelRt *rt, KeelObjKind kind, size_t size) {
    size_t sz = 0;
    if (!keel_gc_checked_align8(size, &sz)) abort();
    if (rt->stack_arena_base != NULL && sz > rt->stack_arena_cap - rt->stack_arena_used) {
        keel_gc_compact_top_frame_arena(rt);
    }
    if (rt->stack_arena_base == NULL || sz > rt->stack_arena_cap - rt->stack_arena_used) {
        rt->gc_stats.stack_arena_fallbacks++;
        return keel_gc_alloc_young(rt, kind, size);
    }
    /* Same safepoint contract as keel_gc_alloc_young; a collection never moves
     * or resizes the stack arena. */
    if (rt->gc_stress_enabled && keel_rt_nursery_used(rt) > 0) keel_gc_minor(rt);
    uint8_t *bytes = rt->stack_arena_base + rt->stack_arena_used;
    memset(bytes, 0, sz);
    KeelObjHdr *obj = (KeelObjHdr *)bytes;
    obj->kind = (uint8_t)kind;
    /* OLD: never forwarded by keel_gc_core_forward_slot. REMEMBERED: the core
     * write barrier is a no-op, so no stack address ever enters the remset. */
    obj->flags = KEEL_GC_OLD | KEEL_GC_REMEMBERED;
    obj->reserved = rt->worker_id;
    obj->obj_size = sz;
    obj->gc_next = NULL;
    rt->stack_arena_used += sz;
    if (rt->stack_arena_used > rt->gc_stats.peak_stack_arena_bytes) {
        rt->gc_stats.peak_stack_arena_bytes = rt->stack_arena_used;
    }
    rt->gc_stats.stack_arena_allocs++;
    rt->gc_stats.stack_arena_bytes += sz;
    if (rt->prof) {
        keel_prof_record_alloc(rt, sz);
    }
    return obj;
}
