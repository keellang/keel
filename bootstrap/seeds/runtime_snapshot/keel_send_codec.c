#include "keel_sched_internal.h"
/* ============================================================================
 * Gamma Phase 2: Iterative Per-Message Sendable Cross-Shard Codec
 * ============================================================================ */

#define KEEL_SEND_REF_NONE UINT32_MAX

typedef struct KeelSendNode {
    uint8_t kind;             /* KeelObjKind */
    uint8_t flags;            /* obj-specific (inclusive, is_map, val_kind, simd_kind, elem_kind) */
    uint8_t extra0;           /* Table: shared */
    uint8_t extra1;           /* Table: key_kind */
    uint8_t extra2;           /* Table: item_kind */
    uint8_t pad[3];
    int32_t i32_a;            /* Record.schema_id, Closure.fn_id, Failure.bt_omitted */
    uint32_t u32_a;           /* Failure.bt_len, Table.bcap */
    uint32_t u32_b;           /* Table.bused */
    uint32_t u32_c;           /* Table.ecap */
    uint32_t u32_d;           /* Table.eused */
    uint32_t u32_e;           /* Table.free_head */
    uint32_t u32_f;           /* Table.ord_head */
    uint32_t u32_g;           /* Table.ord_tail */
    uint32_t u32_h;           /* Table.len */
    uint32_t ref_start;       /* Offset into blob->refs or blob->vals */
    uint32_t ref_count;
    size_t byte_start;        /* Offset into blob->bytes */
    size_t byte_len;          /* Byte count, or logical length for Bytes/String */
    int64_t i64_a;            /* Range.start, Simd.lo */
    int64_t i64_b;            /* Range.stop, Simd.hi */
    const char *str_a;        /* Variant.owner, Evidence.owner, Failure.at.source */
    const char *str_b;        /* Variant.tag */
    KeelSpan span_a;          /* Failure.at */
    uint32_t shared_idx;      /* Index into blob->shared_handles for Atomic/Mutex/Channel/Task */
} KeelSendNode;

typedef struct KeelSendValRef {
    uint8_t is_obj;
    uint8_t pad[7];
    union {
        KeelVal scalar;
        uint32_t node_id;
    } u;
} KeelSendValRef;

struct KeelSendBlob {
    KeelSendValRef root;
    KeelSendNode *nodes;
    uint32_t node_count;
    uint32_t node_cap;
    KeelSendValRef *vals;
    uint32_t val_count;
    uint32_t val_cap;
    uint32_t *refs;
    uint32_t ref_count;
    uint32_t ref_cap;
    uint8_t *bytes;
    size_t byte_len;
    size_t byte_cap;
    KeelSharedHdr **shared_handles;
    uint32_t shared_count;
    uint32_t shared_cap;
};

typedef struct SendIdMapEntry {
    const KeelObjHdr *obj;
    uint32_t node_id;
    uint8_t used;
} SendIdMapEntry;

typedef struct PendingTaskExport {
    KeelObjTask *local_task;
    KeelSharedTask *shared_task;
} PendingTaskExport;

typedef struct PendingTaskExportList {
    PendingTaskExport *items;
    size_t len;
    size_t cap;
} PendingTaskExportList;

typedef struct SendEncState {
    KeelRt *rt;
    KeelSendBlob *blob;
    bool allow_sendable;
    SendIdMapEntry *map;
    size_t map_cap;
    size_t map_count;
    KeelObjHdr **stack;
    uint32_t *stack_ids;
    size_t stack_len;
    size_t stack_cap;
    PendingTaskExportList *pending;
    char *err_buf;
    size_t err_cap;
} SendEncState;

static void send_set_err(SendEncState *st, const char *msg) {
    if (st->err_buf && st->err_cap > 0) {
        snprintf(st->err_buf, st->err_cap, "%s", msg);
    }
}

void keel_send_blob_free_wl(KeelSendBlob *blob, KeelSharedReleaseWl *wl) {
    if (!blob) return;
    if (blob->shared_handles) {
        for (uint32_t i = 0; i < blob->shared_count; i++) {
            if (blob->shared_handles[i]) {
                keel_shared_release_into_wl(blob->shared_handles[i], wl);
            }
        }
        free(blob->shared_handles);
    }
    free(blob->nodes);
    free(blob->vals);
    free(blob->refs);
    free(blob->bytes);
    free(blob);
}

static void task_export_outcome_unlocked(KeelRt *rt, KeelObjTask *t, KeelSharedTask *st,
                                         PendingTaskExportList *pending);

void keel_send_export_task_outcome(KeelRt *rt, KeelObjTask *t, KeelSharedTask *st) {
    PendingTaskExportList exp_pending;
    memset(&exp_pending, 0, sizeof(exp_pending));
    task_export_outcome_unlocked(rt, t, st, &exp_pending);
    for (size_t i = 0; i < exp_pending.len; i++) {
        PendingTaskExport pe = exp_pending.items[i];
        task_export_outcome_unlocked(rt, pe.local_task, pe.shared_task, &exp_pending);
        keel_shared_release(&pe.shared_task->hdr);
    }
    free(exp_pending.items);
}

size_t keel_send_blob_est_bytes(const KeelSendBlob *b) {
    if (!b) return 0u;
    return sizeof(KeelSendBlob) +
           (size_t)b->node_cap * sizeof(KeelSendNode) +
           (size_t)b->val_cap * sizeof(KeelSendValRef) +
           (size_t)b->ref_cap * sizeof(uint32_t) +
           b->byte_cap +
           (size_t)b->shared_cap * sizeof(KeelSharedHdr *);
}

void keel_send_blob_free(KeelSendBlob *blob) {
    if (!blob) return;
    KeelSharedReleaseWl wl;
    keel_release_wl_init(&wl);
    keel_send_blob_free_wl(blob, &wl);
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *exec = dead->exec;
        if (exec) {
            keel_os_lock_acquire(exec->shared_lock);
            if (dead->detached) {
                keel_os_lock_release(exec->shared_lock);
                continue;
            }
            keel_shared_list_unlink_locked(exec, dead);
            keel_os_lock_release(exec->shared_lock);
        }
        keel_shared_destroy_payloads_wl(dead, &wl);
        keel_shared_free_mem(dead);
    }
    keel_release_wl_fini(&wl);
}

static size_t send_ptr_hash(const void *p) {
    uint64_t x = (uint64_t)(uintptr_t)p;
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (size_t)x;
}

static void send_map_grow(SendEncState *st) {
    size_t new_cap = st->map_cap ? st->map_cap * 2u : 64u;
    if (new_cap <= st->map_cap || new_cap > SIZE_MAX / sizeof(SendIdMapEntry)) abort();
    SendIdMapEntry *nm = (SendIdMapEntry *)calloc(new_cap, sizeof(SendIdMapEntry));
    if (!nm) abort();
    size_t mask = new_cap - 1u;
    for (size_t i = 0; i < st->map_cap; i++) {
        if (!st->map[i].used) continue;
        size_t s = send_ptr_hash(st->map[i].obj) & mask;
        while (nm[s].used) s = (s + 1u) & mask;
        nm[s] = st->map[i];
    }
    free(st->map);
    st->map = nm;
    st->map_cap = new_cap;
}

static uint32_t send_blob_alloc_node(KeelSendBlob *b) {
    if (b->node_count == b->node_cap) {
        uint32_t nc = b->node_cap ? b->node_cap * 2u : 16u;
        if (nc <= b->node_cap || nc > UINT32_MAX / 2u) abort();
        KeelSendNode *nn = (KeelSendNode *)realloc(b->nodes, (size_t)nc * sizeof(KeelSendNode));
        if (!nn) abort();
        b->nodes = nn;
        b->node_cap = nc;
    }
    uint32_t id = b->node_count++;
    memset(&b->nodes[id], 0, sizeof(KeelSendNode));
    b->nodes[id].shared_idx = KEEL_SEND_REF_NONE;
    return id;
}

static uint32_t send_blob_reserve_vals(KeelSendBlob *b, uint32_t count) {
    if (count == 0u) return 0u;
    if (count > UINT32_MAX - b->val_count) abort();
    uint32_t need = b->val_count + count;
    if (need > b->val_cap) {
        uint32_t nc = b->val_cap ? b->val_cap : 16u;
        while (nc < need) {
            if (nc > UINT32_MAX / 2u) { nc = need; break; }
            nc *= 2u;
        }
        KeelSendValRef *nv = (KeelSendValRef *)realloc(b->vals, (size_t)nc * sizeof(KeelSendValRef));
        if (!nv) abort();
        b->vals = nv;
        b->val_cap = nc;
    }
    uint32_t start = b->val_count;
    memset(b->vals + start, 0, (size_t)count * sizeof(KeelSendValRef));
    b->val_count = need;
    return start;
}

static uint32_t send_blob_reserve_refs(KeelSendBlob *b, uint32_t count) {
    if (count == 0u) return 0u;
    if (count > UINT32_MAX - b->ref_count) abort();
    uint32_t need = b->ref_count + count;
    if (need > b->ref_cap) {
        uint32_t nc = b->ref_cap ? b->ref_cap : 16u;
        while (nc < need) {
            if (nc > UINT32_MAX / 2u) { nc = need; break; }
            nc *= 2u;
        }
        uint32_t *nr = (uint32_t *)realloc(b->refs, (size_t)nc * sizeof(uint32_t));
        if (!nr) abort();
        b->refs = nr;
        b->ref_cap = nc;
    }
    uint32_t start = b->ref_count;
    b->ref_count = need;
    return start;
}

static size_t send_blob_append_bytes(KeelSendBlob *b, const void *src, size_t len) {
    if (len == 0u) return 0u;
    if (len > SIZE_MAX - b->byte_len) abort();
    size_t need = b->byte_len + len;
    if (need > b->byte_cap) {
        size_t nc = b->byte_cap ? b->byte_cap : 64u;
        while (nc < need) {
            if (nc > SIZE_MAX / 2u) { nc = need; break; }
            nc *= 2u;
        }
        uint8_t *nb = (uint8_t *)realloc(b->bytes, nc);
        if (!nb) abort();
        b->bytes = nb;
        b->byte_cap = nc;
    }
    size_t start = b->byte_len;
    if (src) memcpy(b->bytes + start, src, len);
    else memset(b->bytes + start, 0, len);
    b->byte_len = need;
    return start;
}

static bool send_blob_retain_shared(SendEncState *st, KeelSendBlob *b, KeelSharedHdr *sh, uint32_t *out_idx) {
    if (!sh || (st->rt && st->rt->exec && sh->exec != st->rt->exec)) {
        send_set_err(st, "cannot encode shared handle belonging to a different executor");
        return false;
    }
    if (b->shared_count == b->shared_cap) {
        uint32_t nc = b->shared_cap ? b->shared_cap * 2u : 8u;
        if (nc <= b->shared_cap || nc > UINT32_MAX / 2u) abort();
        KeelSharedHdr **ns = (KeelSharedHdr **)realloc(
            b->shared_handles, (size_t)nc * sizeof(KeelSharedHdr *));
        if (!ns) abort();
        b->shared_handles = ns;
        b->shared_cap = nc;
    }
    uint32_t idx = b->shared_count++;
    b->shared_handles[idx] = keel_shared_retain(sh);
    *out_idx = idx;
    return true;
}

static void send_enqueue_task_export(SendEncState *st, KeelObjTask *t, KeelSharedTask *sht) {
    if (!st || !st->pending || !t || !sht) return;
    PendingTaskExportList *pl = st->pending;
    for (size_t i = 0; i < pl->len; i++) {
        if (pl->items[i].shared_task == sht) return;
    }
    if (pl->len == pl->cap) {
        size_t nc = pl->cap ? pl->cap * 2u : 8u;
        if (nc <= pl->cap || nc > SIZE_MAX / sizeof(PendingTaskExport)) abort();
        PendingTaskExport *np = (PendingTaskExport *)realloc(
            pl->items, nc * sizeof(PendingTaskExport));
        if (!np) abort();
        pl->items = np;
        pl->cap = nc;
    }
    pl->items[pl->len].local_task = t;
    pl->items[pl->len].shared_task = (KeelSharedTask *)keel_shared_retain(&sht->hdr);
    pl->len++;
}

static uint32_t send_intern_obj(SendEncState *st, KeelObjHdr *obj) {
    if (!obj) return KEEL_SEND_REF_NONE;
    if ((st->map_count + 1u) * 2u >= st->map_cap) {
        send_map_grow(st);
    }
    size_t mask = st->map_cap - 1u;
    size_t s = send_ptr_hash(obj) & mask;
    while (st->map[s].used) {
        if (st->map[s].obj == obj) return st->map[s].node_id;
        s = (s + 1u) & mask;
    }
    uint32_t id = send_blob_alloc_node(st->blob);
    st->map[s].obj = obj;
    st->map[s].node_id = id;
    st->map[s].used = 1u;
    st->map_count++;
    if (st->stack_len == st->stack_cap) {
        size_t nc = st->stack_cap ? st->stack_cap * 2u : 32u;
        if (nc <= st->stack_cap || nc > SIZE_MAX / sizeof(KeelObjHdr *)) abort();
        KeelObjHdr **ns = (KeelObjHdr **)realloc(st->stack, nc * sizeof(KeelObjHdr *));
        uint32_t *ni = (uint32_t *)realloc(st->stack_ids, nc * sizeof(uint32_t));
        if (!ns || !ni) abort();
        st->stack = ns;
        st->stack_ids = ni;
        st->stack_cap = nc;
    }
    st->stack[st->stack_len] = obj;
    st->stack_ids[st->stack_len] = id;
    st->stack_len++;
    return id;
}

static KeelSendValRef send_intern_val(SendEncState *st, KeelVal v) {
    KeelSendValRef r;
    memset(&r, 0, sizeof(r));
    if (v.tag == KEEL_VAL_OBJ && v.payload != 0) {
        r.is_obj = 1u;
        r.u.node_id = send_intern_obj(st, (KeelObjHdr *)(uintptr_t)v.payload);
    } else {
        r.is_obj = 0u;
        r.u.scalar = v;
    }
    return r;
}

static KeelSendBlob *send_encode_val_internal(KeelRt *rt, KeelVal v, bool allow_sendable,
                                              PendingTaskExportList *ext_pending,
                                              char *err_buf, size_t err_cap);

/* Export completed task outcome WITHOUT holding any KeelSharedTask lock during encoding.
 * Uses outcome_encoded state machine: 0=idle, 1=encoding, 2=done, and appends nested
 * completed tasks to the shared worklist so deep chains export in O(1) C stack. */
static void task_export_outcome_unlocked(KeelRt *rt, KeelObjTask *t, KeelSharedTask *st,
                                         PendingTaskExportList *pending) {
    if (!rt || !t || !st || !t->done) return;
    keel_os_lock_acquire(st->os_lock);
    if (st->outcome_encoded != 0u) {
        keel_os_lock_release(st->os_lock);
        return;
    }
    st->outcome_encoded = 1u;
    keel_os_lock_release(st->os_lock);

    KeelSendBlob *ob = NULL;
    KeelSendBlob *fb = NULL;
    uint32_t final_fail = t->has_failure ? 1u : 0u;
    uint8_t is_blob = 0u;
    KeelVal scalar = keel_val_unit();

    if (t->has_failure) {
        char ebuf[128];
        ebuf[0] = '\0';
        fb = t->outcome_failure
            ? send_encode_val_internal(rt, keel_val_obj(&t->outcome_failure->hdr), true, pending, ebuf, sizeof(ebuf))
            : NULL;
    } else if (t->outcome_val.tag == KEEL_VAL_OBJ && t->outcome_val.payload != 0) {
        char ebuf[128];
        ebuf[0] = '\0';
        ob = send_encode_val_internal(rt, t->outcome_val, true, pending, ebuf, sizeof(ebuf));
        if (ob) {
            is_blob = 1u;
        } else {
            KeelObjFailure *ef = keel_alloc_failure(
                rt, ebuf[0] ? ebuf : "non-Sendable task result",
                ebuf[0] ? strlen(ebuf) : 24u, keel_no_span());
            final_fail = 1u;
            fb = send_encode_val_internal(rt, keel_val_obj(&ef->hdr), true, pending, NULL, 0);
        }
    } else {
        scalar = t->outcome_val;
    }

    uint64_t ob_bytes = ob ? (uint64_t)keel_send_blob_est_bytes(ob) : 0u;
    uint64_t fb_bytes = fb ? (uint64_t)keel_send_blob_est_bytes(fb) : 0u;
    if (ob_bytes > 0u) keel_exec_shared_account_add(st->hdr.exec, ob_bytes);
    if (fb_bytes > 0u) keel_exec_shared_account_add(st->hdr.exec, fb_bytes);
    keel_os_lock_acquire(st->os_lock);
    keel_atomic_store_u32(&st->has_failure, final_fail);
    st->outcome_blob = ob;
    st->failure_blob = fb;
    st->outcome_is_blob = is_blob;
    st->outcome_scalar = scalar;
    st->outcome_encoded = 2u;
    keel_os_lock_release(st->os_lock);
}

static bool send_encode_one(SendEncState *st, KeelObjHdr *obj, uint32_t id) {
    KeelSendBlob *b = st->blob;
    KeelObjKind kind = (KeelObjKind)obj->kind;
    b->nodes[id].kind = (uint8_t)kind;

    switch (kind) {
    case KEEL_OBJ_STRING: {
        const KeelObjString *s = (const KeelObjString *)obj;
        size_t off = send_blob_append_bytes(b, s->len > 0 ? s->data : NULL, s->len);
        b->nodes[id].byte_start = off;
        b->nodes[id].byte_len = s->len;
        return true;
    }
    case KEEL_OBJ_BYTES: {
        const KeelObjBytes *by = (const KeelObjBytes *)obj;
        if (by->len == 0u) {
            b->nodes[id].byte_start = 0u;
            b->nodes[id].byte_len = 0u;
            return true;
        }
        if (!by->buf || by->start > by->buf->cap || by->len > by->buf->cap - by->start) {
            send_set_err(st, "corrupt Bytes slice bounds in cross-shard codec");
            return false;
        }
        /* Slice-trimmed copy: only [start, start + len) leaves the shard heap. */
        size_t off = send_blob_append_bytes(b, by->buf->data + by->start, by->len);
        b->nodes[id].byte_start = off;
        b->nodes[id].byte_len = by->len;
        return true;
    }
    case KEEL_OBJ_RANGE: {
        const KeelObjRange *rg = (const KeelObjRange *)obj;
        b->nodes[id].i64_a = rg->start;
        b->nodes[id].i64_b = rg->stop;
        b->nodes[id].flags = rg->inclusive;
        return true;
    }
    case KEEL_OBJ_SIMD: {
        const KeelObjSimd *sm = (const KeelObjSimd *)obj;
        b->nodes[id].flags = sm->simd_kind;
        b->nodes[id].i64_a = (int64_t)sm->lo;
        b->nodes[id].i64_b = (int64_t)sm->hi;
        return true;
    }
    case KEEL_OBJ_RAW_BUF: {
        const KeelObjRawBuf *rb = (const KeelObjRawBuf *)obj;
        size_t off = send_blob_append_bytes(b, rb->byte_len > 0 ? rb->data : NULL, rb->byte_len);
        b->nodes[id].byte_start = off;
        b->nodes[id].byte_len = rb->byte_len;
        return true;
    }
    case KEEL_OBJ_I64_ARRAY: {
        const KeelObjI64Array *ia = (const KeelObjI64Array *)obj;
        if (ia->cap > SIZE_MAX / sizeof(int64_t)) abort();
        size_t bytes = ia->cap * sizeof(int64_t);
        size_t off = send_blob_append_bytes(b, bytes > 0 ? ia->items : NULL, bytes);
        b->nodes[id].byte_start = off;
        b->nodes[id].byte_len = ia->cap;
        return true;
    }
    case KEEL_OBJ_F64_ARRAY: {
        const KeelObjF64Array *fa = (const KeelObjF64Array *)obj;
        if (fa->cap > SIZE_MAX / sizeof(uint64_t)) abort();
        size_t bytes = fa->cap * sizeof(uint64_t);
        size_t off = send_blob_append_bytes(b, bytes > 0 ? fa->items : NULL, bytes);
        b->nodes[id].byte_start = off;
        b->nodes[id].byte_len = fa->cap;
        return true;
    }
    case KEEL_OBJ_VAL_ARRAY: {
        const KeelObjValArray *va = (const KeelObjValArray *)obj;
        if (va->cap > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)va->cap;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, va->items[i]);
        }
        return true;
    }
    case KEEL_OBJ_TUPLE: {
        const KeelObjTuple *t = (const KeelObjTuple *)obj;
        if (t->len > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)t->len;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, t->items[i]);
        }
        return true;
    }
    case KEEL_OBJ_VARIANT: {
        const KeelObjVariant *va = (const KeelObjVariant *)obj;
        if (va->len > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)va->len;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].str_a = va->owner;
        b->nodes[id].str_b = va->tag;
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, va->items[i]);
        }
        return true;
    }
    case KEEL_OBJ_RECORD: {
        const KeelObjRecord *rec = (const KeelObjRecord *)obj;
        if (rec->len > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)rec->len;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].i32_a = rec->schema_id;
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, rec->fields[i]);
        }
        return true;
    }
    case KEEL_OBJ_LIST: {
        const KeelObjList *l = (const KeelObjList *)obj;
        uint32_t rstart = send_blob_reserve_refs(b, 1u);
        b->nodes[id].flags = l->elem_kind;
        b->nodes[id].byte_len = l->len;
        b->nodes[id].ref_start = rstart;
        b->nodes[id].ref_count = 1u;
        b->refs[rstart] = l->arr ? send_intern_obj(st, l->arr) : KEEL_SEND_REF_NONE;
        return true;
    }
    case KEEL_OBJ_TABLE: {
        const KeelObjTable *t = (const KeelObjTable *)obj;
        uint32_t rstart = send_blob_reserve_refs(b, 3u);
        KeelSendNode *nd = &b->nodes[id];
        nd->flags = t->is_map;
        nd->extra0 = t->shared;
        nd->extra1 = t->key_kind;
        nd->extra2 = t->item_kind;
        nd->u32_a = t->bcap;
        nd->u32_b = t->bused;
        nd->u32_c = t->ecap;
        nd->u32_d = t->eused;
        nd->u32_e = t->free_head;
        nd->u32_f = t->ord_head;
        nd->u32_g = t->ord_tail;
        nd->u32_h = t->len;
        nd->ref_start = rstart;
        nd->ref_count = 3u;
        b->refs[rstart + 0u] = t->meta ? send_intern_obj(st, &t->meta->hdr) : KEEL_SEND_REF_NONE;
        b->refs[rstart + 1u] = t->keys ? send_intern_obj(st, t->keys) : KEEL_SEND_REF_NONE;
        b->refs[rstart + 2u] = t->items ? send_intern_obj(st, t->items) : KEEL_SEND_REF_NONE;
        return true;
    }
    case KEEL_OBJ_FAILURE: {
        if (!st->allow_sendable) {
            send_set_err(st, "Failure is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjFailure *f = (const KeelObjFailure *)obj;
        uint32_t rstart = send_blob_reserve_refs(b, 4u);
        KeelSendNode *nd = &b->nodes[id];
        nd->span_a = f->at;
        nd->byte_len = f->sup_len;
        nd->u32_a = f->bt_len;
        nd->i32_a = (int32_t)f->bt_omitted;
        nd->ref_start = rstart;
        nd->ref_count = 4u;
        b->refs[rstart + 0u] = f->primary ? send_intern_obj(st, &f->primary->hdr) : KEEL_SEND_REF_NONE;
        b->refs[rstart + 1u] = f->sup_msgs ? send_intern_obj(st, &f->sup_msgs->hdr) : KEEL_SEND_REF_NONE;
        b->refs[rstart + 2u] = f->sup_spans ? send_intern_obj(st, &f->sup_spans->hdr) : KEEL_SEND_REF_NONE;
        b->refs[rstart + 3u] = f->bt_frames ? send_intern_obj(st, &f->bt_frames->hdr) : KEEL_SEND_REF_NONE;
        return true;
    }
    case KEEL_OBJ_CLOSURE: {
        if (!st->allow_sendable) {
            send_set_err(st, "Closure is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjClosure *cl = (const KeelObjClosure *)obj;
        if (cl->len > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)cl->len;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].i32_a = cl->fn_id;
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, cl->captures[i]);
        }
        return true;
    }
    case KEEL_OBJ_EVIDENCE: {
        if (!st->allow_sendable) {
            send_set_err(st, "Evidence is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjEvidence *ev = (const KeelObjEvidence *)obj;
        if (ev->len > UINT32_MAX / 2u) abort();
        uint32_t n = (uint32_t)ev->len;
        uint32_t vstart = send_blob_reserve_vals(b, n);
        b->nodes[id].str_a = ev->owner;
        b->nodes[id].ref_start = vstart;
        b->nodes[id].ref_count = n;
        for (uint32_t i = 0; i < n; i++) {
            b->vals[vstart + i] = send_intern_val(st, ev->deps[i]);
        }
        return true;
    }
    case KEEL_OBJ_ATOMIC: {
        if (!st->allow_sendable) {
            send_set_err(st, "Atomic is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjAtomic *a = (const KeelObjAtomic *)obj;
        if (!a->shared) {
            send_set_err(st, "corrupt Atomic wrapper missing shared handle");
            return false;
        }
        uint32_t sidx = 0u;
        if (!send_blob_retain_shared(st, b, &a->shared->hdr, &sidx)) return false;
        b->nodes[id].shared_idx = sidx;
        return true;
    }
    case KEEL_OBJ_MUTEX: {
        if (!st->allow_sendable) {
            send_set_err(st, "Mutex is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjMutex *m = (const KeelObjMutex *)obj;
        if (!m->shared) {
            send_set_err(st, "corrupt Mutex wrapper missing shared handle");
            return false;
        }
        uint32_t sidx = 0u;
        if (!send_blob_retain_shared(st, b, &m->shared->hdr, &sidx)) return false;
        b->nodes[id].shared_idx = sidx;
        return true;
    }
    case KEEL_OBJ_CHANNEL: {
        if (!st->allow_sendable) {
            send_set_err(st, "Channel is not allowed in Data-only const clone");
            return false;
        }
        const KeelObjChannel *ch = (const KeelObjChannel *)obj;
        if (!ch->shared) {
            send_set_err(st, "corrupt Channel wrapper missing shared handle");
            return false;
        }
        uint32_t sidx = 0u;
        if (!send_blob_retain_shared(st, b, &ch->shared->hdr, &sidx)) return false;
        b->nodes[id].shared_idx = sidx;
        return true;
    }
    case KEEL_OBJ_TASK: {
        if (!st->allow_sendable) {
            send_set_err(st, "Task is not allowed in Data-only const clone");
            return false;
        }
        KeelObjTask *t = (KeelObjTask *)obj;
        if (!t->shared) {
            send_set_err(st, "corrupt Task wrapper missing shared handle");
            return false;
        }
        KeelSharedTask *sht = t->shared;
        uint32_t sidx = 0u;
        if (!send_blob_retain_shared(st, b, &sht->hdr, &sidx)) return false;
        keel_atomic_store_u32(&sht->exported, 1u);
        if (!t->is_remote_proxy && t->done) {
            send_enqueue_task_export(st, t, sht);
        }
        b->nodes[id].shared_idx = sidx;
        return true;
    }
    case KEEL_OBJ_CLASS:
        send_set_err(st, "cannot encode non-Sendable Class across shards");
        return false;
    case KEEL_OBJ_MUTABLE:
        send_set_err(st, "cannot encode non-Sendable Mutable collection across shards");
        return false;
    case KEEL_OBJ_CELL:
        send_set_err(st, "cannot encode non-Sendable Cell across shards");
        return false;
    case KEEL_OBJ_BUILDER:
    case KEEL_OBJ_BYTE_BUILDER:
        send_set_err(st, "cannot encode scoped Builder across shards");
        return false;
    case KEEL_OBJ_SLICE:
        send_set_err(st, "cannot encode scoped Slice across shards");
        return false;
    case KEEL_OBJ_GUARD:
        send_set_err(st, "cannot encode scoped MutexGuard across shards");
        return false;
    case KEEL_OBJ_SCOPE:
        send_set_err(st, "cannot encode scoped AsyncScope across shards");
        return false;
    case KEEL_OBJ_HASH_STATE:
        send_set_err(st, "cannot encode scoped HashState across shards");
        return false;
    case KEEL_OBJ_BYTE_BUF:
    case KEEL_OBJ_TABLE_ENTRY:
        send_set_err(st, "cannot encode internal GC object across shards");
        return false;
    }
    send_set_err(st, "unknown object kind in cross-shard codec");
    return false;
}

static KeelSendBlob *send_encode_val_internal(KeelRt *rt, KeelVal v, bool allow_sendable,
                                              PendingTaskExportList *ext_pending,
                                              char *err_buf, size_t err_cap) {
    if (err_buf && err_cap > 0) err_buf[0] = '\0';
    KeelSendBlob *blob = (KeelSendBlob *)calloc(1, sizeof(KeelSendBlob));
    if (!blob) abort();

    PendingTaskExportList local_pending;
    memset(&local_pending, 0, sizeof(local_pending));
    PendingTaskExportList *pl = ext_pending ? ext_pending : &local_pending;
    size_t saved_len = pl->len;

    SendEncState st;
    memset(&st, 0, sizeof(st));
    st.rt = rt;
    st.blob = blob;
    st.allow_sendable = allow_sendable;
    st.pending = pl;
    st.err_buf = err_buf;
    st.err_cap = err_cap;

    blob->root = send_intern_val(&st, v);
    size_t ok = 1u;
    while (st.stack_len > 0u) {
        st.stack_len--;
        KeelObjHdr *obj = st.stack[st.stack_len];
        uint32_t id = st.stack_ids[st.stack_len];
        if (!send_encode_one(&st, obj, id)) {
            ok = 0u;
            break;
        }
    }

    free(st.map);
    free(st.stack);
    free(st.stack_ids);

    if (!ok) {
        for (size_t i = saved_len; i < pl->len; i++) {
            keel_shared_release(&pl->items[i].shared_task->hdr);
        }
        pl->len = saved_len;
        if (!ext_pending) free(local_pending.items);
        keel_send_blob_free(blob);
        return NULL;
    }

    if (!ext_pending) {
        /* Drain discovered completed local task outcomes iteratively outside any task lock.
         * Breaks A<->B cycles via outcome_encoded 0->1->2 and keeps deep chains O(1) stack. */
        for (size_t i = 0; i < local_pending.len; i++) {
            PendingTaskExport pe = local_pending.items[i];
            task_export_outcome_unlocked(rt, pe.local_task, pe.shared_task, &local_pending);
            keel_shared_release(&pe.shared_task->hdr);
        }
        free(local_pending.items);
    }
    return blob;
}

KeelSendBlob *keel_send_encode_val(KeelRt *rt, KeelVal v, bool allow_sendable,
                                   char *err_buf, size_t err_cap) {
    return send_encode_val_internal(rt, v, allow_sendable, NULL, err_buf, err_cap);
}

static KeelVal send_decode_ref_rooted(KeelRt *rt, size_t root_base, KeelSendValRef ref) {
    if (!ref.is_obj) return ref.u.scalar;
    if (ref.u.node_id == KEEL_SEND_REF_NONE) return keel_val_unit();
    return rt->temp_roots[root_base + (size_t)ref.u.node_id];
}

static KeelObjHdr *send_decode_obj_rooted(KeelRt *rt, size_t root_base, uint32_t node_id) {
    if (node_id == KEEL_SEND_REF_NONE) return NULL;
    return keel_val_as_obj(rt->temp_roots[root_base + (size_t)node_id]);
}

KeelVal keel_send_decode_val(KeelRt *rt, const KeelSendBlob *blob) {
    if (!rt || !blob) return keel_val_unit();
    if (!blob->root.is_obj) return blob->root.u.scalar;
    if (blob->node_count == 0u || blob->root.u.node_id == KEEL_SEND_REF_NONE) {
        return keel_val_unit();
    }
    /* Enforce executor confinement on all shared handles before wrapping. */
    for (uint32_t i = 0; i < blob->shared_count; i++) {
        KeelSharedHdr *sh = blob->shared_handles[i];
        if (!sh || (rt->exec && sh->exec != rt->exec)) {
            (void)keel_raise_fatal(rt, "cross-executor shared handle decode rejected", keel_no_span());
            return keel_val_unit();
        }
    }

    size_t mark = rt->temp_root_count;
    size_t root_base = mark;
    /* Reserve rooted slots for every node so moving GCs during Pass 1 cannot dangle pointers. */
    for (uint32_t i = 0; i < blob->node_count; i++) {
        (void)keel_gc_root_push(rt, keel_val_unit());
    }

    /* Pass 1: allocate every object shell and fill leaf payloads. */
    for (uint32_t i = 0; i < blob->node_count; i++) {
        const KeelSendNode *nd = &blob->nodes[i];
        KeelObjHdr *obj = NULL;
        switch ((KeelObjKind)nd->kind) {
        case KEEL_OBJ_STRING: {
            const char *src = nd->byte_len > 0 ? (const char *)(blob->bytes + nd->byte_start) : "";
            obj = &keel_alloc_string(rt, src, nd->byte_len)->hdr;
            break;
        }
        case KEEL_OBJ_BYTES: {
            const uint8_t *src = nd->byte_len > 0 ? (blob->bytes + nd->byte_start) : NULL;
            obj = &keel_alloc_bytes_copy(rt, src, nd->byte_len)->hdr;
            break;
        }
        case KEEL_OBJ_RANGE: {
            KeelObjRange *rg = (KeelObjRange *)keel_gc_alloc_young(rt, KEEL_OBJ_RANGE, sizeof(KeelObjRange));
            rg->start = nd->i64_a;
            rg->stop = nd->i64_b;
            rg->inclusive = nd->flags;
            obj = &rg->hdr;
            break;
        }
        case KEEL_OBJ_SIMD: {
            obj = &keel_simd_alloc(rt, nd->flags, (uint64_t)nd->i64_a, (uint64_t)nd->i64_b)->hdr;
            break;
        }
        case KEEL_OBJ_RAW_BUF: {
            KeelObjRawBuf *rb = keel_alloc_raw_buf(rt, nd->byte_len);
            if (nd->byte_len > 0) memcpy(rb->data, blob->bytes + nd->byte_start, nd->byte_len);
            obj = &rb->hdr;
            break;
        }
        case KEEL_OBJ_I64_ARRAY: {
            KeelObjI64Array *ia = keel_alloc_i64_array(rt, nd->byte_len);
            if (nd->byte_len > 0) {
                memcpy(ia->items, blob->bytes + nd->byte_start, nd->byte_len * sizeof(int64_t));
            }
            obj = &ia->hdr;
            break;
        }
        case KEEL_OBJ_F64_ARRAY: {
            KeelObjF64Array *fa = keel_alloc_f64_array(rt, nd->byte_len);
            if (nd->byte_len > 0) {
                memcpy(fa->items, blob->bytes + nd->byte_start, nd->byte_len * sizeof(uint64_t));
            }
            obj = &fa->hdr;
            break;
        }
        case KEEL_OBJ_VAL_ARRAY: {
            obj = &keel_alloc_val_array(rt, (size_t)nd->ref_count)->hdr;
            break;
        }
        case KEEL_OBJ_TUPLE: {
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                             (size_t)nd->ref_count, sizeof(KeelVal), 0);
            KeelObjTuple *t = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, sz);
            t->len = (size_t)nd->ref_count;
            obj = &t->hdr;
            break;
        }
        case KEEL_OBJ_VARIANT: {
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjVariant), offsetof(KeelObjVariant, items),
                                             (size_t)nd->ref_count, sizeof(KeelVal), 0);
            KeelObjVariant *va = (KeelObjVariant *)keel_gc_alloc_young(rt, KEEL_OBJ_VARIANT, sz);
            va->owner = nd->str_a;
            va->tag = nd->str_b;
            va->len = (size_t)nd->ref_count;
            obj = &va->hdr;
            break;
        }
        case KEEL_OBJ_RECORD: {
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjRecord), offsetof(KeelObjRecord, fields),
                                             (size_t)nd->ref_count, sizeof(KeelVal), 0);
            KeelObjRecord *rec = (KeelObjRecord *)keel_gc_alloc_young(rt, KEEL_OBJ_RECORD, sz);
            rec->schema_id = nd->i32_a;
            rec->len = (size_t)nd->ref_count;
            obj = &rec->hdr;
            break;
        }
        case KEEL_OBJ_LIST: {
            KeelObjList *l = (KeelObjList *)keel_gc_alloc_young(rt, KEEL_OBJ_LIST, sizeof(KeelObjList));
            l->len = nd->byte_len;
            l->elem_kind = nd->flags;
            l->arr = NULL;
            obj = &l->hdr;
            break;
        }
        case KEEL_OBJ_TABLE: {
            KeelObjTable *t = keel_alloc_table(rt, nd->flags != 0u);
            t->shared = nd->extra0;
            t->key_kind = nd->extra1;
            t->item_kind = nd->extra2;
            t->bcap = nd->u32_a;
            t->bused = nd->u32_b;
            t->ecap = nd->u32_c;
            t->eused = nd->u32_d;
            t->free_head = nd->u32_e;
            t->ord_head = nd->u32_f;
            t->ord_tail = nd->u32_g;
            t->len = nd->u32_h;
            obj = &t->hdr;
            break;
        }
        case KEEL_OBJ_FAILURE: {
            KeelObjFailure *f = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));
            f->at = nd->span_a;
            f->sup_len = nd->byte_len;
            f->bt_len = nd->u32_a;
            f->bt_omitted = (uint32_t)nd->i32_a;
            obj = &f->hdr;
            break;
        }
        case KEEL_OBJ_CLOSURE: {
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjClosure), offsetof(KeelObjClosure, captures),
                                             (size_t)nd->ref_count, sizeof(KeelVal), 0);
            KeelObjClosure *cl = (KeelObjClosure *)keel_gc_alloc_young(rt, KEEL_OBJ_CLOSURE, sz);
            cl->fn_id = nd->i32_a;
            cl->len = (size_t)nd->ref_count;
            obj = &cl->hdr;
            break;
        }
        case KEEL_OBJ_EVIDENCE: {
            size_t sz = keel_flex_alloc_size(sizeof(KeelObjEvidence), offsetof(KeelObjEvidence, deps),
                                             (size_t)nd->ref_count, sizeof(KeelVal), 0);
            KeelObjEvidence *ev = (KeelObjEvidence *)keel_gc_alloc_young(rt, KEEL_OBJ_EVIDENCE, sz);
            ev->owner = nd->str_a;
            ev->len = (size_t)nd->ref_count;
            obj = &ev->hdr;
            break;
        }
        case KEEL_OBJ_ATOMIC:
            obj = &keel_wrap_shared_atomic(rt, (KeelSharedAtomic *)blob->shared_handles[nd->shared_idx])->hdr;
            break;
        case KEEL_OBJ_MUTEX:
            obj = &keel_wrap_shared_mutex(rt, (KeelSharedMutex *)blob->shared_handles[nd->shared_idx])->hdr;
            break;
        case KEEL_OBJ_CHANNEL:
            obj = &keel_wrap_shared_channel(rt, (KeelSharedChannel *)blob->shared_handles[nd->shared_idx])->hdr;
            break;
        case KEEL_OBJ_TASK:
            obj = &keel_wrap_shared_task(rt, (KeelSharedTask *)blob->shared_handles[nd->shared_idx])->hdr;
            break;
        default:
            abort();
        }
        rt->temp_roots[root_base + (size_t)i] = keel_val_obj(obj);
    }

    /* Pass 2: link child pointers with write barriers (zero allocations here). */
    for (uint32_t i = 0; i < blob->node_count; i++) {
        const KeelSendNode *nd = &blob->nodes[i];
        KeelObjHdr *obj = keel_val_as_obj(rt->temp_roots[root_base + (size_t)i]);
        switch ((KeelObjKind)nd->kind) {
        case KEEL_OBJ_VAL_ARRAY: {
            KeelObjValArray *va = (KeelObjValArray *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                va->items[k] = cv;
                keel_gc_write_barrier(rt, &va->hdr, cv);
            }
            break;
        }
        case KEEL_OBJ_TUPLE: {
            KeelObjTuple *t = (KeelObjTuple *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                t->items[k] = cv;
                keel_gc_write_barrier(rt, &t->hdr, cv);
            }
            break;
        }
        case KEEL_OBJ_VARIANT: {
            KeelObjVariant *va = (KeelObjVariant *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                va->items[k] = cv;
                keel_gc_write_barrier(rt, &va->hdr, cv);
            }
            break;
        }
        case KEEL_OBJ_RECORD: {
            KeelObjRecord *rec = (KeelObjRecord *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                rec->fields[k] = cv;
                keel_gc_write_barrier(rt, &rec->hdr, cv);
            }
            break;
        }
        case KEEL_OBJ_LIST: {
            KeelObjList *l = (KeelObjList *)obj;
            KeelObjHdr *arr = send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start]);
            l->arr = arr;
            if (arr) keel_gc_write_barrier_obj(rt, &l->hdr, arr);
            break;
        }
        case KEEL_OBJ_TABLE: {
            KeelObjTable *t = (KeelObjTable *)obj;
            KeelObjRawBuf *meta = (KeelObjRawBuf *)send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 0u]);
            KeelObjHdr *keys = send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 1u]);
            KeelObjHdr *items = send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 2u]);
            t->meta = meta;
            t->keys = keys;
            t->items = items;
            if (meta) keel_gc_write_barrier_obj(rt, &t->hdr, &meta->hdr);
            if (keys) keel_gc_write_barrier_obj(rt, &t->hdr, keys);
            if (items) keel_gc_write_barrier_obj(rt, &t->hdr, items);
            break;
        }
        case KEEL_OBJ_FAILURE: {
            KeelObjFailure *f = (KeelObjFailure *)obj;
            f->primary = (KeelObjString *)send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 0u]);
            f->sup_msgs = (KeelObjValArray *)send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 1u]);
            f->sup_spans = (KeelObjRawBuf *)send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 2u]);
            f->bt_frames = (KeelObjRawBuf *)send_decode_obj_rooted(rt, root_base, blob->refs[nd->ref_start + 3u]);
            if (f->primary) keel_gc_write_barrier_obj(rt, &f->hdr, &f->primary->hdr);
            if (f->sup_msgs) keel_gc_write_barrier_obj(rt, &f->hdr, &f->sup_msgs->hdr);
            if (f->sup_spans) keel_gc_write_barrier_obj(rt, &f->hdr, &f->sup_spans->hdr);
            if (f->bt_frames) keel_gc_write_barrier_obj(rt, &f->hdr, &f->bt_frames->hdr);
            break;
        }
        case KEEL_OBJ_CLOSURE: {
            KeelObjClosure *cl = (KeelObjClosure *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                cl->captures[k] = cv;
                keel_gc_write_barrier(rt, &cl->hdr, cv);
            }
            break;
        }
        case KEEL_OBJ_EVIDENCE: {
            KeelObjEvidence *ev = (KeelObjEvidence *)obj;
            for (uint32_t k = 0; k < nd->ref_count; k++) {
                KeelVal cv = send_decode_ref_rooted(rt, root_base, blob->vals[nd->ref_start + k]);
                ev->deps[k] = cv;
                keel_gc_write_barrier(rt, &ev->hdr, cv);
            }
            break;
        }
        default:
            break;
        }
    }

    KeelVal res = rt->temp_roots[root_base + (size_t)blob->root.u.node_id];
    keel_gc_root_pop(rt, mark);
    return res;
}

bool keel_sched_clone_consts_from(KeelRt *dst_rt, KeelRt *src_rt, char *err_buf, size_t err_cap) {
    if (!dst_rt || !src_rt || dst_rt->const_count != src_rt->const_count) {
        if (err_buf && err_cap > 0) snprintf(err_buf, err_cap, "const count mismatch during shard boot copy");
        return false;
    }
    for (int32_t i = 0; i < src_rt->const_count; i++) {
        if (src_rt->const_states[i] != KEEL_CONST_DONE) {
            dst_rt->consts[i] = keel_val_unit();
            dst_rt->const_states[i] = KEEL_CONST_UNINIT;
            continue;
        }
        KeelVal v = src_rt->consts[i];
        if (v.tag != KEEL_VAL_OBJ || v.payload == 0) {
            dst_rt->consts[i] = v;
            dst_rt->const_states[i] = KEEL_CONST_DONE;
            continue;
        }
        /* Encode strictly as Data (false): consts must never share old-gen GC objects across shards. */
        KeelSendBlob *blob = keel_send_encode_val(src_rt, v, false, err_buf, err_cap);
        if (!blob) return false;
        dst_rt->consts[i] = keel_send_decode_val(dst_rt, blob);
        keel_send_blob_free(blob);
        dst_rt->const_states[i] = KEEL_CONST_DONE;
    }
    return true;
}

KeelRt *keel_shard_rt_create(KeelExecState *exec, KeelRt *boot_rt, char *err_buf, size_t err_cap) {
    if (!exec || !boot_rt) return NULL;
    KeelRt *shard = keel_rt_create(boot_rt->mod, boot_rt->max_call_depth, boot_rt->gc_stats_enabled);
    shard->backtrace_enabled = boot_rt->backtrace_enabled;
    shard->json_backtrace = boot_rt->json_backtrace;
    shard->capture_output = boot_rt->capture_output;
    shard->embedded_mode = boot_rt->embedded_mode;
    shard->prof = NULL; /* Worker shards stay unprofiled, matching keel_par.c */
    shard->worker_id = 0u; /* Distinct from par worker_id */
    shard->shard_id = keel_atomic_fetch_add_u32(&exec->next_shard_id, 1u);
    /* Rebind shard to the shared KeelExecState (drop its standalone initial exec). */
    KeelExecState *old_exec = shard->exec;
    keel_exec_attach_rt(exec, shard);
    if (old_exec) keel_exec_detach_rt(old_exec);

    if (!keel_sched_clone_consts_from(shard, boot_rt, err_buf, err_cap)) {
        keel_rt_destroy(shard);
        return NULL;
    }
    return shard;
}
