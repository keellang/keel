#include "keel_rt_internal.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(__wasi__)
#include <pthread.h>
#endif

/* ============================================================================
 * Ready Queue & Task Waiter Helpers
 * ============================================================================ */

static void ready_push(KeelRt *rt, KeelReadyAction act) {
    if (rt->ready_len == rt->ready_cap) {
        size_t new_cap = rt->ready_cap ? rt->ready_cap * 2 : 32;
        KeelReadyAction *nb = (KeelReadyAction *)malloc(new_cap * sizeof(KeelReadyAction));
        if (!nb) abort();
        for (size_t i = 0; i < rt->ready_len; i++) {
            nb[i] = rt->ready_buf[(rt->ready_head + i) % rt->ready_cap];
        }
        free(rt->ready_buf);
        rt->ready_buf = nb;
        rt->ready_head = 0;
        rt->ready_cap = new_cap;
    }
    size_t tail = (rt->ready_head + rt->ready_len) % rt->ready_cap;
    rt->ready_buf[tail] = act;
    rt->ready_len++;
}

static KeelReadyAction ready_pop(KeelRt *rt) {
    KeelReadyAction act = rt->ready_buf[rt->ready_head];
    rt->ready_head = (rt->ready_head + 1) % rt->ready_cap;
    rt->ready_len--;
    return act;
}

static void waiter_list_append(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    node->prev = *tail;
    node->next = NULL;
    if (*tail) (*tail)->next = node;
    else *head = node;
    *tail = node;
}

static void waiter_list_unlink(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    if (node->prev) node->prev->next = node->next;
    else *head = node->next;
    if (node->next) node->next->prev = node->prev;
    else *tail = node->prev;
    node->prev = NULL;
    node->next = NULL;
}

/* Under the owning shared object's lock: detach all waiters and clear tok->node
 * BEFORE unlocking so concurrent cancellation never sees or frees a detached node. */
static KeelWaitNode *waiter_list_detach_all_locked(KeelWaitNode **head, KeelWaitNode **tail) {
    KeelWaitNode *list = *head;
    *head = NULL;
    *tail = NULL;
    for (KeelWaitNode *n = list; n != NULL; n = n->next) {
        if (n->token) n->token->node = NULL;
    }
    return list;
}

/* ============================================================================
 * Portable OS Lock Wrapper (Zero Windows/POSIX headers in keel_rt_internal.h)
 * ============================================================================ */

static void *os_lock_alloc(void) {
#if defined(_WIN32)
    SRWLOCK *lk = (SRWLOCK *)malloc(sizeof(SRWLOCK));
    if (!lk) abort();
    InitializeSRWLock(lk);
    return lk;
#elif !defined(__wasi__)
    pthread_mutex_t *lk = (pthread_mutex_t *)malloc(sizeof(pthread_mutex_t));
    if (!lk) abort();
    if (pthread_mutex_init(lk, NULL) != 0) abort();
    return lk;
#else
    return NULL;
#endif
}

static void os_lock_free(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    free(ptr);
#elif !defined(__wasi__)
    pthread_mutex_destroy((pthread_mutex_t *)ptr);
    free(ptr);
#endif
}

static void os_lock_acquire(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    AcquireSRWLockExclusive((SRWLOCK *)ptr);
#elif !defined(__wasi__)
    if (pthread_mutex_lock((pthread_mutex_t *)ptr) != 0) abort();
#endif
}

static void os_lock_release(void *ptr) {
    if (!ptr) return;
#if defined(_WIN32)
    ReleaseSRWLockExclusive((SRWLOCK *)ptr);
#elif !defined(__wasi__)
    if (pthread_mutex_unlock((pthread_mutex_t *)ptr) != 0) abort();
#endif
}

/* ============================================================================
 * Gamma Phase 2: Executor Shared-Handle Registry & Intrusive Teardown List
 * ============================================================================ */

static void shared_list_append_locked(KeelExecState *exec, KeelSharedHdr *sh) {
    sh->all_prev = exec->shared_tail;
    sh->all_next = NULL;
    if (exec->shared_tail) exec->shared_tail->all_next = sh;
    else exec->shared_head = sh;
    exec->shared_tail = sh;
    sh->detached = 0u;
}

static void shared_list_unlink_locked(KeelExecState *exec, KeelSharedHdr *sh) {
    if (sh->detached) return;
    if (sh->all_prev) sh->all_prev->all_next = sh->all_next;
    else exec->shared_head = sh->all_next;
    if (sh->all_next) sh->all_next->all_prev = sh->all_prev;
    else exec->shared_tail = sh->all_prev;
    sh->all_prev = NULL;
    sh->all_next = NULL;
    sh->detached = 1u;
}

static void shared_hdr_init(KeelExecState *exec, KeelSharedHdr *sh, KeelSharedKind kind) {
    sh->kind = (uint32_t)kind;
    keel_atomic_store_u32(&sh->refs, 1u);
    sh->exec = exec;
    sh->all_prev = NULL;
    sh->all_next = NULL;
    sh->torn_down = 0u;
    sh->detached = 1u;
    if (exec) {
        os_lock_acquire(exec->shared_lock);
        shared_list_append_locked(exec, sh);
        os_lock_release(exec->shared_lock);
    }
}

typedef struct SharedReleaseWl {
    KeelSharedHdr *inline_buf[16];
    KeelSharedHdr **items;
    size_t len;
    size_t cap;
} SharedReleaseWl;

static void release_wl_init(SharedReleaseWl *wl) {
    wl->items = wl->inline_buf;
    wl->len = 0u;
    wl->cap = 16u;
}

static void release_wl_fini(SharedReleaseWl *wl) {
    if (wl->items && wl->items != wl->inline_buf) {
        free(wl->items);
    }
    wl->items = NULL;
    wl->len = 0u;
    wl->cap = 0u;
}

static void release_wl_push(SharedReleaseWl *wl, KeelSharedHdr *sh) {
    if (!sh) return;
    if (wl->len == wl->cap) {
        size_t nc = wl->cap * 2u;
        if (nc <= wl->cap || nc > SIZE_MAX / sizeof(KeelSharedHdr *)) abort();
        KeelSharedHdr **nb;
        if (wl->items == wl->inline_buf) {
            nb = (KeelSharedHdr **)malloc(nc * sizeof(KeelSharedHdr *));
            if (!nb) abort();
            memcpy(nb, wl->inline_buf, wl->len * sizeof(KeelSharedHdr *));
        } else {
            nb = (KeelSharedHdr **)realloc(wl->items, nc * sizeof(KeelSharedHdr *));
            if (!nb) abort();
        }
        wl->items = nb;
        wl->cap = nc;
    }
    wl->items[wl->len++] = sh;
}

static void send_blob_free_wl(KeelSendBlob *blob, SharedReleaseWl *wl);

static void shared_release_into_wl(KeelSharedHdr *sh, SharedReleaseWl *wl) {
    if (!sh) return;
    if (!wl) {
        keel_shared_release(sh);
        return;
    }
    if (keel_atomic_fetch_sub_u32(&sh->refs, 1u) != 1u) return;
    release_wl_push(wl, sh);
}

static void shared_destroy_payloads_wl(KeelSharedHdr *sh, SharedReleaseWl *wl) {
    switch ((KeelSharedKind)sh->kind) {
    case KEEL_SHARED_ATOMIC:
        break;
    case KEEL_SHARED_MUTEX: {
        KeelSharedMutex *sm = (KeelSharedMutex *)sh;
        KeelSendBlob *blob = NULL;
        os_lock_acquire(sm->os_lock);
        blob = sm->blob;
        sm->blob = NULL;
        sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
        sm->scalar_val = keel_val_unit();
        os_lock_release(sm->os_lock);
        if (blob) send_blob_free_wl(blob, wl);
        break;
    }
    case KEEL_SHARED_CHANNEL: {
        KeelSharedChannel *sc = (KeelSharedChannel *)sh;
        KeelChanMsg *msgs = NULL;
        size_t head = 0, len = 0, cap = 0;
        KeelWaitNode *readers = NULL;
        os_lock_acquire(sc->os_lock);
        msgs = sc->msgs;
        head = sc->msg_head;
        len = sc->msg_len;
        cap = sc->msg_cap;
        sc->msgs = NULL;
        sc->msg_head = 0;
        sc->msg_len = 0;
        sc->msg_cap = 0;
        sc->closed = 1u;
        readers = waiter_list_detach_all_locked(&sc->readers_head, &sc->readers_tail);
        os_lock_release(sc->os_lock);
        if (msgs && cap > 0) {
            for (size_t i = 0; i < len; i++) {
                KeelChanMsg *cm = &msgs[(head + i) % cap];
                if (cm->is_blob && cm->u.blob) {
                    send_blob_free_wl(cm->u.blob, wl);
                    cm->u.blob = NULL;
                }
            }
        }
        free(msgs);
        while (readers) {
            KeelWaitNode *n = readers;
            readers = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (tok) {
                (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
                keel_token_release(tok);
            }
        }
        break;
    }
    case KEEL_SHARED_TASK: {
        KeelSharedTask *st = (KeelSharedTask *)sh;
        KeelSendBlob *ob = NULL, *fb = NULL;
        KeelWaitNode *waiters = NULL;
        os_lock_acquire(st->os_lock);
        ob = st->outcome_blob;
        fb = st->failure_blob;
        st->outcome_blob = NULL;
        st->failure_blob = NULL;
        st->outcome_is_blob = 0u;
        st->outcome_scalar = keel_val_unit();
        st->owner_local_task = NULL;
        waiters = waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
        os_lock_release(st->os_lock);
        if (ob) send_blob_free_wl(ob, wl);
        if (fb) send_blob_free_wl(fb, wl);
        while (waiters) {
            KeelWaitNode *n = waiters;
            waiters = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (tok) {
                (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
                keel_token_release(tok);
            }
        }
        break;
    }
    }
}

static void shared_free_mem(KeelSharedHdr *sh) {
    switch ((KeelSharedKind)sh->kind) {
    case KEEL_SHARED_ATOMIC:
        break;
    case KEEL_SHARED_MUTEX:
        os_lock_free(((KeelSharedMutex *)sh)->os_lock);
        ((KeelSharedMutex *)sh)->os_lock = NULL;
        break;
    case KEEL_SHARED_CHANNEL:
        os_lock_free(((KeelSharedChannel *)sh)->os_lock);
        ((KeelSharedChannel *)sh)->os_lock = NULL;
        break;
    case KEEL_SHARED_TASK: {
        KeelSharedTask *st = (KeelSharedTask *)sh;
        if (st->owner_inbox) {
            keel_mpsc_release(st->owner_inbox);
            st->owner_inbox = NULL;
        }
        os_lock_free(st->os_lock);
        st->os_lock = NULL;
        break;
    }
    }
    free(sh);
}

KeelExecState *keel_exec_create(void) {
    KeelExecState *exec = (KeelExecState *)calloc(1, sizeof(KeelExecState));
    if (!exec) abort();
    exec->shared_lock = os_lock_alloc();
    keel_atomic_store_u32(&exec->rt_refs, 1u);
    keel_atomic_store_u32(&exec->tearing_down, 0u);
    return exec;
}

void keel_exec_attach_rt(KeelExecState *exec, KeelRt *rt) {
    if (!exec || !rt) return;
    (void)keel_atomic_fetch_add_u32(&exec->rt_refs, 1u);
    rt->exec = exec;
}

void keel_exec_detach_rt(KeelExecState *exec) {
    if (!exec) return;
    if (keel_atomic_fetch_sub_u32(&exec->rt_refs, 1u) != 1u) return;

    keel_atomic_store_u32(&exec->tearing_down, 1u);

    /* Step 1: Detach every remaining KeelShared* from the intrusive list under lock. */
    os_lock_acquire(exec->shared_lock);
    KeelSharedHdr *orphans = exec->shared_head;
    exec->shared_head = NULL;
    exec->shared_tail = NULL;
    for (KeelSharedHdr *sh = orphans; sh != NULL; sh = sh->all_next) {
        sh->detached = 1u;
        sh->torn_down = 1u;
    }
    os_lock_release(exec->shared_lock);

    /* Step 2: Break cycles (Mutex[Option[Node]], Channel[Channel[...]], Task blobs).
     * Child shared_release calls see detached==1 and defer freeing to Step 3. */
    SharedReleaseWl wl;
    release_wl_init(&wl);
    for (KeelSharedHdr *sh = orphans; sh != NULL; sh = sh->all_next) {
        shared_destroy_payloads_wl(sh, &wl);
    }
    /* Drain any non-detached foreign nodes pushed into wl (if any). */
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *dexec = dead->exec;
        if (dexec) {
            os_lock_acquire(dexec->shared_lock);
            if (dead->detached) {
                os_lock_release(dexec->shared_lock);
                continue;
            }
            shared_list_unlink_locked(dexec, dead);
            os_lock_release(dexec->shared_lock);
        }
        shared_destroy_payloads_wl(dead, &wl);
        shared_free_mem(dead);
    }
    release_wl_fini(&wl);

    /* Step 3: Free all detached shared headers and OS locks. */
    KeelSharedHdr *cur = orphans;
    while (cur) {
        KeelSharedHdr *next = cur->all_next;
        shared_free_mem(cur);
        cur = next;
    }

    os_lock_free(exec->shared_lock);
    exec->shared_lock = NULL;
    free(exec);
}

KeelSharedHdr *keel_shared_retain(KeelSharedHdr *sh) {
    if (sh) (void)keel_atomic_fetch_add_u32(&sh->refs, 1u);
    return sh;
}

void keel_shared_release(KeelSharedHdr *sh) {
    if (!sh) return;
    if (keel_atomic_fetch_sub_u32(&sh->refs, 1u) != 1u) return;

    /* Iterative worklist prevents C-stack exhaustion on deep acyclic Channel/Mutex chains. */
    SharedReleaseWl wl;
    release_wl_init(&wl);
    release_wl_push(&wl, sh);
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *exec = dead->exec;
        if (exec) {
            os_lock_acquire(exec->shared_lock);
            if (dead->detached) {
                /* Executor teardown owns freeing this node in Step 3. */
                os_lock_release(exec->shared_lock);
                continue;
            }
            shared_list_unlink_locked(exec, dead);
            os_lock_release(exec->shared_lock);
        }
        shared_destroy_payloads_wl(dead, &wl);
        shared_free_mem(dead);
    }
    release_wl_fini(&wl);
}

KeelSharedAtomic *keel_shared_atomic_new(KeelExecState *exec, uint8_t val_kind, int64_t payload) {
    KeelSharedAtomic *sa = (KeelSharedAtomic *)calloc(1, sizeof(KeelSharedAtomic));
    if (!sa) abort();
    sa->val_kind = val_kind;
    keel_atomic_store_i64(&sa->payload, payload);
    shared_hdr_init(exec, &sa->hdr, KEEL_SHARED_ATOMIC);
    return sa;
}

KeelSharedMutex *keel_shared_mutex_new(KeelExecState *exec) {
    KeelSharedMutex *sm = (KeelSharedMutex *)calloc(1, sizeof(KeelSharedMutex));
    if (!sm) abort();
    sm->os_lock = os_lock_alloc();
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
    sm->scalar_val = keel_val_unit();
    shared_hdr_init(exec, &sm->hdr, KEEL_SHARED_MUTEX);
    return sm;
}

KeelSharedChannel *keel_shared_channel_new(KeelExecState *exec) {
    KeelSharedChannel *sc = (KeelSharedChannel *)calloc(1, sizeof(KeelSharedChannel));
    if (!sc) abort();
    sc->os_lock = os_lock_alloc();
    shared_hdr_init(exec, &sc->hdr, KEEL_SHARED_CHANNEL);
    return sc;
}

KeelSharedTask *keel_shared_task_new(KeelExecState *exec, KeelRt *owner_rt, uint32_t task_id,
                                     KeelObjTask *local_task) {
    KeelSharedTask *st = (KeelSharedTask *)calloc(1, sizeof(KeelSharedTask));
    if (!st) abort();
    st->os_lock = os_lock_alloc();
    st->task_id = task_id;
    st->owner_rt = owner_rt;
    st->owner_inbox = (owner_rt && owner_rt->inbox) ? keel_mpsc_retain(owner_rt->inbox) : NULL;
    st->owner_local_task = local_task;
    st->cancel_gen = owner_rt ? (++owner_rt->next_wait_gen) : 1u;
    if (st->cancel_gen == 0u) st->cancel_gen = owner_rt ? (++owner_rt->next_wait_gen) : 1u;
    st->outcome_scalar = keel_val_unit();
    shared_hdr_init(exec, &st->hdr, KEEL_SHARED_TASK);
    return st;
}

KeelObjAtomic *keel_wrap_shared_atomic(KeelRt *rt, KeelSharedAtomic *sa) {
    KeelObjAtomic *a = (KeelObjAtomic *)keel_gc_alloc_old(rt, KEEL_OBJ_ATOMIC, sizeof(KeelObjAtomic));
    a->shared = (KeelSharedAtomic *)keel_shared_retain(&sa->hdr);
    return a;
}

KeelObjMutex *keel_wrap_shared_mutex(KeelRt *rt, KeelSharedMutex *sm) {
    KeelObjMutex *m = (KeelObjMutex *)keel_gc_alloc_old(rt, KEEL_OBJ_MUTEX, sizeof(KeelObjMutex));
    m->shared = (KeelSharedMutex *)keel_shared_retain(&sm->hdr);
    m->val = keel_val_unit();
    m->local_dirty = 0u;
    return m;
}

KeelObjChannel *keel_wrap_shared_channel(KeelRt *rt, KeelSharedChannel *sc) {
    KeelObjChannel *ch = (KeelObjChannel *)keel_gc_alloc_old(rt, KEEL_OBJ_CHANNEL, sizeof(KeelObjChannel));
    ch->shared = (KeelSharedChannel *)keel_shared_retain(&sc->hdr);
    return ch;
}

KeelObjTask *keel_wrap_shared_task(KeelRt *rt, KeelSharedTask *st) {
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    t->shared = (KeelSharedTask *)keel_shared_retain(&st->hdr);
    t->task_id = st->task_id;
    /* Every decoded Task wrapper is a proxy (even on st->owner_rt), because it has
     * no execution frame or local outcome_val/outcome_failure fields. */
    t->is_remote_proxy = 1u;
    t->done = (uint8_t)(keel_atomic_load_u32(&st->done) != 0u ? 1u : 0u);
    t->has_failure = (uint8_t)(keel_atomic_load_u32(&st->has_failure) != 0u ? 1u : 0u);
    t->outcome_val = keel_val_unit();
    t->resume_val = keel_val_unit();
    return t;
}

/* ============================================================================
 * Gamma Phase 2: Generation-Tagged Per-Shard MPSC Inbox
 * ============================================================================ */

static void mpsc_msg_dispose(KeelMpscMsg *m) {
    if (!m) return;
    if (m->is_blob && m->payload_blob) {
        keel_send_blob_free(m->payload_blob);
        m->payload_blob = NULL;
    }
    if (m->tok) {
        keel_token_release(m->tok);
        m->tok = NULL;
    }
    if (m->shared_task) {
        keel_shared_release(&m->shared_task->hdr);
        m->shared_task = NULL;
    }
    free(m);
}

KeelMpscInbox *keel_mpsc_create(void) {
    KeelMpscInbox *in = (KeelMpscInbox *)calloc(1, sizeof(KeelMpscInbox));
    if (!in) abort();
    keel_atomic_store_u32(&in->refs, 1u);
    in->os_lock = os_lock_alloc();
    return in;
}

KeelMpscInbox *keel_mpsc_retain(KeelMpscInbox *inbox) {
    if (inbox) (void)keel_atomic_fetch_add_u32(&inbox->refs, 1u);
    return inbox;
}

void keel_mpsc_release(KeelMpscInbox *inbox) {
    if (!inbox) return;
    if (keel_atomic_fetch_sub_u32(&inbox->refs, 1u) != 1u) return;
    keel_mpsc_close_and_drain(inbox);
    os_lock_free(inbox->os_lock);
    inbox->os_lock = NULL;
    free(inbox);
}

bool keel_mpsc_push_msg(KeelMpscInbox *inbox, KeelMpscMsg *msg) {
    if (!inbox || !msg) {
        mpsc_msg_dispose(msg);
        return false;
    }
    msg->next = NULL;
    void (*wake_fn)(void *) = NULL;
    void *wake_ctx = NULL;
    os_lock_acquire(inbox->os_lock);
    if (inbox->closed) {
        os_lock_release(inbox->os_lock);
        mpsc_msg_dispose(msg);
        return false;
    }
    if (inbox->tail) inbox->tail->next = msg;
    else inbox->head = msg;
    inbox->tail = msg;
    (void)keel_atomic_fetch_add_u32(&inbox->approx_len, 1u);
    wake_fn = inbox->wake_fn;
    wake_ctx = inbox->wake_ctx;
    os_lock_release(inbox->os_lock);
    if (wake_fn) wake_fn(wake_ctx);
    return true;
}

static KeelMpscMsg *mpsc_take_all(KeelMpscInbox *inbox) {
    if (!inbox || keel_atomic_load_u32(&inbox->approx_len) == 0u) return NULL;
    os_lock_acquire(inbox->os_lock);
    KeelMpscMsg *head = inbox->head;
    inbox->head = NULL;
    inbox->tail = NULL;
    keel_atomic_store_u32(&inbox->approx_len, 0u);
    os_lock_release(inbox->os_lock);
    return head;
}

void keel_mpsc_close_and_drain(KeelMpscInbox *inbox) {
    if (!inbox) return;
    os_lock_acquire(inbox->os_lock);
    inbox->closed = 1u;
    KeelMpscMsg *head = inbox->head;
    inbox->head = NULL;
    inbox->tail = NULL;
    keel_atomic_store_u32(&inbox->approx_len, 0u);
    os_lock_release(inbox->os_lock);
    while (head) {
        KeelMpscMsg *next = head->next;
        mpsc_msg_dispose(head);
        head = next;
    }
}

/* keel_mpsc_destroy removed: lifetime is governed by keel_mpsc_retain/release. */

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

static void send_blob_free_wl(KeelSendBlob *blob, SharedReleaseWl *wl) {
    if (!blob) return;
    if (blob->shared_handles) {
        for (uint32_t i = 0; i < blob->shared_count; i++) {
            if (blob->shared_handles[i]) {
                shared_release_into_wl(blob->shared_handles[i], wl);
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

void keel_send_blob_free(KeelSendBlob *blob) {
    if (!blob) return;
    SharedReleaseWl wl;
    release_wl_init(&wl);
    send_blob_free_wl(blob, &wl);
    while (wl.len > 0u) {
        KeelSharedHdr *dead = wl.items[--wl.len];
        KeelExecState *exec = dead->exec;
        if (exec) {
            os_lock_acquire(exec->shared_lock);
            if (dead->detached) {
                os_lock_release(exec->shared_lock);
                continue;
            }
            shared_list_unlink_locked(exec, dead);
            os_lock_release(exec->shared_lock);
        }
        shared_destroy_payloads_wl(dead, &wl);
        shared_free_mem(dead);
    }
    release_wl_fini(&wl);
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
    os_lock_acquire(st->os_lock);
    if (st->outcome_encoded != 0u) {
        os_lock_release(st->os_lock);
        return;
    }
    st->outcome_encoded = 1u;
    os_lock_release(st->os_lock);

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

    os_lock_acquire(st->os_lock);
    keel_atomic_store_u32(&st->has_failure, final_fail);
    st->outcome_blob = ob;
    st->failure_blob = fb;
    st->outcome_is_blob = is_blob;
    st->outcome_scalar = scalar;
    st->outcome_encoded = 2u;
    os_lock_release(st->os_lock);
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
    shard->embedded_mode = boot_rt->embedded_mode;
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

/* ============================================================================
 * Token Unlink, Wake, and Waiter Helpers (Atomic CAS + MPSC Inbox)
 * ============================================================================ */

void keel_token_unlink_waiter(KeelWaitToken *tok) {
    if (!tok) return;
    if (tok->kind == KEEL_WAIT_NET_READ || tok->kind == KEEL_WAIT_NET_WRITE ||
        tok->kind == KEEL_WAIT_TIMER) {
        keel_reactor_unlink_waiter(tok);
        return;
    }
    if (tok->kind == KEEL_WAIT_CHANNEL && tok->shared_channel) {
        KeelSharedChannel *sc = tok->shared_channel;
        KeelWaitNode *n = NULL;
        os_lock_acquire(sc->os_lock);
        if (tok->node) {
            n = tok->node;
            waiter_list_unlink(&sc->readers_head, &sc->readers_tail, n);
            tok->node = NULL;
        }
        os_lock_release(sc->os_lock);
        if (n) {
            keel_wait_node_free(n);
            keel_token_release(tok); /* drop channel waiter-list ref */
        }
        return;
    }
    if (tok->kind == KEEL_WAIT_TASK && tok->shared_target_task) {
        KeelSharedTask *st = tok->shared_target_task;
        KeelWaitNode *n = NULL;
        os_lock_acquire(st->os_lock);
        if (tok->node) {
            n = tok->node;
            waiter_list_unlink(&st->waiters_head, &st->waiters_tail, n);
            tok->node = NULL;
        }
        os_lock_release(st->os_lock);
        if (n) {
            keel_wait_node_free(n);
            keel_token_release(tok); /* drop target-task waiter-list ref */
        }
        return;
    }
}

static bool token_wake_local(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val) {
    if (!tok || !keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) return false;
    keel_atomic_store_u32(&tok->runnable, 1u);
    keel_token_unlink_waiter(tok);
    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_RESUME;
    act.task = tok->task;
    act.token = tok;
    act.resume_val = resume_val;
    keel_token_retain(tok);
    ready_push(rt, act);
    return true;
}

bool keel_sched_token_wake(KeelRt *rt, KeelWaitToken *tok, KeelVal resume_val) {
    return token_wake_local(rt, tok, resume_val);
}

static void task_cancel_with_span(KeelRt *rt, KeelObjTask *task, KeelSpan at);

size_t keel_sched_drain_inbox(KeelRt *rt) {
    if (!rt || !rt->inbox) return 0u;
    KeelMpscMsg *head = mpsc_take_all(rt->inbox);
    size_t processed = 0u;
    while (head) {
        KeelMpscMsg *msg = head;
        head = msg->next;
        msg->next = NULL;
        processed++;

        if (msg->kind == KEEL_MPSC_TASK_CANCEL) {
            KeelSharedTask *st = msg->shared_task;
            msg->shared_task = NULL;
            if (st && st->owner_rt == rt && st->cancel_gen == msg->expected_gen) {
                KeelObjTask *target = NULL;
                os_lock_acquire(st->os_lock);
                target = st->owner_local_task;
                os_lock_release(st->os_lock);
                if (target && !target->done) {
                    task_cancel_with_span(rt, target, msg->cancel_span);
                }
            } else {
                rt->inbox->stale_dropped++;
            }
            if (st) keel_shared_release(&st->hdr);
            free(msg);
            continue;
        }

        KeelWaitToken *tok = msg->tok;
        msg->tok = NULL;
        bool valid = tok != NULL &&
                     tok->owner_rt == rt &&
                     tok->gen == msg->expected_gen &&
                     keel_atomic_load_u32(&tok->state) == (uint32_t)KEEL_WAIT_STATE_WOKEN &&
                     tok->task != NULL &&
                     !tok->task->done &&
                     tok->task->active_wait == tok;
        if (!valid) {
            rt->inbox->stale_dropped++;
            if (msg->is_blob && msg->payload_blob) {
                keel_send_blob_free(msg->payload_blob);
                msg->payload_blob = NULL;
            }
            if (tok) keel_token_release_on(rt, tok);
            free(msg);
            continue;
        }

        KeelVal resume_val = keel_val_unit();
        if (msg->kind == KEEL_MPSC_CHAN_CLOSE || msg->is_none) {
            resume_val = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        } else if (msg->kind == KEEL_MPSC_CHAN_MSG) {
            KeelVal payload = msg->scalar_val;
            if (msg->is_blob && msg->payload_blob) {
                payload = keel_send_decode_val(rt, msg->payload_blob);
                keel_send_blob_free(msg->payload_blob);
                msg->payload_blob = NULL;
            }
            size_t mark = rt->temp_root_count;
            size_t r_p = keel_gc_root_push(rt, payload);
            resume_val = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_p)->hdr);
            keel_gc_root_pop(rt, mark);
        }

        /* Transfer msg's ref to ready_buf action; release active_wait only in ready_pop. */
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.task = tok->task;
        act.token = tok;
        act.resume_val = resume_val;
        ready_push(rt, act);
        free(msg);
    }
    return processed;
}

static void wake_channel_waiter_cross(KeelRt *sender_rt, KeelWaitToken *tok, bool is_none,
                                      KeelVal scalar_msg, KeelSendBlob *blob_for_single_use) {
    if (tok->owner_rt == sender_rt) {
        KeelVal wrapped;
        if (is_none) {
            wrapped = keel_val_obj(&keel_alloc_variant0(sender_rt, "Option", "None")->hdr);
        } else if (blob_for_single_use) {
            KeelVal dec = keel_send_decode_val(sender_rt, blob_for_single_use);
            keel_send_blob_free(blob_for_single_use);
            blob_for_single_use = NULL;
            size_t mark = sender_rt->temp_root_count;
            size_t r_v = keel_gc_root_push(sender_rt, dec);
            wrapped = keel_val_obj(&keel_alloc_variant1(sender_rt, "Option", "Some", r_v)->hdr);
            keel_gc_root_pop(sender_rt, mark);
        } else {
            size_t mark = sender_rt->temp_root_count;
            size_t r_v = keel_gc_root_push(sender_rt, scalar_msg);
            wrapped = keel_val_obj(&keel_alloc_variant1(sender_rt, "Option", "Some", r_v)->hdr);
            keel_gc_root_pop(sender_rt, mark);
        }
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.task = tok->task;
        act.token = tok; /* transfers caller's ref */
        act.resume_val = wrapped;
        ready_push(sender_rt, act);
        return;
    }

    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = is_none ? KEEL_MPSC_CHAN_CLOSE : KEEL_MPSC_CHAN_MSG;
    msg->is_none = is_none ? 1u : 0u;
    msg->expected_gen = tok->gen;
    msg->tok = tok; /* transfers caller's ref */
    if (!is_none) {
        if (blob_for_single_use) {
            msg->is_blob = 1u;
            msg->payload_blob = blob_for_single_use;
        } else {
            msg->is_blob = 0u;
            msg->scalar_val = scalar_msg;
        }
    }
    (void)keel_mpsc_push_msg(tok->inbox, msg);
}

static void wake_task_waiter_cross(KeelRt *finisher_rt, KeelWaitToken *tok) {
    if (finisher_rt != NULL && tok->owner_rt == finisher_rt) {
        keel_atomic_store_u32(&tok->runnable, 1u);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_RESUME;
        act.task = tok->task;
        act.token = tok; /* transfers caller's ref */
        act.resume_val = keel_val_unit();
        ready_push(finisher_rt, act);
        return;
    }
    if (!tok->inbox) {
        keel_token_release(tok);
        return;
    }
    KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
    if (!msg) abort();
    msg->kind = KEEL_MPSC_TASK_DONE;
    msg->expected_gen = tok->gen;
    msg->tok = tok; /* transfers caller's ref */
    (void)keel_mpsc_push_msg(tok->inbox, msg);
}

void keel_sched_task_active_add(KeelRt *rt, KeelObjTask *t) {
    if (t->in_active_list) return;
    t->active_prev = rt->active_tasks_tail;
    t->active_next = NULL;
    if (rt->active_tasks_tail) rt->active_tasks_tail->active_next = t;
    else rt->active_tasks_head = t;
    rt->active_tasks_tail = t;
    t->in_active_list = 1;
}

void keel_sched_task_active_remove(KeelRt *rt, KeelObjTask *t) {
    if (!t->in_active_list) return;
    if (t->active_prev) t->active_prev->active_next = t->active_next;
    else rt->active_tasks_head = t->active_next;
    if (t->active_next) t->active_next->active_prev = t->active_prev;
    else rt->active_tasks_tail = t->active_prev;
    t->active_prev = NULL;
    t->active_next = NULL;
    t->in_active_list = 0;
}

KeelObjScope *keel_sched_alloc_scope(KeelRt *rt) {
    KeelObjScope *sc = (KeelObjScope *)keel_gc_alloc_young(rt, KEEL_OBJ_SCOPE, sizeof(KeelObjScope));
    sc->len = 0;
    sc->tasks = NULL;
    return sc;
}

static void scope_add_task_rooted(KeelRt *rt, size_t scope_root, KeelObjTask *child) {
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
    size_t cap = sc->tasks ? sc->tasks->cap : 0;
    if (sc->len == cap) {
        size_t new_cap = cap ? cap * 2 : 8;
        KeelObjValArray *na = keel_alloc_val_array(rt, new_cap);
        sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
        if (sc->tasks && sc->len > 0) {
            for (size_t i = 0; i < sc->len; i++) {
                na->items[i] = sc->tasks->items[i];
                keel_gc_write_barrier(rt, &na->hdr, na->items[i]);
            }
        }
        sc->tasks = na;
        keel_gc_write_barrier_obj(rt, &sc->hdr, &na->hdr);
    }
    KeelVal cv = keel_val_obj(&child->hdr);
    sc->tasks->items[sc->len++] = cv;
    keel_gc_write_barrier(rt, &sc->tasks->hdr, cv);
}

KeelObjTask *keel_sched_task_create_rooted(KeelRt *rt, size_t scope_root) {
    KeelObjTask *t = (KeelObjTask *)keel_gc_alloc_old(rt, KEEL_OBJ_TASK, sizeof(KeelObjTask));
    KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[scope_root]);
    t->task_id = rt->next_task_id++;
    t->shared = keel_shared_task_new(rt->exec, rt, t->task_id, t);
    t->scope = sc;
    if (sc) keel_gc_write_barrier_obj(rt, &t->hdr, &sc->hdr);
    keel_sched_task_active_add(rt, t);
    return t;
}

static void task_finish(KeelRt *rt, KeelObjTask *task, bool is_failure, KeelVal val, KeelObjFailure *fail) {
    if (task->done) return;
    task->done = 1;
    task->has_failure = is_failure ? 1 : 0;
    if (is_failure) {
        task->outcome_failure = fail;
        task->outcome_val = keel_val_unit();
        if (fail) keel_gc_write_barrier_obj(rt, &task->hdr, &fail->hdr);
    } else {
        task->outcome_val = val;
        task->outcome_failure = NULL;
        keel_gc_write_barrier(rt, &task->hdr, val);
    }
    if (task->active_wait) {
        KeelWaitToken *tok = task->active_wait;
        task->active_wait = NULL;
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_unlink_waiter(tok);
        keel_token_release_on(rt, tok);
    }
    while (task->top_frame) {
        KeelFrame *f = task->top_frame;
        if (rt->prof && f->kind == KEEL_FRAME_LLVM) {
            keel_prof_frame_exit(rt, task, f);
        }
        keel_prof_detach_frame(rt, f);
        task->top_frame = f->parent;
        keel_frame_free_rt(rt, f);
    }
    if (task->prof_depths) {
        keel_prof_free_task_depths(task->prof_depths);
        task->prof_depths = NULL;
    }
    keel_sched_task_active_remove(rt, task);

    /* Publish outcome outside task lock, then mark done and detach all waiters under lock. */
    KeelSharedTask *st = task->shared;
    if (!st) return;
    os_lock_acquire(st->os_lock);
    st->owner_local_task = NULL;
    uint32_t is_exp = keel_atomic_load_u32(&st->exported);
    if (st->outcome_encoded == 0u) {
        keel_atomic_store_u32(&st->has_failure, is_failure ? 1u : 0u);
        if (is_exp == 0u && !is_failure && val.tag != KEEL_VAL_OBJ) {
            st->outcome_is_blob = 0u;
            st->outcome_scalar = val;
        }
    }
    os_lock_release(st->os_lock);

    if (is_exp != 0u) {
        PendingTaskExportList exp_pending;
        memset(&exp_pending, 0, sizeof(exp_pending));
        task_export_outcome_unlocked(rt, task, st, &exp_pending);
        for (size_t i = 0; i < exp_pending.len; i++) {
            PendingTaskExport pe = exp_pending.items[i];
            task_export_outcome_unlocked(rt, pe.local_task, pe.shared_task, &exp_pending);
            keel_shared_release(&pe.shared_task->hdr);
        }
        free(exp_pending.items);
    }

    KeelWaitNode *waiters = NULL;
    os_lock_acquire(st->os_lock);
    keel_atomic_store_u32(&st->done, 1u);
    waiters = waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
    os_lock_release(st->os_lock);

    while (waiters) {
        KeelWaitNode *n = waiters;
        waiters = n->next;
        KeelWaitToken *tok = n->token;
        keel_wait_node_free(n);
        if (!tok) continue;
        if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
            wake_task_waiter_cross(rt, tok);
        } else {
            keel_token_release(tok);
        }
    }
}

void keel_shared_task_abandon(KeelSharedTask *st) {
    if (!st) return;
    KeelWaitNode *waiters = NULL;
    os_lock_acquire(st->os_lock);
    st->owner_local_task = NULL;
    if (keel_atomic_load_u32(&st->done) == 0u) {
        keel_atomic_store_u32(&st->has_failure, 1u);
        keel_atomic_store_u32(&st->done, 1u);
        waiters = waiter_list_detach_all_locked(&st->waiters_head, &st->waiters_tail);
    }
    os_lock_release(st->os_lock);

    while (waiters) {
        KeelWaitNode *n = waiters;
        waiters = n->next;
        KeelWaitToken *tok = n->token;
        keel_wait_node_free(n);
        if (!tok) continue;
        if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
            wake_task_waiter_cross(NULL, tok);
        } else {
            keel_token_release(tok);
        }
    }
}

static void task_interrupt(KeelRt *rt, KeelObjTask *task, KeelObjFailure *reason) {
    if (!task || task->done) return;
    KeelWaitToken *tok = task->active_wait;
    if (!tok) return;
    if (task == rt->current_task) rt->step_yielded = true;

    if (tok->kind == KEEL_WAIT_LAUNCH) {
        task->active_wait = NULL;
        bool was_runnable = (keel_atomic_load_u32(&tok->runnable) != 0u);
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_release_on(rt, tok);
        if (was_runnable) {
            task_finish(rt, task, true, keel_val_unit(), reason);
        }
        return;
    }

    if (tok->kind == KEEL_WAIT_YIELD) {
        task->active_wait = NULL;
        (void)keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED);
        keel_atomic_store_u32(&tok->runnable, 0u);
        keel_token_release_on(rt, tok);
        KeelReadyAction act;
        memset(&act, 0, sizeof(act));
        act.kind = KEEL_ACT_INTERRUPT;
        act.task = task;
        act.cancel_err = reason;
        ready_push(rt, act);
        return;
    }

    /* Atomic WAITING -> CANCELLED race against cross-shard sender / closer / task_finish. */
    if (!keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_CANCELLED)) {
        /* A waker already won WOKEN and enqueued (or is enqueueing) a resume message.
         * Retain active_wait until resume drains; record pending_cancel for next check. */
        task->pending_cancel = reason;
        keel_gc_write_barrier_obj(rt, &task->hdr, &reason->hdr);
        return;
    }

    task->active_wait = NULL;
    keel_atomic_store_u32(&tok->runnable, 0u);
    keel_token_unlink_waiter(tok);
    keel_token_release_on(rt, tok);

    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_INTERRUPT;
    act.task = task;
    act.cancel_err = reason;
    ready_push(rt, act);
}

static void task_cancel_with_span(KeelRt *rt, KeelObjTask *task, KeelSpan at) {
    if (!task || task->done) return;
    if (task->is_remote_proxy) {
        KeelSharedTask *st = task->shared;
        if (!st || keel_atomic_load_u32(&st->done) != 0u) return;
        if (st->owner_rt == rt) {
            KeelObjTask *target = NULL;
            os_lock_acquire(st->os_lock);
            if (keel_atomic_load_u32(&st->done) == 0u) {
                target = st->owner_local_task;
            }
            os_lock_release(st->os_lock);
            if (target) task_cancel_with_span(rt, target, at);
            return;
        }
        if (!st->owner_inbox) return;
        KeelMpscMsg *msg = (KeelMpscMsg *)calloc(1, sizeof(KeelMpscMsg));
        if (!msg) abort();
        msg->kind = KEEL_MPSC_TASK_CANCEL;
        msg->expected_gen = st->cancel_gen;
        msg->shared_task = (KeelSharedTask *)keel_shared_retain(&st->hdr);
        msg->cancel_span = at;
        (void)keel_mpsc_push_msg(st->owner_inbox, msg);
        return;
    }
    KeelObjFailure *reason = keel_alloc_failure(rt, "cancelled", 9, at);
    if (task->active_wait) {
        task_interrupt(rt, task, reason);
    } else {
        task->pending_cancel = reason;
        keel_gc_write_barrier_obj(rt, &task->hdr, &reason->hdr);
    }
}

static void task_cancel(KeelRt *rt, KeelObjTask *task, int32_t span_id) {
    task_cancel_with_span(rt, task, keel_get_span(rt, span_id));
}

void keel_sched_task_schedule_launch(KeelRt *rt, KeelObjTask *task) {
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) abort();
    tok->kind = KEEL_WAIT_LAUNCH;
    keel_atomic_store_u32(&tok->refs, 1u);
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->task = task;
    task->active_wait = tok;

    KeelReadyAction act;
    memset(&act, 0, sizeof(act));
    act.kind = KEEL_ACT_LAUNCH;
    act.task = task;
    act.token = tok;
    keel_token_retain(tok);
    ready_push(rt, act);
}

static void task_park_yield(KeelRt *rt, KeelObjTask *task, KeelVal resume_val) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) abort();
    tok->kind = KEEL_WAIT_YIELD;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + queued resume */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WOKEN);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->task = task;
    task->active_wait = tok;

    KeelReadyAction act = {
        .kind = KEEL_ACT_RESUME, .task = task, .token = tok, .resume_val = resume_val
    };
    ready_push(rt, act);

    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

void keel_sched_park_yield(KeelRt *rt, KeelObjTask *task, KeelVal resume_val) {
    task_park_yield(rt, task, resume_val);
}

void keel_sched_park_token(KeelRt *rt, KeelObjTask *task, KeelWaitToken *tok) {
    if (task == rt->current_task) rt->step_yielded = true;
    task->active_wait = tok;
    if (task->pending_cancel) {
        KeelObjFailure *reason = task->pending_cancel;
        task->pending_cancel = NULL;
        task_interrupt(rt, task, reason);
    }
}

static void task_park_channel(KeelRt *rt, KeelObjTask *task, KeelSharedChannel *sc) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_CHANNEL;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + channel waiter list */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->task = task;
    tok->shared_channel = (KeelSharedChannel *)keel_shared_retain(&sc->hdr);
    tok->node = node;
    node->token = tok;
    waiter_list_append(&sc->readers_head, &sc->readers_tail, node);
    task->active_wait = tok;
}

static void task_park_task(KeelRt *rt, KeelObjTask *task, KeelSharedTask *st) {
    if (task == rt->current_task) rt->step_yielded = true;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) abort();
    tok->kind = KEEL_WAIT_TASK;
    keel_atomic_store_u32(&tok->refs, 2u); /* active_wait + task waiter list */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->task = task;
    tok->shared_target_task = (KeelSharedTask *)keel_shared_retain(&st->hdr);
    tok->node = node;
    node->token = tok;
    waiter_list_append(&st->waiters_head, &st->waiters_tail, node);
    task->active_wait = tok;
}

/* ============================================================================
 * Cross-Thread Shared Mutex Helpers (No m->has_cached_guard!)
 * ============================================================================ */

void keel_gc_free_mutex_aux(KeelObjMutex *m) {
    if (!m) return;
    if (m->shared) {
        KeelSharedMutex *sm = m->shared;
        m->shared = NULL;
        keel_shared_release(&sm->hdr);
    }
    m->val = keel_val_unit();
    m->local_dirty = 0u;
}

static void mutex_unlock_rt(KeelRt *rt, KeelObjMutex *m, bool poison) {
    if (!m || !m->shared) return;
    KeelSharedMutex *sm = m->shared;
    KeelSendBlob *old_blob = NULL;
    if (!poison && m->local_dirty) {
        if (m->val.tag != KEEL_VAL_OBJ || m->val.payload == 0) {
            old_blob = sm->blob;
            sm->blob = NULL;
            sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
            sm->scalar_val = m->val;
        } else {
            char ebuf[128];
            KeelSendBlob *nb = keel_send_encode_val(rt, m->val, true, ebuf, sizeof(ebuf));
            if (nb) {
                old_blob = sm->blob;
                sm->blob = nb;
                sm->mode = (uint8_t)KEEL_MTX_VAL_BLOB;
            } else {
                poison = true;
            }
        }
    }
    m->val = keel_val_unit();
    m->local_dirty = 0u;
    sm->locked = 0u;
    if (poison) sm->poisoned = 1u;
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    os_lock_release(sm->os_lock);
    if (old_blob) keel_send_blob_free(old_blob);
    if (rt && rt->held_mutex_count > 0) {
        rt->held_mutex_count--;
    }
}

void keel_mutex_unlock_abandoned(KeelObjMutex *m) {
    if (!m || !m->shared) return;
    KeelSharedMutex *sm = m->shared;
    if (keel_atomic_load_ptr(&sm->owner_rt) == 0u) return;
    m->val = keel_val_unit();
    m->local_dirty = 0u;
    sm->locked = 0u;
    keel_atomic_store_ptr(&sm->owner_rt, 0u);
    os_lock_release(sm->os_lock);
}

static int32_t step_cont_mutex_lock(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=mutex, [1]=cb_result */
    KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]);
    if (m) mutex_unlock_rt(rt, m, false);
    f->hdr.result = f->hdr.slots[1];
    return KEEL_STEP_DONE;
}

static int32_t step_cont_const_init(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=val */
    int32_t idx = f->cont_aux0;
    rt->consts[idx] = f->hdr.slots[0];
    rt->const_states[idx] = KEEL_CONST_DONE;
    f->hdr.result = f->hdr.slots[0];
    return KEEL_STEP_DONE;
}

static KeelVal materialize_task_join_result(KeelRt *rt, KeelObjTask *target) {
    KeelSharedTask *st = target->shared;
    keel_atomic_store_u32(&st->joined, 1u);
    size_t mark = rt->temp_root_count;
    KeelVal out;
    if (!target->is_remote_proxy) {
        if (target->has_failure) {
            size_t rf = keel_gc_root_push(rt, target->outcome_failure
                ? keel_val_obj(&target->outcome_failure->hdr) : keel_val_unit());
            out = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Err", rf)->hdr);
        } else {
            size_t rv = keel_gc_root_push(rt, target->outcome_val);
            out = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", rv)->hdr);
        }
        keel_gc_root_pop(rt, mark);
        return out;
    }

    os_lock_acquire(st->os_lock);
    bool has_fail = (keel_atomic_load_u32(&st->has_failure) != 0u);
    KeelSendBlob *fb = st->failure_blob;
    KeelSendBlob *ob = st->outcome_blob;
    bool is_blob = (st->outcome_is_blob != 0u);
    KeelVal scalar = st->outcome_scalar;
    os_lock_release(st->os_lock);

    KeelVal dec = keel_val_unit();
    if (has_fail) {
        dec = fb ? keel_send_decode_val(rt, fb) : keel_val_obj(&keel_alloc_failure(rt, "panic", 5, keel_no_span())->hdr);
    } else if (is_blob && ob) {
        dec = keel_send_decode_val(rt, ob);
    } else {
        dec = scalar;
    }

    size_t r_dec = keel_gc_root_push(rt, dec);
    out = keel_val_obj(&keel_alloc_variant1(rt, "Result", has_fail ? "Err" : "Ok", r_dec)->hdr);
    keel_gc_root_pop(rt, mark);
    return out;
}

static int32_t step_cont_task_join(KeelRt *rt, KeelFrame *f) {
    /* slots: [0]=target_task */
    KeelObjTask *target = (KeelObjTask *)keel_val_as_obj(f->hdr.slots[0]);
    KeelSharedTask *st = target->shared;
    if (keel_atomic_load_u32(&st->done) == 0u) {
        os_lock_acquire(st->os_lock);
        if (keel_atomic_load_u32(&st->done) == 0u) {
            task_park_task(rt, rt->current_task, st);
            os_lock_release(st->os_lock);
            if (rt->current_task->pending_cancel) {
                KeelObjFailure *reason = rt->current_task->pending_cancel;
                rt->current_task->pending_cancel = NULL;
                task_interrupt(rt, rt->current_task, reason);
            }
            return KEEL_STEP_SUSPENDED;
        }
        os_lock_release(st->os_lock);
    }
    f->hdr.result = materialize_task_join_result(rt, target);
    return KEEL_STEP_DONE;
}

/* Async_scope slots:
 *   [0] = prev_scope
 *   [1] = cur_scope
 *   [2] = outcome_val
 *   [3] = outcome_fail (VObj(Failure) or VUnit)
 *   [4] = batch_list (VObj(ValArray) reversed LIFO snapshot, or VUnit)
 */
static int32_t step_cont_async_scope(KeelRt *rt, KeelFrame *f) {
    KeelObjTask *owner = rt->current_task;
    for (;;) {
        if (f->cont_state == 0) {
            /* Body finished normally; outcome_val already in slot[2] */
            f->cont_state = 1;
            continue;
        }
        if (f->cont_state == 1) {
            /* Drain batch from cur_scope in LIFO order */
            KeelObjScope *sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
            if (sc && sc->len > 0) {
                size_t n = sc->len;
                KeelObjValArray *batch = keel_alloc_val_array(rt, n);
                sc = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[1]);
                for (size_t i = 0; i < n; i++) {
                    KeelVal child = sc->tasks->items[n - 1 - i];
                    batch->items[i] = child;
                    keel_gc_write_barrier(rt, &batch->hdr, child);
                    sc->tasks->items[n - 1 - i] = keel_val_unit();
                }
                sc->len = 0;
                f->hdr.slots[4] = keel_val_obj(&batch->hdr);
                f->cont_aux0 = 0;         /* batch_idx */
                f->cont_aux1 = (int32_t)n; /* batch_len */

                /* Cancel every child in this batch in LIFO order */
                for (size_t i = 0; i < n; i++) {
                    batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
                    KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[i]);
                    task_cancel(rt, child, f->last_span);
                }
                f->cont_state = 2;
                continue;
            }
            /* Scope completely drained: restore previous scope */
            KeelObjScope *prev = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[0]);
            owner->scope = prev;
            if (prev) keel_gc_write_barrier_obj(rt, &owner->hdr, &prev->hdr);

            KeelObjFailure *fail = (KeelObjFailure *)keel_val_as_obj(f->hdr.slots[3]);
            if (fail) {
                owner->pending_panic = fail;
                keel_gc_write_barrier_obj(rt, &owner->hdr, &fail->hdr);
                return KEEL_STEP_PANICKED;
            }
            f->hdr.result = f->hdr.slots[2];
            return KEEL_STEP_DONE;
        }
        if (f->cont_state == 2) {
            if (f->cont_aux0 >= f->cont_aux1) {
                f->hdr.slots[4] = keel_val_unit();
                f->cont_state = 1;
                continue;
            }
            KeelObjValArray *batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
            KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[(size_t)f->cont_aux0]);
            if (keel_atomic_load_u32(&child->shared->done) == 0u) {
                os_lock_acquire(child->shared->os_lock);
                if (keel_atomic_load_u32(&child->shared->done) == 0u) {
                    task_park_task(rt, owner, child->shared);
                    os_lock_release(child->shared->os_lock);
                    if (owner->pending_cancel) {
                        KeelObjFailure *reason = owner->pending_cancel;
                        owner->pending_cancel = NULL;
                        task_interrupt(rt, owner, reason);
                    }
                    return KEEL_STEP_SUSPENDED;
                }
                os_lock_release(child->shared->os_lock);
            }
            if (child->has_failure && keel_atomic_load_u32(&child->shared->joined) == 0u && child->outcome_failure) {
                size_t mark = rt->temp_root_count;
                bool has_base = (keel_val_as_obj(f->hdr.slots[3]) != NULL);
                size_t r_base = keel_gc_root_push(rt, f->hdr.slots[3]);
                size_t r_cf = keel_gc_root_push(rt, keel_val_obj(&child->outcome_failure->hdr));
                KeelObjFailure *merged = keel_failure_from_messages(rt, r_base, has_base, r_cf);
                f->hdr.slots[3] = merged ? keel_val_obj(&merged->hdr) : keel_val_unit();
                keel_gc_root_pop(rt, mark);
            }
            f->cont_aux0++;
            continue;
        }
        break;
    }
    return KEEL_STEP_DONE;
}

int32_t keel_sched_cont_step(KeelRt *rt, KeelFrame *f) {
    switch (f->kind) {
    case KEEL_FRAME_CONT_HASH:       return keel_cont_step_hash(rt, f);
    case KEEL_FRAME_CONT_EQUAL:      return keel_cont_step_equal(rt, f);
    case KEEL_FRAME_CONT_TABLE_OP:   return keel_cont_step_table_op(rt, f);
    case KEEL_FRAME_CONT_LIST_ITER:  return keel_cont_step_list_iter(rt, f);
    case KEEL_FRAME_CONT_PAR_REDUCE: return keel_cont_step_par_reduce(rt, f);
    case KEEL_FRAME_CONT_MUTEX_LOCK: return step_cont_mutex_lock(rt, f);
    case KEEL_FRAME_CONT_CONST_INIT: return step_cont_const_init(rt, f);
    case KEEL_FRAME_CONT_ASYNC_SCOPE: return step_cont_async_scope(rt, f);
    case KEEL_FRAME_CONT_TASK_JOIN:  return step_cont_task_join(rt, f);
    case KEEL_FRAME_CONT_NET_IO:     return keel_reactor_step_cont(rt, f);
    case KEEL_FRAME_LLVM:
        return f->step_fn(rt, f);
    }
    return KEEL_STEP_DONE;
}

/* Returns true if panic was absorbed by the continuation (keep running f),
 * or false if f was popped and panic continues propagating in r_cur_fail. */
bool keel_sched_cont_on_panic(KeelRt *rt, KeelObjTask *task, KeelFrame *f, size_t r_cur_fail) {
    if (f->kind == KEEL_FRAME_CONT_MUTEX_LOCK) {
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(f->hdr.slots[0]);
        if (m) mutex_unlock_rt(rt, m, true);
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_CONST_INIT) {
        rt->const_states[f->cont_aux0] = KEEL_CONST_UNINIT;
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_ASYNC_SCOPE) {
        if (f->cont_state == 0) {
            f->hdr.slots[3] = rt->temp_roots[r_cur_fail];
            f->cont_state = 1;
            rt->temp_roots[r_cur_fail] = keel_val_unit();
            return true;
        }
        if (f->cont_state == 2) {
            /* Scope owner got cancelled while draining children: record failure,
             * re-cancel current child, and keep awaiting until child terminates! */
            size_t mark = rt->temp_root_count;
            bool has_base = (keel_val_as_obj(f->hdr.slots[3]) != NULL);
            size_t r_base = keel_gc_root_push(rt, f->hdr.slots[3]);
            KeelObjFailure *merged = keel_failure_from_messages(rt, r_base, has_base, r_cur_fail);
            f->hdr.slots[3] = merged ? keel_val_obj(&merged->hdr) : keel_val_unit();
            keel_gc_root_pop(rt, mark);

            KeelObjValArray *batch = (KeelObjValArray *)keel_val_as_obj(f->hdr.slots[4]);
            if (batch && f->cont_aux0 < f->cont_aux1) {
                KeelObjTask *child = (KeelObjTask *)keel_val_as_obj(batch->items[(size_t)f->cont_aux0]);
                task_cancel(rt, child, f->last_span);
            }
            rt->temp_roots[r_cur_fail] = keel_val_unit();
            return true;
        }
        KeelObjScope *prev = (KeelObjScope *)keel_val_as_obj(f->hdr.slots[0]);
        task->scope = prev;
        if (prev) keel_gc_write_barrier_obj(rt, &task->hdr, &prev->hdr);
        task->top_frame = f->parent;
        keel_prof_detach_frame(rt, f);
        keel_frame_free_rt(rt, f);
        return false;
    }
    if (f->kind == KEEL_FRAME_CONT_NET_IO) {
        keel_reactor_cont_on_panic(rt, f);
    }
    task->top_frame = f->parent;
    keel_prof_detach_frame(rt, f);
    keel_frame_free_rt(rt, f);
    return false;
}

/* ============================================================================
 * Task Driver & Cooperative Scheduler Loop
 * ============================================================================ */

void keel_sched_drive_task(KeelRt *rt, KeelObjTask *task, bool has_resume,
                           KeelVal resume_val, KeelObjFailure *interrupt_err) {
    volatile uint8_t stack_anchor = 0;
    uintptr_t prev_stack_base = rt->sync_stack_base;
    rt->sync_stack_base = (uintptr_t)&stack_anchor;
    /* INV-062: by scoped Law 3 no handle survives this task's next suspension,
     * so every exit below releases what this run allocated. A fresh epoch keeps
     * marks taken by other runs (or this task before it parked) inert. */
    size_t arena_entry = rt->stack_arena_used;
    rt->stack_arena_epoch++;
    if (task->top_frame != NULL) {
        keel_stack_arena_mark_frame(rt, task->top_frame, arena_entry);
    }
    size_t mark = rt->temp_root_count;
    size_t r_cur_fail = keel_gc_root_push(
        rt, interrupt_err ? keel_val_obj(&interrupt_err->hdr) : keel_val_unit());
    rt->current_task = task;
    /* Deliver directly into the traced frame before any safepoint. A parked
     * continuation owns its result and ignores the resume payload. */
    if (has_resume && task->top_frame != NULL) {
        KeelFrame *tf = task->top_frame;
        if (tf->kind == KEEL_FRAME_LLVM && tf->resume_dst >= 0) {
            tf->hdr.slots[tf->resume_dst] = resume_val;
            tf->resume_dst = -1;
        }
    }
    if (rt->prof) keel_prof_task_resume(rt, task);

    while (task->top_frame != NULL && !rt->has_fatal) {
        KeelFrame *f = task->top_frame;
        KeelObjFailure *cur_fail = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cur_fail]);

        /* 1. Active panic delivery */
        if (cur_fail != NULL) {
            if (f->kind == KEEL_FRAME_LLVM) {
                if (f->unwinding_failure != NULL) {
                    size_t umark = rt->temp_root_count;
                    size_t r_base = keel_gc_root_push(rt, keel_val_obj(&f->unwinding_failure->hdr));
                    KeelObjFailure *merged = keel_failure_append(rt, r_base, r_cur_fail);
                    f->unwinding_failure = merged;
                    keel_gc_root_pop(rt, umark);
                } else {
                    f->unwinding_failure = cur_fail;
                }
                rt->temp_roots[r_cur_fail] = keel_val_unit();
            } else {
                keel_sched_cont_on_panic(rt, task, f, r_cur_fail);
                continue;
            }
        }

        /* 2. Lexical guard unwinding on LLVM frames */
        if (f->kind == KEEL_FRAME_LLVM && f->unwinding_failure != NULL) {
            if (f->guard_count == 0) {
                rt->temp_roots[r_cur_fail] = keel_val_obj(&f->unwinding_failure->hdr);
                if (rt->prof) {
                    keel_prof_frame_exit(rt, task, f);
                }
                keel_prof_detach_frame(rt, f);
                task->top_frame = f->parent;
                keel_frame_free_rt(rt, f);
                continue;
            }
            KeelGuard g = f->guards[--f->guard_count];
            if (g.kind == KEEL_GUARD_HANDLER) {
                /* Scoped objects created inside the recover body are dead here;
                 * handles created before `recover` sit below the mark. */
                keel_stack_arena_rewind(rt, g.arena_mark, g.arena_epoch);
                f->hdr.pc = g.handler_pc;
                f->hdr.slots[g.handler_slot] = keel_val_obj(&f->unwinding_failure->hdr);
                f->unwinding_failure = NULL;
                continue;
            }
            /* KEEL_GUARD_CLEANUP: run at SAME depth */
            int32_t st = keel_run_cleanup_guard(rt, f, g, f->last_span, -1);
            if (st == KEEL_STEP_PANICKED) {
                if (rt->has_fatal) break;
                rt->temp_roots[r_cur_fail] = task->pending_panic
                    ? keel_val_obj(&task->pending_panic->hdr) : keel_val_unit();
                task->pending_panic = NULL;
            }
            continue;
        }

        /* 3. Step top frame */
        rt->step_yielded = false;
        int32_t st = (f->kind == KEEL_FRAME_LLVM) ? f->step_fn(rt, f) : keel_sched_cont_step(rt, f);
        if (rt->has_fatal) break;

        if (st == KEEL_STEP_DONE) {
            KeelVal res = f->hdr.result;
            if (rt->prof && f->kind == KEEL_FRAME_LLVM) {
                keel_prof_frame_exit(rt, task, f);
            }
            keel_prof_detach_frame(rt, f);
            task->top_frame = f->parent;
            keel_frame_free_rt(rt, f);
            if (task->top_frame != NULL) {
                if (task->top_frame->unwinding_failure == NULL && task->top_frame->resume_dst >= 0) {
                    task->top_frame->hdr.slots[task->top_frame->resume_dst] = res;
                    task->top_frame->resume_dst = -1;
                }
            } else {
                if (rt->prof) keel_prof_task_pause(rt);
                task_finish(rt, task, false, res, NULL);
                rt->current_task = NULL;
                rt->sync_stack_base = prev_stack_base;
                keel_gc_root_pop(rt, mark);
                keel_stack_arena_release(rt, arena_entry);
                rt->stack_arena_epoch++;
                return;
            }
        } else if (st == KEEL_STEP_SUSPENDED) {
            if (task->pending_panic != NULL) {
                /* Synchronous callee raised a recoverable panic and returned
                 * KEEL_STEP_SUSPENDED so unboxed callers spill before unwinding. */
                KeelObjFailure *pf = task->pending_panic;
                task->pending_panic = NULL;
                rt->temp_roots[r_cur_fail] = keel_val_obj(&pf->hdr);
                continue;
            }
            if (task->top_frame == f || task->active_wait != NULL || rt->step_yielded) {
                /* Task parked, self-cancelled, or yielded; return to scheduler loop */
                if (rt->prof) keel_prof_task_pause(rt);
                rt->current_task = NULL;
                rt->sync_stack_base = prev_stack_base;
                keel_gc_root_pop(rt, mark);
                keel_stack_arena_release(rt, arena_entry);
                rt->stack_arena_epoch++;
                return;
            }
            /* Child frame pushed; continue loop immediately */
        } else {
            /* KEEL_STEP_PANICKED */
            KeelObjFailure *pf = task->pending_panic;
            task->pending_panic = NULL;
            if (!pf) pf = keel_alloc_failure(rt, "panic", 5, keel_no_span());
            rt->temp_roots[r_cur_fail] = keel_val_obj(&pf->hdr);
        }
    }

    if (rt->prof) keel_prof_task_pause(rt);

    if (!rt->has_fatal) {
        KeelObjFailure *esc = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_cur_fail]);
        if (esc) {
            task_finish(rt, task, true, keel_val_unit(), esc);
        }
    }

    rt->current_task = NULL;
    rt->sync_stack_base = prev_stack_base;
    keel_gc_root_pop(rt, mark);
    keel_stack_arena_release(rt, arena_entry);
    rt->stack_arena_epoch++;
}

void keel_sched_run_until_done(KeelRt *rt) {
    uint32_t sched_ticks = 0;
    while (rt->root_task && !rt->root_task->done && !rt->has_fatal) {
        if (rt->inbox && keel_atomic_load_u32(&rt->inbox->approx_len) != 0u) {
            (void)keel_sched_drain_inbox(rt);
        }
        if (rt->ready_len == 0) {
            if (keel_reactor_has_waiters(rt)) {
                keel_reactor_poll(rt, -1);
                continue;
            }
            if (rt->inbox && keel_sched_drain_inbox(rt) > 0u) {
                continue;
            }
            size_t dmark = rt->temp_root_count;
            KeelObjFailure *reason = keel_alloc_failure(
                rt, "async deadlock: no runnable tasks", 33, keel_no_span());
            size_t r_reason = keel_gc_root_push(rt, keel_val_obj(&reason->hdr));
            keel_capture_backtrace_from(rt, r_reason, rt->root_task->top_frame, keel_no_span());
            reason = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_reason]);
            keel_gc_root_pop(rt, dmark);
            if (rt->root_task->active_wait != NULL) {
                task_interrupt(rt, rt->root_task, reason);
                if (rt->ready_len == 0u) continue;
            } else {
                task_finish(rt, rt->root_task, true, keel_val_unit(), reason);
                break;
            }
        } else if ((++sched_ticks & 63u) == 0u && keel_reactor_has_waiters(rt)) {
            keel_reactor_poll(rt, 0);
        }
        KeelReadyAction act = ready_pop(rt);
        if (act.kind == KEEL_ACT_LAUNCH || act.kind == KEEL_ACT_RESUME) {
            bool run = act.token && keel_atomic_load_u32(&act.token->runnable) != 0u && !act.task->done;
            if (run) {
                keel_atomic_store_u32(&act.token->runnable, 0u);
                if (act.task->active_wait == act.token) {
                    act.task->active_wait = NULL;
                    keel_token_release_on(rt, act.token);
                }
            }
            if (act.token) keel_token_release_on(rt, act.token);
            if (run) {
                bool resume = act.kind == KEEL_ACT_RESUME;
                keel_sched_drive_task(rt, act.task, resume, act.resume_val, NULL);
            }
        } else if (act.kind == KEEL_ACT_INTERRUPT) {
            if (!act.task->done) {
                keel_sched_drive_task(rt, act.task, false, keel_val_unit(), act.cancel_err);
            }
        }
    }
}

/* ============================================================================
 * Runtime ABI Functions Owned by keel_sched.c
 * ============================================================================ */

int32_t keel_rt_tick(KeelRt *rt, KeelFrame *frame, int32_t span_id) {
    if (rt->gc_stress_enabled && keel_rt_nursery_used(rt) > 0) keel_gc_minor(rt);
    if (span_id >= 0) frame->last_span = span_id;
    if (rt->ctfe_budget != NULL) {
        if (*rt->ctfe_budget == 0) {
            return keel_raise_fatal_span_id(rt, "constant evaluation step budget exceeded", frame->last_span);
        }
        (*rt->ctfe_budget)--;
    }
    return KEEL_OK;
}

int32_t keel_rt_const_get(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t const_idx,
                          int32_t span_id, int32_t next_pc) {
    if (const_idx < 0 || const_idx >= rt->const_count) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Const_get", span_id);
    }
    if (rt->const_states[const_idx] == KEEL_CONST_DONE) {
        frame->hdr.slots[dst] = rt->consts[const_idx];
        return KEEL_OK;
    }
    const char *cname = rt->mod->consts[const_idx].name;
    if (!rt->ctfe_budget) {
        return keel_raise_fatal_fmt2(rt, "missing constant ", cname, keel_get_span(rt, span_id));
    }
    if (rt->const_states[const_idx] == KEEL_CONST_ACTIVE) {
        return keel_raise_fatal_fmt2(rt, "cyclic constant ", cname, keel_get_span(rt, span_id));
    }
    rt->const_states[const_idx] = KEEL_CONST_ACTIVE;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;

    KeelFrame *cf = keel_frame_alloc(KEEL_FRAME_CONT_CONST_INIT, 1, frame->depth, span_id);
    cf->cont_aux0 = const_idx;
    keel_task_push_frame(rt->current_task, cf);

    int32_t fn_id = rt->mod->consts[const_idx].fn_id;
    int32_t st = keel_push_llvm_call(rt, cf, fn_id, NULL, 0, frame->depth + 1, span_id, 0, -1);
    if (st == KEEL_STEP_PANICKED) {
        rt->const_states[const_idx] = KEEL_CONST_UNINIT;
        keel_prof_detach_frame(rt, cf);
        rt->current_task->top_frame = cf->parent;
        keel_frame_free_rt(rt, cf);
    }
    return st;
}

int32_t keel_rt_call_direct(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t fn_id,
                            const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    /* Zero-copy synchronous direct-call fast path when not profiling or in bounded CTFE. */
    if (!rt->prof && !rt->ctfe_budget && frame && frame->kind == KEEL_FRAME_LLVM &&
        next_pc >= 0 && rt->mod && fn_id >= 0 && fn_id < rt->mod->fn_count &&
        rt->sync_call_depth < 48u && !rt->has_fatal &&
        !rt->current_task->pending_panic && !rt->current_task->pending_cancel) {
        const KeelFnDesc *desc = &rt->mod->fns[fn_id];
        int32_t call_depth = frame->depth + 1;
        if (call_depth <= rt->max_call_depth && argc == desc->param_count) {
            volatile uint8_t stack_probe = 0;
            uintptr_t sp = (uintptr_t)&stack_probe;
            uintptr_t stack_used = (rt->sync_stack_base != 0)
                ? ((sp > rt->sync_stack_base) ? (sp - rt->sync_stack_base) : (rt->sync_stack_base - sp))
                : (192u * 1024u);
            if (stack_used < (192u * 1024u)) {
                KeelFrame *callee = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, call_depth, span_id);
                callee->fn_id = fn_id;
                callee->step_fn = desc->step;
                callee->hdr.pc = desc->entry_pc;
                const KeelVal *src_slots = frame->hdr.slots;
                KeelVal *dst_slots = callee->hdr.slots;
                const int32_t *pslots = desc->param_slots;
                for (int32_t i = 0; i < argc; i++) {
                    dst_slots[pslots[i]] = src_slots[args[i]];
                }
                if (span_id >= 0) frame->last_span = span_id;
                frame->hdr.pc = next_pc;
                frame->resume_dst = dst;
                KeelObjTask *task = rt->current_task;
                keel_task_push_frame(task, callee);
                rt->sync_call_depth++;
                int32_t st = callee->step_fn(rt, callee);
                rt->sync_call_depth--;
                if (rt->has_fatal) return KEEL_STEP_PANICKED; /* fatal aborts scheduler; callee stays linked for backtrace & rt destroy */
                task = rt->current_task;
                if (st == KEEL_STEP_DONE && task && task->top_frame == callee && !task->pending_panic && !task->pending_cancel) {
                    KeelVal res = callee->hdr.result;
                    task->top_frame = callee->parent;
                    keel_frame_free_rt(rt, callee);
                    if (dst >= 0) {
                        frame->hdr.slots[dst] = res;
                        frame->resume_dst = -1;
                    }
                    return KEEL_OK;
                }
                if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
                    return KEEL_STEP_SUSPENDED;
                }
                return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
            }
        }
    }
    KeelVal stack_vals[32];
    KeelVal *vals = (argc <= 32) ? stack_vals : (KeelVal *)malloc((size_t)argc * sizeof(KeelVal));
    if (!vals) abort();
    for (int32_t i = 0; i < argc; i++) vals[i] = frame->hdr.slots[args[i]];
    int32_t st = keel_push_llvm_call(rt, frame, fn_id, vals, argc, frame->depth + 1, span_id, dst, next_pc);
    if (vals != stack_vals) free(vals);
    return st;
}

int32_t keel_rt_call_indirect(KeelRt *rt, KeelFrame *frame, int32_t dst,
                              const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_indirect", span_id);
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: expected closure", span_id);
    }
    int32_t extra_n = argc - 1;
    KeelVal stack_vals[32];
    KeelVal *extra = (extra_n <= 32) ? stack_vals : (KeelVal *)malloc((size_t)extra_n * sizeof(KeelVal));
    if (!extra) abort();
    for (int32_t i = 0; i < extra_n; i++) extra[i] = frame->hdr.slots[args[i + 1]];
    int32_t st = keel_push_closure_call(rt, frame, cl, extra, extra_n, frame->depth + 1, span_id, dst, next_pc);
    if (extra != stack_vals) free(extra);
    return st;
}

int32_t keel_rt_call_witness(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *method_name,
                             const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
    KeelObjEvidence *ev = (KeelObjEvidence *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ev || ev->hdr.kind != KEEL_OBJ_EVIDENCE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
    }

    char target_stack[256];
    char *target = keel_format_owner_method(ev->owner, method_name, target_stack, sizeof(target_stack));
    int32_t fn_id = keel_find_fn_by_name(rt, target);
    if (target != target_stack) free(target);

    if (fn_id >= 0) {
        int32_t dep_n = (int32_t)ev->len;
        int32_t rest_n = argc - 1;
        int32_t total = dep_n + rest_n;
        KeelVal stack_vals[32];
        KeelVal *vals = (total <= 32) ? stack_vals : (KeelVal *)malloc((size_t)total * sizeof(KeelVal));
        if (!vals) abort();
        for (int32_t i = 0; i < dep_n; i++) vals[i] = ev->deps[i];
        for (int32_t i = 0; i < rest_n; i++) vals[dep_n + i] = frame->hdr.slots[args[i + 1]];
        int32_t st = keel_push_llvm_call(rt, frame, fn_id, vals, total, frame->depth + 1, span_id, dst, next_pc);
        if (vals != stack_vals) free(vals);
        return st;
    }

    if (strcmp(method_name, "show") == 0 && argc == 2) {
        bool ok = false;
        KeelVal s = keel_scalar_string_val(rt, frame->hdr.slots[args[1]], &ok);
        if (!ok) return keel_raise_fatal_span_id(rt, "invalid verified IR: witness show", span_id);
        frame->hdr.slots[dst] = s;
        return KEEL_OK;
    }
    if (strcmp(method_name, "eq") == 0 && argc == 3) {
        KeelVal a = frame->hdr.slots[args[1]];
        KeelVal b = frame->hdr.slots[args[2]];
        int eq = keel_try_equal_sync(rt, true, a, b, 0);
        if (eq >= 0) {
            frame->hdr.slots[dst] = keel_val_bool(eq != 0);
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        size_t ra = keel_gc_root_push(rt, a);
        size_t rb = keel_gc_root_push(rt, b);
        int32_t st = keel_start_cont_equal(rt, frame, dst, next_pc, span_id, true, false, ra, rb);
        keel_gc_root_pop(rt, mark);
        return st;
    }
    if (strcmp(method_name, "hash") == 0 && argc == 3) {
        KeelVal key = frame->hdr.slots[args[1]];
        KeelObjHashState *hs = (KeelObjHashState *)keel_val_as_obj(frame->hdr.slots[args[2]]);
        if (!hs || hs->hdr.kind != KEEL_OBJ_HASH_STATE) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: witness hash", span_id);
        }
        int64_t new_h = 0;
        if (keel_try_hash_sync(hs->state, key, &new_h, 0)) {
            hs->state = new_h;
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        size_t rk = keel_gc_root_push(rt, key);
        size_t rhs = keel_gc_root_push(rt, frame->hdr.slots[args[2]]);
        int32_t st = keel_start_cont_hash(rt, frame, dst, next_pc, span_id, rk, hs->state, rhs, true);
        keel_gc_root_pop(rt, mark);
        return st;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Call_witness", span_id);
}

static void frame_push_guard(KeelFrame *frame, KeelGuard g) {
    if (frame->guard_count == frame->guard_cap) {
        if (frame->guards == NULL) {
            frame->guards = frame->inline_guards;
            frame->guard_cap = KEEL_FRAME_INLINE_GUARDS;
        } else {
            int32_t new_cap = frame->guard_cap * 2;
            KeelGuard *ng;
            if (frame->guards == frame->inline_guards) {
                ng = (KeelGuard *)malloc((size_t)new_cap * sizeof(KeelGuard));
                if (!ng) abort();
                memcpy(ng, frame->inline_guards, (size_t)frame->guard_count * sizeof(KeelGuard));
            } else {
                ng = (KeelGuard *)realloc(frame->guards, (size_t)new_cap * sizeof(KeelGuard));
                if (!ng) abort();
            }
            frame->guards = ng;
            frame->guard_cap = new_cap;
        }
    }
    frame->guards[frame->guard_count++] = g;
}

int32_t keel_rt_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot) {
    (void)rt;
    KeelGuard g;
    g.kind = KEEL_GUARD_CLEANUP;
    g.handler_pc = 0;
    g.handler_slot = KEEL_CLEANUP_CLOSURE;
    g.cleanup = frame->hdr.slots[cb_slot];
    g.arena_mark = 0;
    g.arena_epoch = 0; /* cleanups never rewind the stack arena */
    g.fast_imm = 0;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_fast_defer_push(KeelRt *rt, KeelFrame *frame, int32_t dst,
                             int32_t fn_id, int32_t mode, int32_t cap_slot, int64_t imm) {
    (void)rt;
    KeelGuard g;
    g.kind = KEEL_GUARD_CLEANUP;
    g.handler_pc = fn_id;
    g.handler_slot = mode;
    g.cleanup = (cap_slot >= 0) ? frame->hdr.slots[cap_slot] : keel_val_unit();
    g.arena_mark = 0;
    g.arena_epoch = 0;
    g.fast_imm = imm;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_defer_run(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t span_id, int32_t next_pc) {
    if (frame->guard_count <= 0 || frame->guards[frame->guard_count - 1].kind != KEEL_GUARD_CLEANUP) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Defer_run", span_id);
    }
    KeelGuard g = frame->guards[--frame->guard_count];
    frame->hdr.slots[dst] = keel_val_unit();
    return keel_run_cleanup_guard(rt, frame, g, span_id, next_pc);
}

int32_t keel_rt_recover_enter(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t handler_pc, int32_t handler_slot) {
    KeelGuard g;
    g.kind = KEEL_GUARD_HANDLER;
    g.handler_pc = handler_pc;
    g.handler_slot = handler_slot;
    g.cleanup = keel_val_unit();
    g.arena_mark = rt->stack_arena_used;
    g.arena_epoch = rt->stack_arena_epoch;
    g.fast_imm = 0;
    frame_push_guard(frame, g);
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

int32_t keel_rt_recover_exit(KeelRt *rt, KeelFrame *frame, int32_t dst) {
    if (frame->guard_count <= 0 || frame->guards[frame->guard_count - 1].kind != KEEL_GUARD_HANDLER) {
        return keel_raise_fatal(rt, "invalid verified IR: Recover_exit", keel_no_span());
    }
    frame->guard_count--;
    frame->hdr.slots[dst] = keel_val_unit();
    return KEEL_OK;
}

static KeelObjFailure *alloc_failure_str_rooted(KeelRt *rt, size_t str_root, KeelSpan at) {
    KeelObjFailure *f = (KeelObjFailure *)keel_gc_alloc_young(rt, KEEL_OBJ_FAILURE, sizeof(KeelObjFailure));
    KeelObjString *ps = (KeelObjString *)keel_val_as_obj(rt->temp_roots[str_root]);
    f->primary = ps;
    f->at = at;
    f->sup_len = 0;
    f->sup_msgs = NULL;
    f->sup_spans = NULL;
    f->bt_frames = NULL;
    f->bt_len = 0;
    f->bt_omitted = 0;
    keel_gc_write_barrier_obj(rt, &f->hdr, &ps->hdr);
    return f;
}

int32_t keel_rt_panic(KeelRt *rt, KeelFrame *frame, int32_t msg_slot, int32_t span_id) {
    KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[msg_slot]);
    if (!o || o->kind != KEEL_OBJ_STRING) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Panic", span_id);
    }
    size_t mark = rt->temp_root_count;
    size_t r_s = keel_gc_root_push(rt, frame->hdr.slots[msg_slot]);
    KeelSpan at = keel_get_span(rt, span_id >= 0 ? span_id : frame->last_span);
    KeelObjFailure *f = alloc_failure_str_rooted(rt, r_s, at);
    size_t r_f = keel_gc_root_push(rt, keel_val_obj(&f->hdr));
    const KeelFrame *bt_top = (rt->current_task && rt->current_task->top_frame)
                                  ? rt->current_task->top_frame
                                  : rt->bt_parent_frame;
    if (bt_top) {
        keel_capture_backtrace_from(rt, r_f, bt_top, at);
    }
    f = (KeelObjFailure *)keel_val_as_obj(rt->temp_roots[r_f]);
    if (rt->current_task) {
        rt->current_task->pending_panic = f;
        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &f->hdr);
    } else {
        rt->has_fatal = true;
        rt->fatal_failure = f;
    }
    keel_gc_root_pop(rt, mark);
    return KEEL_STEP_PANICKED;
}

/* Per-shard KeelObjGuard allocation (NO shared m->has_cached_guard!).
 * Prefers the scoped stack arena; falls back to the caller shard's nursery. */
static KeelObjGuard *mutex_guard(KeelRt *rt, KeelObjMutex *m) {
    KeelObjGuard *g = (KeelObjGuard *)keel_gc_alloc_scoped(rt, KEEL_OBJ_GUARD, sizeof(*g));
    g->mutex = m;
    keel_gc_write_barrier_obj(rt, &g->hdr, &m->hdr);
    return g;
}

int32_t keel_rt_mutex_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                         const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 1) {
        KeelVal v = frame->hdr.slots[args[0]];
        KeelSendBlob *init_blob = NULL;
        if (v.tag == KEEL_VAL_OBJ && v.payload != 0) {
            char ebuf[128];
            init_blob = keel_send_encode_val(rt, v, true, ebuf, sizeof(ebuf));
            if (!init_blob) {
                return keel_raise_fatal_span_id(rt, ebuf[0] ? ebuf : "non-Sendable Mutex value", span_id);
            }
        }
        KeelSharedMutex *sm = keel_shared_mutex_new(rt->exec);
        if (init_blob) {
            sm->mode = (uint8_t)KEEL_MTX_VAL_BLOB;
            sm->blob = init_blob;
        } else {
            sm->mode = (uint8_t)KEEL_MTX_VAL_SCALAR;
            sm->scalar_val = v;
        }
        KeelObjMutex *m = keel_wrap_shared_mutex(rt, sm);
        keel_shared_release(&sm->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&m->hdr);
        return KEEL_OK;
    }
    if (strcmp(op, "get") == 0 && argc == 1) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD || !g->mutex) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.get", span_id);
        }
        frame->hdr.slots[dst] = g->mutex->val;
        return KEEL_OK;
    }
    if (strcmp(op, "set") == 0 && argc == 2) {
        KeelObjGuard *g = (KeelObjGuard *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!g || g->hdr.kind != KEEL_OBJ_GUARD || !g->mutex) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.set", span_id);
        }
        KeelVal v = frame->hdr.slots[args[1]];
        g->mutex->val = v;
        g->mutex->local_dirty = 1u;
        keel_gc_write_barrier(rt, &g->mutex->hdr, v);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "with_lock") == 0 && argc == 2) {
        KeelObjMutex *m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
        KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (!m || m->hdr.kind != KEEL_OBJ_MUTEX || !m->shared ||
            !cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex.with_lock", span_id);
        }
        KeelSharedMutex *sm = m->shared;
        uintptr_t self_rt = (uintptr_t)rt;
        if (keel_atomic_load_ptr(&sm->owner_rt) == self_rt) {
            return keel_raise_panic(rt, frame, "mutex already locked", span_id);
        }
        os_lock_acquire(sm->os_lock);
        if (sm->poisoned) {
            os_lock_release(sm->os_lock);
            return keel_raise_panic(rt, frame, "mutex poisoned", span_id);
        }
        sm->locked = 1u;
        keel_atomic_store_ptr(&sm->owner_rt, self_rt);
        rt->held_mutex_count++;

        /* Load authoritative value into shard-local wrapper m->val. */
        if (sm->mode == (uint8_t)KEEL_MTX_VAL_BLOB && sm->blob) {
            KeelVal dec = keel_send_decode_val(rt, sm->blob);
            m = (KeelObjMutex *)keel_val_as_obj(frame->hdr.slots[args[0]]);
            m->val = dec;
            keel_gc_write_barrier(rt, &m->hdr, dec);
        } else {
            m->val = sm->scalar_val;
        }
        m->local_dirty = 0u;

        size_t guard_mark = rt->stack_arena_used;
        uint64_t guard_epoch = rt->stack_arena_epoch;
        KeelObjGuard *guard = mutex_guard(rt, m);
        cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);

        /* Fast path: run synchronous closure without allocating KEEL_FRAME_CONT_MUTEX_LOCK
         * or returning through the scheduler trampoline. Falls back by splicing cf on suspend/panic. */
        if (rt->mod && cl->fn_id >= 0 && cl->fn_id < rt->mod->fn_count) {
            const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
            if (desc->param_count > 0 && cl->len == (size_t)(desc->param_count - 1) &&
                !rt->prof && !rt->ctfe_budget && !rt->has_fatal &&
                rt->current_task && rt->current_task->top_frame == frame && frame->kind == KEEL_FRAME_LLVM &&
                !rt->current_task->pending_panic && !rt->current_task->pending_cancel) {
                int32_t cap_n = desc->param_count - 1;
                size_t root_mark = rt->temp_root_count;
                size_t rg = keel_gc_root_push(rt, keel_val_obj(&guard->hdr));
                KeelFrame *callee = keel_fast_enter_sync(rt, frame, cl->fn_id, desc->slot_count,
                                                         desc->entry_pc, desc->step, span_id, 0);
                KeelObjGuard *g_cur = (KeelObjGuard *)keel_val_as_obj(rt->temp_roots[rg]);
                keel_gc_root_pop(rt, root_mark);
                if (callee) {
                    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
                    for (int32_t i = 0; i < cap_n; i++) {
                        callee->hdr.slots[desc->param_slots[i]] = cl->captures[i];
                    }
                    callee->hdr.slots[desc->param_slots[cap_n]] = keel_val_obj(&g_cur->hdr);
                    int32_t st = callee->step_fn(rt, callee);
                    rt->sync_call_depth--;
                    KeelObjTask *task = rt->current_task;
                    if (!rt->has_fatal && st == KEEL_STEP_DONE && task && task->top_frame == callee &&
                        !task->pending_panic && !task->pending_cancel) {
                        mutex_unlock_rt(rt, m, false);
                        KeelVal res = callee->hdr.result;
                        task->top_frame = callee->parent;
                        if (guard_mark < rt->stack_arena_used) {
                            keel_stack_arena_rewind(rt, guard_mark, guard_epoch);
                        }
                        keel_frame_free_guards(callee);
                        int32_t b = callee->pool_bucket;
                        if (b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
                            callee->parent = rt->frame_pool[b];
                            rt->frame_pool[b] = callee;
                            rt->frame_pool_count[b]++;
                        } else {
                            free(callee);
                        }
                        if (dst >= 0) frame->hdr.slots[dst] = res;
                        frame->resume_dst = -1;
                        return KEEL_OK;
                    }
                    if (rt->has_fatal) {
                        mutex_unlock_rt(rt, m, false);
                        return KEEL_STEP_PANICKED;
                    }
                    /* Slow path (suspend, panic, cancel, or deferred unwind):
                     * splice KEEL_FRAME_CONT_MUTEX_LOCK right above `frame` so
                     * normal completion/unwinding owns unlock & poisoning. */
                    frame->hdr.pc = next_pc;
                    frame->resume_dst = dst;
                    KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 2, frame->depth, span_id);
                    cf->arena_mark = guard_mark;
                    cf->arena_epoch = guard_epoch;
                    cf->resume_dst = 1;
                    cf->hdr.slots[0] = keel_val_obj(&m->hdr);
                    if (st == KEEL_STEP_DONE && task && task->top_frame == callee) {
                        cf->hdr.slots[1] = callee->hdr.result;
                        cf->parent = frame;
                        task->top_frame = cf;
                        keel_frame_free_guards(callee);
                        int32_t b = callee->pool_bucket;
                        if (b >= 0 && b < 6 && rt->frame_pool_count[b] < 64u) {
                            callee->parent = rt->frame_pool[b];
                            rt->frame_pool[b] = callee;
                            rt->frame_pool_count[b]++;
                        } else {
                            free(callee);
                        }
                        return KEEL_STEP_SUSPENDED;
                    }
                    KeelFrame *child = task ? task->top_frame : NULL;
                    while (child && child->parent != frame) child = child->parent;
                    if (child) {
                        cf->parent = frame;
                        child->parent = cf;
                    } else if (task) {
                        cf->parent = task->top_frame;
                        task->top_frame = cf;
                    } else {
                        mutex_unlock_rt(rt, m, st == KEEL_STEP_PANICKED);
                        keel_frame_free_rt(rt, cf);
                        return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                    }
                    if (st == KEEL_STEP_PANICKED && task && task->pending_panic != NULL) {
                        return KEEL_STEP_SUSPENDED;
                    }
                    return (st == KEEL_STEP_DONE) ? KEEL_STEP_SUSPENDED : st;
                }
                guard = g_cur;
                cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            }
        }

        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;

        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_MUTEX_LOCK, 2, frame->depth, span_id);
        keel_stack_arena_mark_frame(rt, cf, guard_mark);
        cf->hdr.slots[0] = keel_val_obj(&m->hdr);
        keel_task_push_frame(rt->current_task, cf);

        KeelVal gv = keel_val_obj(&guard->hdr);
        int32_t st = cl->len == 0
            ? keel_push_llvm_call(rt, cf, cl->fn_id, &gv, 1, frame->depth + 1, span_id, 1, -1)
            : keel_push_closure_call(rt, cf, cl, &gv, 1, frame->depth + 1, span_id, 1, -1);
        if (st == KEEL_STEP_PANICKED) {
            m = (KeelObjMutex *)keel_val_as_obj(cf->hdr.slots[0]);
            mutex_unlock_rt(rt, m, !rt->has_fatal);
            keel_prof_detach_frame(rt, cf);
            rt->current_task->top_frame = cf->parent;
            keel_frame_free_rt(rt, cf);
        }
        return st;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Mutex_op", span_id);
}

static void channel_push_msg_locked(KeelSharedChannel *sc, KeelChanMsg cm) {
    size_t cap = sc->msg_cap;
    if (sc->msg_len == cap) {
        size_t new_cap = cap ? cap * 2u : 8u;
        KeelChanMsg *nb = (KeelChanMsg *)calloc(new_cap, sizeof(KeelChanMsg));
        if (!nb) abort();
        for (size_t i = 0; i < sc->msg_len; i++) {
            nb[i] = sc->msgs[(sc->msg_head + i) % cap];
        }
        free(sc->msgs);
        sc->msgs = nb;
        sc->msg_head = 0u;
        sc->msg_cap = new_cap;
        cap = new_cap;
    }
    size_t tail = (sc->msg_head + sc->msg_len) % cap;
    sc->msgs[tail] = cm;
    sc->msg_len++;
}

int32_t keel_rt_channel_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                           const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (strcmp(op, "new") == 0 && argc == 0) {
        KeelSharedChannel *sc = keel_shared_channel_new(rt->exec);
        KeelObjChannel *ch = keel_wrap_shared_channel(rt, sc);
        keel_shared_release(&sc->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&ch->hdr);
        return KEEL_OK;
    }
    if (argc < 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    KeelObjChannel *ch = (KeelObjChannel *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ch || ch->hdr.kind != KEEL_OBJ_CHANNEL || !ch->shared) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
    }
    KeelSharedChannel *sc = ch->shared;

    if (strcmp(op, "send") == 0 && argc == 2) {
        KeelVal msg = frame->hdr.slots[args[1]];
        KeelSendBlob *blob = NULL;
        bool is_obj = (msg.tag == KEEL_VAL_OBJ && msg.payload != 0);
        /* Encode before acquiring sc->os_lock so lock nesting depth stays strictly 1. */
        if (is_obj) {
            char ebuf[128];
            blob = keel_send_encode_val(rt, msg, true, ebuf, sizeof(ebuf));
            if (!blob) {
                return keel_raise_fatal_span_id(rt, ebuf[0] ? ebuf : "non-Sendable Channel message", span_id);
            }
        }
        KeelWaitToken *woken_tok = NULL;
        os_lock_acquire(sc->os_lock);
        if (sc->closed) {
            os_lock_release(sc->os_lock);
            if (blob) keel_send_blob_free(blob);
            return keel_raise_panic(rt, frame, "send on closed channel", span_id);
        }
        while (sc->readers_head) {
            KeelWaitNode *n = sc->readers_head;
            waiter_list_unlink(&sc->readers_head, &sc->readers_tail, n);
            KeelWaitToken *tok = n->token;
            if (tok) tok->node = NULL;
            keel_wait_node_free(n);
            if (!tok) continue;
            if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
                woken_tok = tok;
                break;
            }
            keel_token_release(tok);
        }
        if (!woken_tok) {
            KeelChanMsg cm;
            memset(&cm, 0, sizeof(cm));
            if (blob) {
                cm.is_blob = 1u;
                cm.u.blob = blob;
                blob = NULL;
            } else {
                cm.is_blob = 0u;
                cm.u.scalar = msg;
            }
            channel_push_msg_locked(sc, cm);
            os_lock_release(sc->os_lock);
            frame->hdr.slots[dst] = keel_val_unit();
            return KEEL_OK;
        }
        os_lock_release(sc->os_lock);
        wake_channel_waiter_cross(rt, woken_tok, false, msg, blob);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }

    if (strcmp(op, "recv") == 0 && argc == 1) {
        KeelChanMsg cm;
        memset(&cm, 0, sizeof(cm));
        bool has_msg = false;
        bool is_closed = false;
        os_lock_acquire(sc->os_lock);
        if (sc->msg_len > 0u) {
            cm = sc->msgs[sc->msg_head];
            memset(&sc->msgs[sc->msg_head], 0, sizeof(KeelChanMsg));
            sc->msg_head = (sc->msg_head + 1u) % sc->msg_cap;
            sc->msg_len--;
            has_msg = true;
        } else if (sc->closed) {
            is_closed = true;
        } else {
            frame->hdr.pc = next_pc;
            frame->resume_dst = dst;
            task_park_channel(rt, rt->current_task, sc);
            os_lock_release(sc->os_lock);
            if (rt->current_task->pending_cancel) {
                KeelObjFailure *reason = rt->current_task->pending_cancel;
                rt->current_task->pending_cancel = NULL;
                task_interrupt(rt, rt->current_task, reason);
            }
            return KEEL_STEP_SUSPENDED;
        }
        os_lock_release(sc->os_lock);

        if (has_msg) {
            KeelVal payload = cm.u.scalar;
            if (cm.is_blob && cm.u.blob) {
                payload = keel_send_decode_val(rt, cm.u.blob);
                keel_send_blob_free(cm.u.blob);
            }
            size_t mark = rt->temp_root_count;
            size_t r_p = keel_gc_root_push(rt, payload);
            frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", r_p)->hdr);
            keel_gc_root_pop(rt, mark);
            return KEEL_OK;
        }
        (void)is_closed;
        frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
        return KEEL_OK;
    }

    if (strcmp(op, "close") == 0 && argc == 1) {
        KeelWaitNode *readers = NULL;
        os_lock_acquire(sc->os_lock);
        sc->closed = 1u;
        readers = waiter_list_detach_all_locked(&sc->readers_head, &sc->readers_tail);
        os_lock_release(sc->os_lock);

        while (readers) {
            KeelWaitNode *n = readers;
            readers = n->next;
            KeelWaitToken *tok = n->token;
            keel_wait_node_free(n);
            if (!tok) continue;
            if (keel_token_try_claim(tok, (uint32_t)KEEL_WAIT_STATE_WOKEN)) {
                wake_channel_waiter_cross(rt, tok, true, keel_val_unit(), NULL);
            } else {
                keel_token_release(tok);
            }
        }
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: Channel_op", span_id);
}

int32_t keel_rt_task_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                        const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (argc != 1) return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
    KeelObjTask *target = (KeelObjTask *)keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!target || target->hdr.kind != KEEL_OBJ_TASK || !target->shared) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
    }
    if (strcmp(op, "cancel") == 0) {
        task_cancel(rt, target, span_id);
        frame->hdr.slots[dst] = keel_val_unit();
        return KEEL_OK;
    }
    if (strcmp(op, "join") == 0) {
        if (keel_atomic_load_u32(&target->shared->done) != 0u) {
            frame->hdr.slots[dst] = materialize_task_join_result(rt, target);
            return KEEL_OK;
        }
        if (span_id >= 0) frame->last_span = span_id;
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_TASK_JOIN, 1, frame->depth, span_id);
        cf->hdr.slots[0] = keel_val_obj(&target->hdr);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Task_op", span_id);
}

int32_t keel_rt_async_spawn(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot, int32_t span_id) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_spawn", span_id);
    }
    size_t mark = rt->temp_root_count;
    KeelObjTask *owner = rt->current_task;
    size_t r_sc = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
    KeelObjTask *child = keel_sched_task_create_rooted(rt, r_sc);
    /* Reload closure after potential GC */
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    if ((int32_t)cl->len != desc->param_count) {
        keel_gc_root_pop(rt, mark);
        return keel_raise_fatal_fmt2(rt, "wrong number of arguments for ", desc->name, keel_get_span(rt, span_id));
    }
    KeelFrame *entry_f = keel_frame_alloc_rt(rt, KEEL_FRAME_LLVM, desc->slot_count, 1, span_id);
    entry_f->fn_id = cl->fn_id;
    entry_f->step_fn = desc->step;
    entry_f->hdr.pc = desc->entry_pc;
    entry_f->prof_stack_depth = 1;
    for (size_t i = 0; i < cl->len; i++) {
        entry_f->hdr.slots[desc->param_slots[i]] = cl->captures[i];
    }
    keel_task_push_frame(child, entry_f);
    if (keel_val_as_obj(rt->temp_roots[r_sc]) != NULL) {
        scope_add_task_rooted(rt, r_sc, child);
    }
    keel_sched_task_schedule_launch(rt, child);
    keel_gc_root_pop(rt, mark);

    frame->hdr.slots[dst] = keel_val_obj(&child->hdr);
    return KEEL_OK;
}

int32_t keel_rt_async_await(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t val_slot,
                            int32_t span_id, int32_t next_pc) {
    if (span_id >= 0) frame->last_span = span_id;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;
    task_park_yield(rt, rt->current_task, frame->hdr.slots[val_slot]);
    return KEEL_STEP_SUSPENDED;
}

int32_t keel_rt_async_scope(KeelRt *rt, KeelFrame *frame, int32_t dst, int32_t cb_slot,
                            int32_t span_id, int32_t next_pc) {
    KeelObjClosure *cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    if (!cl || cl->hdr.kind != KEEL_OBJ_CLOSURE) {
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_scope", span_id);
    }
    KeelObjTask *owner = rt->current_task;
    size_t mark = rt->temp_root_count;
    size_t r_prev = keel_gc_root_push(rt, owner->scope ? keel_val_obj(&owner->scope->hdr) : keel_val_unit());
    KeelObjScope *new_sc = keel_sched_alloc_scope(rt);
    size_t r_cur = keel_gc_root_push(rt, keel_val_obj(&new_sc->hdr));

    /* Reload after allocation */
    new_sc = (KeelObjScope *)keel_val_as_obj(rt->temp_roots[r_cur]);
    cl = (KeelObjClosure *)keel_val_as_obj(frame->hdr.slots[cb_slot]);
    owner->scope = new_sc;
    keel_gc_write_barrier_obj(rt, &owner->hdr, &new_sc->hdr);

    if (span_id >= 0) frame->last_span = span_id;
    frame->hdr.pc = next_pc;
    frame->resume_dst = dst;

    KeelFrame *sf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_ASYNC_SCOPE, 5, frame->depth, span_id);
    sf->hdr.slots[0] = rt->temp_roots[r_prev];
    sf->hdr.slots[1] = rt->temp_roots[r_cur];
    sf->cont_state = 0;
    keel_task_push_frame(owner, sf);

    const KeelFnDesc *desc = &rt->mod->fns[cl->fn_id];
    int32_t extra_n = ((int32_t)cl->len < desc->param_count) ? 1 : 0;
    KeelVal sc_arg = rt->temp_roots[r_cur];
    int32_t st = keel_push_closure_call(rt, sf, cl, extra_n ? &sc_arg : NULL, extra_n,
                                   frame->depth + 1, span_id, 2, -1);
    keel_gc_root_pop(rt, mark);
    if (st == KEEL_STEP_PANICKED) {
        /* If pushing the body call itself failed (e.g. stack overflow), let drive_task deliver panic to sf */
        return KEEL_STEP_PANICKED;
    }
    return st;
}
