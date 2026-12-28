#include "keel_reactor_internal.h"

#if defined(KEEL_REACTOR_IOCP)

/* ============================================================================
 * Windows IOCP Helpers (Overlapped Socket Ops & Deferred Reclamation)
 * All helpers in this section require r->lock held unless noted.
 * ============================================================================ */

keel_sock_t keel_rx_iocp_create_socket(int family) {
    keel_sock_t fd = KEEL_INVALID_SOCK;
#ifdef WSA_FLAG_NO_HANDLE_INHERIT
    fd = WSASocketW(family, SOCK_STREAM, IPPROTO_TCP, NULL, 0,
                    WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
#endif
    if (fd == KEEL_INVALID_SOCK) {
        fd = WSASocketW(family, SOCK_STREAM, IPPROTO_TCP, NULL, 0, WSA_FLAG_OVERLAPPED);
        if (fd != KEEL_INVALID_SOCK) {
            (void)SetHandleInformation((HANDLE)fd, HANDLE_FLAG_INHERIT, 0);
        }
    }
    return fd;
}

bool keel_rx_iocp_bind_slot_locked(KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = keel_rx_slot_ptr_locked(r, slot_idx);
    if (!s) return false;
    if (s->iocp_bound) return true;
    if (s->fd == KEEL_INVALID_SOCK || r->iocp == NULL) return false;
    if (CreateIoCompletionPort((HANDLE)s->fd, r->iocp, (ULONG_PTR)slot_idx, 0) == NULL) {
        return false;
    }
    s->iocp_bound = true;
    s->skip_iocp_on_success =
        SetFileCompletionNotificationModes(
            (HANDLE)s->fd,
            FILE_SKIP_COMPLETION_PORT_ON_SUCCESS | FILE_SKIP_SET_EVENT_ON_HANDLE) != 0;
    return true;
}

bool keel_rx_iocp_ensure_accept_fns_locked(KeelReactor *r, keel_sock_t fd, int family) {
    int fam_idx = (family == AF_INET6) ? 1 : 0;
    if (!r->fn_acceptex[fam_idx]) {
        GUID g = WSAID_ACCEPTEX;
        DWORD bytes = 0;
        LPFN_ACCEPTEX fn = NULL;
        if (WSAIoctl(fd, SIO_GET_EXTENSION_FUNCTION_POINTER,
                     &g, (DWORD)sizeof(g), &fn, (DWORD)sizeof(fn),
                     &bytes, NULL, NULL) != 0 || fn == NULL) {
            return false;
        }
        r->fn_acceptex[fam_idx] = fn;
    }
    if (!r->fn_getacceptaddrs[fam_idx]) {
        GUID g = WSAID_GETACCEPTEXSOCKADDRS;
        DWORD bytes = 0;
        LPFN_GETACCEPTEXSOCKADDRS fn = NULL;
        if (WSAIoctl(fd, SIO_GET_EXTENSION_FUNCTION_POINTER,
                     &g, (DWORD)sizeof(g), &fn, (DWORD)sizeof(fn),
                     &bytes, NULL, NULL) == 0 && fn != NULL) {
            r->fn_getacceptaddrs[fam_idx] = fn;
        }
    }
    return true;
}

bool keel_rx_iocp_ensure_connect_fn_locked(KeelReactor *r, keel_sock_t fd, int family) {
    int fam_idx = (family == AF_INET6) ? 1 : 0;
    if (!r->fn_connectex[fam_idx]) {
        GUID g = WSAID_CONNECTEX;
        DWORD bytes = 0;
        LPFN_CONNECTEX fn = NULL;
        if (WSAIoctl(fd, SIO_GET_EXTENSION_FUNCTION_POINTER,
                     &g, (DWORD)sizeof(g), &fn, (DWORD)sizeof(fn),
                     &bytes, NULL, NULL) != 0 || fn == NULL) {
            return false;
        }
        r->fn_connectex[fam_idx] = fn;
    }
    return true;
}

void keel_rx_iocp_all_append_locked(KeelReactor *r, KeelIocpOp *op) {
    op->all_prev = r->all_ops_tail;
    op->all_next = NULL;
    if (r->all_ops_tail) r->all_ops_tail->all_next = op;
    else r->all_ops_head = op;
    r->all_ops_tail = op;
}

void keel_rx_iocp_all_unlink_locked(KeelReactor *r, KeelIocpOp *op) {
    if (op->all_prev) op->all_prev->all_next = op->all_next;
    else if (r->all_ops_head == op) r->all_ops_head = op->all_next;
    if (op->all_next) op->all_next->all_prev = op->all_prev;
    else if (r->all_ops_tail == op) r->all_ops_tail = op->all_prev;
    op->all_prev = NULL;
    op->all_next = NULL;
}

void keel_rx_iocp_slot_append_locked(KeelNetSlot *s, KeelIocpOp *op) {
    op->slot_prev = s->ops_tail;
    op->slot_next = NULL;
    if (s->ops_tail) s->ops_tail->slot_next = op;
    else s->ops_head = op;
    s->ops_tail = op;
}

void keel_rx_iocp_slot_unlink_locked(KeelNetSlot *s, KeelIocpOp *op) {
    if (op->slot_prev) op->slot_prev->slot_next = op->slot_next;
    else if (s->ops_head == op) s->ops_head = op->slot_next;
    if (op->slot_next) op->slot_next->slot_prev = op->slot_prev;
    else if (s->ops_tail == op) s->ops_tail = op->slot_prev;
    op->slot_prev = NULL;
    op->slot_next = NULL;
}

KeelIocpOp *keel_rx_iocp_op_alloc_locked(KeelReactor *r, KeelRt *owner_rt, uint32_t slot_idx,
                                        uint32_t slot_gen, KeelNetOpKind kind) {
    if (!r || r->total_ops_count >= KEEL_REACTOR_MAX_IOCP_OPS) return NULL;
    KeelIocpOp *op = NULL;
    if (r->free_ops_head) {
        op = r->free_ops_head;
        r->free_ops_head = op->all_next;
        if (r->free_ops_count > 0) r->free_ops_count--;
        memset(op, 0, offsetof(KeelIocpOp, inline_buf));
    } else {
        op = (KeelIocpOp *)malloc(sizeof(KeelIocpOp));
        if (!op) return NULL;
        memset(op, 0, offsetof(KeelIocpOp, inline_buf));
    }
    op->reactor = r;
    op->owner_rt = owner_rt;
    op->owner_call_gen = owner_rt ? owner_rt->call_gen : 0u;
    op->slot_idx = slot_idx;
    op->slot_gen = slot_gen;
    op->op_kind = kind;
    op->accept_sock = KEEL_INVALID_SOCK;
    keel_rx_iocp_all_append_locked(r, op);
    r->total_ops_count++;
    return op;
}

bool keel_rx_iocp_op_alloc_buf_locked(KeelReactor *r, KeelIocpOp *op, size_t len, bool zero_fill) {
    if (!r || !op || len == 0) return false;
    if (len <= KEEL_IOCP_INLINE_BUF_BYTES) {
        if (zero_fill) memset(op->inline_buf, 0, len);
        op->buf = op->inline_buf;
        op->buf_cap = 0;
        op->buf_is_inline = true;
        return true;
    }
    if (len > KEEL_REACTOR_MAX_IOCP_BUF_BYTES ||
        r->inflight_buf_bytes > KEEL_REACTOR_MAX_IOCP_BUF_BYTES - len) {
        return false;
    }
    uint8_t *b = zero_fill ? (uint8_t *)calloc(1, len) : (uint8_t *)malloc(len);
    if (!b) return false;
    op->buf = b;
    op->buf_cap = len;
    op->buf_is_inline = false;
    r->inflight_buf_bytes += len;
    return true;
}

void keel_rx_iocp_op_free_locked(KeelReactor *r, KeelIocpOp *op) {
    if (!op) return;
    if (op->in_flight) {
        op->orphaned = true;
        op->token = NULL;
        return;
    }
    if (r) {
        keel_rx_iocp_all_unlink_locked(r, op);
        if (r->total_ops_count > 0) r->total_ops_count--;
        if (!op->buf_is_inline && op->buf_cap > 0) {
            if (r->inflight_buf_bytes >= op->buf_cap) r->inflight_buf_bytes -= op->buf_cap;
            else r->inflight_buf_bytes = 0;
        }
    }
    if (op->accept_sock != KEEL_INVALID_SOCK) {
        keel_sock_close(op->accept_sock);
        op->accept_sock = KEEL_INVALID_SOCK;
    }
    if (!op->buf_is_inline) {
        free(op->buf);
    }
    op->buf = NULL;
    op->buf_cap = 0;
    op->buf_is_inline = false;
    if (r && r->free_ops_count < KEEL_IOCP_FREELIST_MAX) {
        op->all_next = r->free_ops_head;
        r->free_ops_head = op;
        r->free_ops_count++;
        return;
    }
    free(op);
}

void keel_rx_iocp_cancel_op_locked(KeelReactor *r, KeelIocpOp *op) {
    if (!r || !op || !op->in_flight) return;
    KeelNetSlot *s = keel_rx_slot_ptr_locked(r, op->slot_idx);
    if (s && s->kind != KEEL_NET_FREE && s->kind != KEEL_NET_RETIRED &&
        s->gen == op->slot_gen && s->fd != KEEL_INVALID_SOCK) {
        (void)CancelIoEx((HANDLE)s->fd, &op->ov);
    }
}

/* ============================================================================
 * Windows IOCP Overlapped Submissions (Locked, Zero GC Under r->lock)
 * ============================================================================ */

KeelVal keel_rx_iocp_finish_accepted_sock(KeelRt *rt, KeelReactor *r, keel_sock_t cfd,
                                         bool has_peer, const struct sockaddr_storage *peer) {
    ReactorWakeBatch wakes;
    keel_rx_wake_batch_init(&wakes);
    int64_t cid = 0;

    keel_os_lock_acquire(r->lock);
    uint32_t csidx = 0u;
    cid = keel_rx_alloc_slot_locked(r, rt, KEEL_NET_STREAM, cfd, &csidx);
    if (cid == 0) {
        keel_os_lock_release(r->lock);
        keel_rx_wake_batch_fini(&wakes);
        keel_sock_close(cfd);
        return keel_rx_make_result_err(rt, "io error");
    }
    KeelNetSlot *cs = keel_rx_slot_ptr_locked(r, csidx);
    cs->family = (has_peer && peer->ss_family == AF_INET6) ? AF_INET6 : AF_INET;
    if (!keel_rx_iocp_bind_slot_locked(r, csidx)) {
        keel_rx_close_slot_detach_locked(r, csidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
        keel_rx_wake_batch_fini(&wakes);
        return keel_rx_make_result_err(rt, "io error");
    }
    keel_os_lock_release(r->lock);
    keel_rx_wake_batch_fini(&wakes);
    return keel_rx_make_accepted_result(rt, cid, has_peer, peer);
}

bool keel_rx_iocp_submit_accept(KeelRt *rt, KeelReactor *r, int64_t handle_id,
                               KeelVal *out_done_res, KeelIocpOp **out_op) {
    const char *err_tag = NULL;
    keel_sock_t accepted = KEEL_INVALID_SOCK;
    bool has_peer = false;
    struct sockaddr_storage peer;
    memset(&peer, 0, sizeof(peer));
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering op. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "invalid handle");
        return false;
    }
    if (!keel_rx_iocp_bind_slot_locked(r, sidx) || !keel_rx_iocp_ensure_accept_fns_locked(r, s->fd, s->family)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    keel_sock_t cfd = keel_rx_iocp_create_socket(s->family);
    if (cfd == KEEL_INVALID_SOCK) {
        int e = keel_sock_errno();
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
        return false;
    }
    KeelIocpOp *op = keel_rx_iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_ACCEPT);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_sock_close(cfd);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    op->accept_sock = cfd;
    if (!keel_rx_iocp_op_alloc_buf_locked(r, op, (size_t)(2u * KEEL_IOCP_ADDR_STRIDE), true)) {
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }

    int fam_idx = (s->family == AF_INET6) ? 1 : 0;
    DWORD bytes_xfer = 0;
    BOOL ok = r->fn_acceptex[fam_idx](
        s->fd, op->accept_sock, op->buf, 0,
        KEEL_IOCP_ADDR_STRIDE, KEEL_IOCP_ADDR_STRIDE,
        &bytes_xfer, &op->ov);
    if (ok && s->skip_iocp_on_success) {
        if (setsockopt(op->accept_sock, SOL_SOCKET, SO_UPDATE_ACCEPT_CONTEXT,
                       (const char *)&s->fd, (int)sizeof(s->fd)) != 0) {
            int e = WSAGetLastError();
            keel_rx_iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
        if (r->fn_getacceptaddrs[fam_idx] && op->buf) {
            struct sockaddr *loc_sa = NULL;
            struct sockaddr *rem_sa = NULL;
            INT loc_len = 0, rem_len = 0;
            r->fn_getacceptaddrs[fam_idx](
                op->buf, 0, KEEL_IOCP_ADDR_STRIDE, KEEL_IOCP_ADDR_STRIDE,
                &loc_sa, &loc_len, &rem_sa, &rem_len);
            if (rem_sa && rem_len > 0 && (size_t)rem_len <= sizeof(peer)) {
                memcpy(&peer, rem_sa, (size_t)rem_len);
                has_peer = true;
            }
        }
        accepted = op->accept_sock;
        op->accept_sock = KEEL_INVALID_SOCK;
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        if (!has_peer) {
            socklen_t plen = (socklen_t)sizeof(peer);
            if (getpeername(accepted, (struct sockaddr *)&peer, &plen) == 0) {
                has_peer = true;
            }
        }
        *out_done_res = keel_rx_iocp_finish_accepted_sock(rt, r, accepted, has_peer, &peer);
        return false;
    }
    if (!ok) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            keel_rx_iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    keel_rx_iocp_slot_append_locked(s, op);
    if (!keel_rx_park_on_iocp_op_locked(rt, r, sidx, false, op, &parked_tok)) {
        op->orphaned = true;
        keel_rx_iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}

bool keel_rx_iocp_submit_connect(KeelRt *rt, KeelReactor *r,
                                const struct sockaddr_storage *ss, socklen_t slen, int family,
                                KeelVal *out_done_res, int64_t *out_hid, KeelIocpOp **out_op) {
    keel_sock_t fd = keel_rx_iocp_create_socket(family);
    if (fd == KEEL_INVALID_SOCK) {
        *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(keel_sock_errno()));
        return false;
    }
    struct sockaddr_storage local_ss;
    socklen_t local_len = 0;
    memset(&local_ss, 0, sizeof(local_ss));
    if (family == AF_INET) {
        struct sockaddr_in *l4 = (struct sockaddr_in *)&local_ss;
        l4->sin_family = AF_INET;
        l4->sin_addr.s_addr = htonl(INADDR_ANY);
        l4->sin_port = 0;
        local_len = (socklen_t)sizeof(struct sockaddr_in);
    } else {
        struct sockaddr_in6 *l6 = (struct sockaddr_in6 *)&local_ss;
        l6->sin6_family = AF_INET6;
        l6->sin6_port = 0;
        local_len = (socklen_t)sizeof(struct sockaddr_in6);
    }
    if (bind(fd, (struct sockaddr *)&local_ss, (int)local_len) != 0) {
        int e = keel_sock_errno();
        keel_sock_close(fd);
        *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
        return false;
    }

    ReactorWakeBatch wakes;
    keel_rx_wake_batch_init(&wakes);
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering op. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    int64_t hid = keel_rx_alloc_slot_locked(r, rt, KEEL_NET_CONNECTING, fd, &sidx);
    if (hid == 0) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_rx_wake_batch_fini(&wakes);
        keel_sock_close(fd);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    KeelNetSlot *s = keel_rx_slot_ptr_locked(r, sidx);
    s->family = family;
    if (!keel_rx_iocp_bind_slot_locked(r, sidx) || !keel_rx_iocp_ensure_connect_fn_locked(r, fd, family)) {
        keel_rx_close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
        keel_rx_wake_batch_fini(&wakes);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    KeelIocpOp *op = keel_rx_iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_CONNECT);
    if (!op) {
        keel_rx_close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
        keel_rx_wake_batch_fini(&wakes);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }

    int fam_idx = (family == AF_INET6) ? 1 : 0;
    DWORD bytes_xfer = 0;
    BOOL ok = r->fn_connectex[fam_idx](
        fd, (const struct sockaddr *)ss, (int)slen, NULL, 0, &bytes_xfer, &op->ov);
    if (ok && s->skip_iocp_on_success) {
        keel_rx_iocp_op_free_locked(r, op);
        if (setsockopt(fd, SOL_SOCKET, SO_UPDATE_CONNECT_CONTEXT, NULL, 0) != 0) {
            int e = WSAGetLastError();
            keel_rx_close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
            keel_rx_wake_batch_fini(&wakes);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
        s->kind = (uint8_t)KEEL_NET_STREAM;
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_rx_wake_batch_fini(&wakes);
        *out_done_res = keel_rx_make_result_ok_val(rt, keel_val_int(hid));
        return false;
    }
    if (!ok) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            keel_rx_iocp_op_free_locked(r, op);
            keel_rx_close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
            keel_rx_wake_batch_fini(&wakes);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    keel_rx_iocp_slot_append_locked(s, op);
    if (!keel_rx_park_on_iocp_op_locked(rt, r, sidx, true, op, &parked_tok)) {
        op->orphaned = true;
        keel_rx_iocp_cancel_op_locked(r, op);
        keel_rx_close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_rx_wake_batch_dispatch_unlocked(rt->exec, &wakes);
        keel_rx_wake_batch_fini(&wakes);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);
    keel_rx_wake_batch_fini(&wakes);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_hid = hid;
    *out_op = op;
    return true;
}

bool keel_rx_iocp_submit_read(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                             KeelVal *out_done_res, KeelIocpOp **out_op) {
    if (max_bytes <= 0) {
        *out_done_res = keel_rx_make_result_err(rt, "invalid argument");
        return false;
    }
    const char *err_tag = NULL;
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering op. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "invalid handle");
        return false;
    }
    if (!keel_rx_iocp_bind_slot_locked(r, sidx)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    size_t cap = ((uint64_t)max_bytes > KEEL_NET_MAX_READ_BYTES)
                     ? KEEL_NET_MAX_READ_BYTES
                     : (size_t)max_bytes;
    KeelIocpOp *op = keel_rx_iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_READ);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    if (!keel_rx_iocp_op_alloc_buf_locked(r, op, cap, false)) {
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    op->wsabuf.buf = (CHAR *)op->buf;
    op->wsabuf.len = (ULONG)cap;
    op->flags = 0;

    DWORD bytes_xfer = 0;
    int rc = WSARecv(s->fd, &op->wsabuf, 1, &bytes_xfer, &op->flags, &op->ov, NULL);
    if (rc == 0 && s->skip_iocp_on_success) {
        /* M4: Transfer heap op->buf ownership directly without a second post-recv malloc. */
        uint8_t stack_copy[KEEL_IOCP_INLINE_BUF_BYTES];
        uint8_t *copy_buf = stack_copy;
        bool free_copy = false;
        size_t nbytes = (size_t)bytes_xfer;
        if (!op->buf_is_inline) {
            copy_buf = op->buf;
            free_copy = true;
            if (r->inflight_buf_bytes >= op->buf_cap) r->inflight_buf_bytes -= op->buf_cap;
            else r->inflight_buf_bytes = 0u;
            op->buf = NULL;
            op->buf_cap = 0u;
            op->buf_is_inline = true;
        } else if (nbytes > 0u) {
            memcpy(stack_copy, op->buf, nbytes);
        }
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);

        size_t mark = rt->temp_root_count;
        KeelObjBytes *bs = keel_alloc_bytes_copy(rt, copy_buf, nbytes);
        if (free_copy) free(copy_buf);
        size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
        *out_done_res = keel_rx_make_result_ok_rooted(rt, r_bs);
        keel_gc_root_pop(rt, mark);
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            keel_rx_iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    keel_rx_iocp_slot_append_locked(s, op);
    if (!keel_rx_park_on_iocp_op_locked(rt, r, sidx, false, op, &parked_tok)) {
        op->orphaned = true;
        keel_rx_iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}

bool keel_rx_iocp_submit_write(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                              KeelVal *out_done_res, KeelIocpOp **out_op) {
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_done_res = keel_rx_make_result_err(rt, "invalid argument");
        return false;
    }
    size_t to_send = (bs->len > KEEL_NET_MAX_WRITE_BYTES) ? KEEL_NET_MAX_WRITE_BYTES : bs->len;
    const uint8_t *src = bs->buf ? (bs->buf->data + bs->start) : (const uint8_t *)"";
    const char *err_tag = NULL;
    KeelWaitToken *parked_tok = NULL;

    /* H1 + L1: Validate handle under r->lock before returning Ok(0), and pre-reserve external credit. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "invalid handle");
        return false;
    }
    if (to_send == 0u) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_ok_val(rt, keel_val_int(0));
        return false;
    }
    if (!keel_rx_iocp_bind_slot_locked(r, sidx)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    KeelIocpOp *op = keel_rx_iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_WRITE);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    if (!keel_rx_iocp_op_alloc_buf_locked(r, op, to_send, false)) {
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    memcpy(op->buf, src, to_send);
    op->wsabuf.buf = (CHAR *)op->buf;
    op->wsabuf.len = (ULONG)to_send;

    DWORD bytes_xfer = 0;
    int rc = WSASend(s->fd, &op->wsabuf, 1, &bytes_xfer, 0, &op->ov, NULL);
    if (rc == 0 && s->skip_iocp_on_success) {
        keel_rx_iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_ok_val(rt, keel_val_int((int64_t)bytes_xfer));
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            keel_rx_iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    keel_rx_iocp_slot_append_locked(s, op);
    if (!keel_rx_park_on_iocp_op_locked(rt, r, sidx, true, op, &parked_tok)) {
        op->orphaned = true;
        keel_rx_iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = keel_rx_make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}

#endif /* KEEL_REACTOR_IOCP */
