#include "keel_reactor_internal.h"

#if !defined(__wasi__) && !defined(KEEL_REACTOR_IOCP)

bool keel_rx_is_wouldblock_err(int err) {
    return err == EAGAIN || err == EWOULDBLOCK || err == EINPROGRESS;
}

bool keel_rx_set_fd_nonblock_cloexec(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return false;
    if (fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return false;
    int fdflags = fcntl(fd, F_GETFD, 0);
    if (fdflags < 0) return false;
    if (fcntl(fd, F_SETFD, fdflags | FD_CLOEXEC) < 0) return false;
    return true;
}

bool keel_rx_set_socket_nonblock_cloexec(keel_sock_t fd) {
    if (!keel_rx_set_fd_nonblock_cloexec(fd)) return false;
#ifdef SO_NOSIGPIPE
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, (socklen_t)sizeof(one));
#endif
    return true;
}

/* ============================================================================
 * POSIX Non-Blocking Operation Attempts (Atomic Try + Park Under r->lock)
 * Returns: 1 = completed (out_res filled), 0 = parked on reactor (external credited)
 * ============================================================================ */

int keel_rx_try_accept_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal *out_res) {
    const char *err_tag = NULL;
    struct sockaddr_storage peer;
    socklen_t peer_len = (socklen_t)sizeof(peer);
    int64_t cid = 0;
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering waiter. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_err(rt, "invalid handle");
        return 1;
    }
    keel_sock_t cfd = KEEL_INVALID_SOCK;
    for (;;) {
        peer_len = (socklen_t)sizeof(peer);
        cfd = accept(s->fd, (struct sockaddr *)&peer, &peer_len);
        if (cfd != KEEL_INVALID_SOCK) break;
        int e = keel_sock_errno();
        if (e == EINTR) continue;
        if (keel_rx_is_wouldblock_err(e)) {
            bool ok = keel_rx_park_on_slot_locked(rt, r, sidx, false, &parked_tok);
            keel_os_lock_release(r->lock);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = keel_rx_make_result_err(rt, "io error");
                return 1;
            }
#if defined(KEEL_REACTOR_POLL)
            keel_reactor_wake(r);
#endif
            keel_sched_park_token(rt, rt->current_task, parked_tok);
            return 0;
        }
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(e));
        return 1;
    }
    if (!keel_rx_set_socket_nonblock_cloexec(cfd)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_sock_close(cfd);
        *out_res = keel_rx_make_result_err(rt, "io error");
        return 1;
    }
    cid = keel_rx_alloc_slot_locked(r, rt, KEEL_NET_STREAM, cfd, NULL);
    keel_os_lock_release(r->lock);
    keel_sched_q_external_dec(rt->exec, 1u);
    if (cid == 0) {
        keel_sock_close(cfd);
        *out_res = keel_rx_make_result_err(rt, "io error");
        return 1;
    }
    *out_res = keel_rx_make_accepted_result(rt, cid, true, &peer);
    return 1;
}

int keel_rx_try_read_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                            KeelVal *out_res) {
    if (max_bytes <= 0) {
        *out_res = keel_rx_make_result_err(rt, "invalid argument");
        return 1;
    }
    size_t cap = ((uint64_t)max_bytes > KEEL_NET_MAX_READ_BYTES)
                     ? KEEL_NET_MAX_READ_BYTES
                     : (size_t)max_bytes;
    uint8_t stack_buf[4096];
    uint8_t *buf = stack_buf;
    if (cap > sizeof(stack_buf)) {
        buf = (uint8_t *)malloc(cap);
        if (!buf) {
            buf = stack_buf;
            cap = sizeof(stack_buf);
        }
    }

    const char *err_tag = NULL;
    KeelWaitToken *parked_tok = NULL;
    ssize_t n = -1;
    int err_no = 0;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering waiter. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        if (buf != stack_buf) free(buf);
        *out_res = keel_rx_make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        if (buf != stack_buf) free(buf);
        *out_res = keel_rx_make_result_err(rt, "invalid handle");
        return 1;
    }
    do {
        n = recv(s->fd, buf, cap, 0);
    } while (n < 0 && errno == EINTR);
    if (n < 0) {
        err_no = keel_sock_errno();
        if (keel_rx_is_wouldblock_err(err_no)) {
            bool ok = keel_rx_park_on_slot_locked(rt, r, sidx, false, &parked_tok);
            keel_os_lock_release(r->lock);
            if (buf != stack_buf) free(buf);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = keel_rx_make_result_err(rt, "io error");
                return 1;
            }
#if defined(KEEL_REACTOR_POLL)
            keel_reactor_wake(r);
#endif
            keel_sched_park_token(rt, rt->current_task, parked_tok);
            return 0;
        }
    }
    keel_os_lock_release(r->lock);
    keel_sched_q_external_dec(rt->exec, 1u);

    if (n < 0) {
        if (buf != stack_buf) free(buf);
        *out_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(err_no));
        return 1;
    }
    size_t mark = rt->temp_root_count;
    KeelObjBytes *bs = keel_alloc_bytes_copy(rt, buf, (size_t)n);
    if (buf != stack_buf) free(buf);
    size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
    *out_res = keel_rx_make_result_ok_rooted(rt, r_bs);
    keel_gc_root_pop(rt, mark);
    return 1;
}

int keel_rx_try_write_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                             KeelVal *out_res) {
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_res = keel_rx_make_result_err(rt, "invalid argument");
        return 1;
    }
    /* No GC happens while r->lock is held; shard heap cannot move bs->buf. */
    const uint8_t *ptr = bs->buf ? (bs->buf->data + bs->start) : (const uint8_t *)"";
    size_t len = (bs->len > KEEL_NET_MAX_WRITE_BYTES) ? KEEL_NET_MAX_WRITE_BYTES : bs->len;
    const char *err_tag = NULL;
    KeelWaitToken *parked_tok = NULL;
    ssize_t n = -1;
    int err_no = 0;

    /* H1 + L1: Validate handle under r->lock before Ok(0), and pre-reserve external credit. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = keel_rx_lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_err(rt, "invalid handle");
        return 1;
    }
    if (len == 0u) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = keel_rx_make_result_ok_val(rt, keel_val_int(0));
        return 1;
    }
#if defined(MSG_NOSIGNAL)
    do {
        n = send(s->fd, ptr, len, MSG_NOSIGNAL);
    } while (n < 0 && errno == EINTR);
#else
    do {
        n = send(s->fd, ptr, len, 0);
    } while (n < 0 && errno == EINTR);
#endif
    if (n < 0) {
        err_no = keel_sock_errno();
        if (keel_rx_is_wouldblock_err(err_no)) {
            bool ok = keel_rx_park_on_slot_locked(rt, r, sidx, true, &parked_tok);
            keel_os_lock_release(r->lock);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = keel_rx_make_result_err(rt, "io error");
                return 1;
            }
#if defined(KEEL_REACTOR_POLL)
            keel_reactor_wake(r);
#endif
            keel_sched_park_token(rt, rt->current_task, parked_tok);
            return 0;
        }
    }
    keel_os_lock_release(r->lock);
    keel_sched_q_external_dec(rt->exec, 1u);

    if (n < 0) {
        *out_res = keel_rx_make_result_err(rt, keel_rx_map_sock_error(err_no));
        return 1;
    }
    *out_res = keel_rx_make_result_ok_val(rt, keel_val_int((int64_t)n));
    return 1;
}

#endif /* !__wasi__ && !KEEL_REACTOR_IOCP */
