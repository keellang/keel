#ifndef KEEL_REACTOR_INTERNAL_H
#define KEEL_REACTOR_INTERNAL_H

#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#if !defined(_WIN32_WINNT) || (_WIN32_WINNT < 0x0600)
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#include <mswsock.h>
#include <windows.h>
#define KEEL_REACTOR_IOCP 1
#endif

#include "keel_rt_internal.h"

#ifndef __wasi__

#ifndef _WIN32
#include <arpa/inet.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__)
#define KEEL_REACTOR_KQUEUE 1
#include <sys/event.h>
#elif defined(__linux__)
#define KEEL_REACTOR_EPOLL 1
#include <sys/epoll.h>
#include <sys/eventfd.h>
#else
#define KEEL_REACTOR_POLL 1
#include <poll.h>
#endif
#endif

/* ============================================================================
 * Platform Socket Abstraction & Monotonic Clock
 * ============================================================================ */

#ifdef _WIN32
typedef SOCKET keel_sock_t;
#define KEEL_INVALID_SOCK INVALID_SOCKET
#define keel_sock_close(s) closesocket(s)
#define keel_sock_errno() WSAGetLastError()
#else
typedef int keel_sock_t;
#define KEEL_INVALID_SOCK (-1)
#define keel_sock_close(s) close(s)
#define keel_sock_errno() errno
#endif

#define KEEL_NET_MAX_READ_BYTES           (4u * 1024u * 1024u)
#define KEEL_NET_MAX_WRITE_BYTES          (4u * 1024u * 1024u)
#define KEEL_REACTOR_SLOT_PAGE_SHIFT      8u
#define KEEL_REACTOR_SLOT_PAGE_SIZE       (1u << KEEL_REACTOR_SLOT_PAGE_SHIFT) /* 256 */
#define KEEL_REACTOR_MAX_SLOTS            65536u
#define KEEL_REACTOR_MAX_PAGES            257u /* covers slot indices 1..65536 */
#define KEEL_REACTOR_MAX_GEN              0x7FFFFFFEu
#define KEEL_REACTOR_MAX_TIMERS           65536u
#define KEEL_REACTOR_MAX_WAITERS          65536u
#define KEEL_REACTOR_MAX_IOCP_OPS         16384u
#define KEEL_REACTOR_MAX_IOCP_BUF_BYTES   (64u * 1024u * 1024u)
#define KEEL_NET_EV_READ                  1u
#define KEEL_NET_EV_WRITE                 2u
#define KEEL_NET_EV_REGISTERED            4u

#if defined(KEEL_REACTOR_IOCP)
#define KEEL_IOCP_WAKE_KEY ((ULONG_PTR)UINTPTR_MAX)
#elif defined(KEEL_REACTOR_EPOLL)
#define KEEL_EPOLL_WAKE_TAG UINT64_MAX
#elif defined(KEEL_REACTOR_KQUEUE)
#define KEEL_KQUEUE_WAKE_IDENT ((uintptr_t)0x4B45454Cu)
#endif

typedef enum KeelNetSlotKind {
    KEEL_NET_FREE       = 0,
    KEEL_NET_LISTENER   = 1,
    KEEL_NET_STREAM     = 2,
    KEEL_NET_CONNECTING = 3,
    KEEL_NET_RETIRED    = 4
} KeelNetSlotKind;

typedef enum KeelNetOpKind {
    KEEL_NET_OP_ACCEPT  = 1,
    KEEL_NET_OP_CONNECT = 2,
    KEEL_NET_OP_READ    = 3,
    KEEL_NET_OP_WRITE   = 4,
    KEEL_NET_OP_SLEEP   = 5
} KeelNetOpKind;

#if defined(KEEL_REACTOR_IOCP)
#define KEEL_IOCP_ADDR_STRIDE ((DWORD)(sizeof(struct sockaddr_storage) + 16u))
#define KEEL_IOCP_INLINE_BUF_BYTES 4096u
#define KEEL_IOCP_FREELIST_MAX     256u

typedef struct KeelIocpOp {
    OVERLAPPED ov;                 /* MUST be offset 0 for OVERLAPPED_ENTRY cast */
    struct KeelIocpOp *all_prev;
    struct KeelIocpOp *all_next;
    struct KeelIocpOp *slot_prev;
    struct KeelIocpOp *slot_next;
    KeelReactor *reactor;
    KeelRt *owner_rt;              /* Immutable creator runtime (M1 scoped IOCP reset) */
    uint64_t owner_call_gen;       /* Immutable creator call_gen */
    uint32_t slot_idx;
    uint32_t slot_gen;
    KeelNetOpKind op_kind;
    bool in_flight;
    bool completed;
    bool orphaned;
    bool has_peer_addr;
    bool buf_is_inline;
    KeelWaitToken *token;
    WSABUF wsabuf;
    uint8_t *buf;                  /* inline_buf or C-heap buffer (never GC nursery) */
    size_t buf_cap;                /* Heap bytes accounted against reactor->inflight_buf_bytes */
    DWORD flags;                   /* WSARecv flags storage while in_flight */
    DWORD transferred;
    DWORD win_err;
    keel_sock_t accept_sock;
    struct sockaddr_storage peer_addr;
    uint8_t inline_buf[KEEL_IOCP_INLINE_BUF_BYTES];
} KeelIocpOp;

_Static_assert(offsetof(KeelIocpOp, ov) == 0, "KeelIocpOp.ov must be at offset 0");
#endif

typedef struct KeelNetSlot {
    keel_sock_t fd;
    uint32_t gen;
    uint8_t kind;
    uint8_t armed_mask;
    uint8_t pad_slot[2];
    KeelRt *owner_rt;              /* Creator runtime (for scoped reset of KEEL_NET_CONNECTING) */
    uint64_t owner_call_gen;       /* Creator call_gen */
#if defined(KEEL_REACTOR_IOCP)
    int family;
    bool iocp_bound;
    bool skip_iocp_on_success;
    KeelIocpOp *ops_head;
    KeelIocpOp *ops_tail;
#endif
    KeelWaitNode *read_head;
    KeelWaitNode *read_tail;
    KeelWaitNode *write_head;
    KeelWaitNode *write_tail;
} KeelNetSlot;

struct KeelReactor {
    KeelExecState *exec;
    void *lock;                    /* Level 3 lock (keel_os_lock_*): protects all mutable reactor state */
#if defined(KEEL_REACTOR_KQUEUE)
    int backend_fd;
    uint32_t wake_armed;
#elif defined(KEEL_REACTOR_EPOLL)
    int backend_fd;
    int wake_fd;                   /* eventfd wake bell */
#elif defined(KEEL_REACTOR_IOCP)
    bool wsa_started;
    HANDLE iocp;
    LARGE_INTEGER counter_freq;
    LPFN_ACCEPTEX fn_acceptex[2];
    LPFN_CONNECTEX fn_connectex[2];
    LPFN_GETACCEPTEXSOCKADDRS fn_getacceptaddrs[2];
    KeelIocpOp *all_ops_head;
    KeelIocpOp *all_ops_tail;
    KeelIocpOp *free_ops_head;
    size_t free_ops_count;
    size_t inflight_count;
    size_t total_ops_count;
    size_t inflight_buf_bytes;
#else
    int wake_pipe[2];
    uint32_t poll_cursor;          /* Rotating cursor for H4 stack-buffer poll fallback */
#endif
    /* Fixed-address paged slot table (never realloc-invalidated; protected by lock). */
    KeelNetSlot *slot_pages[KEEL_REACTOR_MAX_PAGES];
    uint32_t page_count;           /* Allocated page count (indices < page_count * 256) */
    size_t active_slots;

    KeelWaitToken **timers;
    size_t timer_len;
    size_t timer_cap;
    uint64_t next_timer_seq;

    size_t active_waiters;
};

/* Helper list for waking detached tokens strictly AFTER unlocking r->lock. */
typedef struct ReactorWakeBatch {
    KeelWaitToken *inline_buf[32];
    KeelWaitToken **items;
    size_t len;
    size_t cap;
} ReactorWakeBatch;

/* Shared helpers in keel_reactor.c */
void keel_rx_wake_batch_init(ReactorWakeBatch *b);
void keel_rx_wake_batch_fini(ReactorWakeBatch *b);
void keel_rx_wake_batch_push(ReactorWakeBatch *b, KeelWaitToken *tok);
void keel_rx_wake_batch_dispatch_unlocked(KeelExecState *exec, ReactorWakeBatch *b);
uint64_t keel_rx_monotonic_ms(const KeelReactor *r);
const char *keel_rx_map_sock_error(int err);
KeelNetSlot *keel_rx_slot_ptr_locked(KeelReactor *r, uint32_t idx);
int64_t keel_rx_alloc_slot_locked(KeelReactor *r, KeelRt *rt, KeelNetSlotKind kind,
                                  keel_sock_t fd, uint32_t *out_idx);
KeelNetSlot *keel_rx_lookup_slot_locked(KeelReactor *r, int64_t handle_id,
                                        uint32_t *out_idx, const char **out_err);
void keel_rx_net_list_append(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node);
void keel_rx_net_list_remove(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node);
bool keel_rx_update_interest_locked(KeelReactor *r, uint32_t slot_idx);
void keel_rx_wake_slot_waiters_locked(KeelNetSlot *s, bool wake_read, bool wake_write,
                                      ReactorWakeBatch *wakes);
void keel_rx_close_slot_and_wake_locked(KeelReactor *r, uint32_t slot_idx,
                                        ReactorWakeBatch *wakes);
void keel_rx_close_slot_detach_locked(KeelReactor *r, uint32_t slot_idx, ReactorWakeBatch *batch);
KeelVal keel_rx_make_accepted_result(KeelRt *rt, int64_t cid, bool has_peer,
                                     const struct sockaddr_storage *peer);
#if defined(KEEL_REACTOR_IOCP)
bool keel_rx_park_on_iocp_op_locked(KeelRt *rt, KeelReactor *r, uint32_t slot_idx,
                                    bool for_write, KeelIocpOp *op, KeelWaitToken **out_tok);
#endif
bool keel_rx_format_sockaddr(const struct sockaddr_storage *ss, char *ip_buf,
                             size_t ip_cap, int64_t *out_port);
KeelVal keel_rx_make_result_err(KeelRt *rt, const char *err_tag);
KeelVal keel_rx_make_result_ok_rooted(KeelRt *rt, size_t val_root);
KeelVal keel_rx_make_result_ok_val(KeelRt *rt, KeelVal val);
KeelObjTuple *keel_rx_alloc_net_tuple_rooted(KeelRt *rt, const size_t *item_roots, size_t count);

#if defined(KEEL_REACTOR_IOCP)
/* Windows IOCP helpers & submissions (keel_reactor_win.c) */
keel_sock_t keel_rx_iocp_create_socket(int family);
bool keel_rx_iocp_bind_slot_locked(KeelReactor *r, uint32_t slot_idx);
bool keel_rx_iocp_ensure_accept_fns_locked(KeelReactor *r, keel_sock_t fd, int family);
bool keel_rx_iocp_ensure_connect_fn_locked(KeelReactor *r, keel_sock_t fd, int family);
void keel_rx_iocp_all_append_locked(KeelReactor *r, KeelIocpOp *op);
void keel_rx_iocp_all_unlink_locked(KeelReactor *r, KeelIocpOp *op);
void keel_rx_iocp_slot_append_locked(KeelNetSlot *s, KeelIocpOp *op);
void keel_rx_iocp_slot_unlink_locked(KeelNetSlot *s, KeelIocpOp *op);
KeelIocpOp *keel_rx_iocp_op_alloc_locked(KeelReactor *r, KeelRt *rt, uint32_t slot_idx,
                                         uint32_t slot_gen, KeelNetOpKind kind);
bool keel_rx_iocp_op_alloc_buf_locked(KeelReactor *r, KeelIocpOp *op, size_t len, bool zero_fill);
void keel_rx_iocp_op_free_locked(KeelReactor *r, KeelIocpOp *op);
void keel_rx_iocp_cancel_op_locked(KeelReactor *r, KeelIocpOp *op);
KeelVal keel_rx_iocp_finish_accepted_sock(KeelRt *rt, KeelReactor *r, keel_sock_t cfd,
                                          bool has_peer, const struct sockaddr_storage *peer);
bool keel_rx_iocp_submit_accept(KeelRt *rt, KeelReactor *r, int64_t handle_id,
                                KeelVal *out_done_res, KeelIocpOp **out_op);
bool keel_rx_iocp_submit_connect(KeelRt *rt, KeelReactor *r,
                                 const struct sockaddr_storage *ss, socklen_t slen, int family,
                                 KeelVal *out_done_res, int64_t *out_handle, KeelIocpOp **out_op);
bool keel_rx_iocp_submit_read(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                              KeelVal *out_done_res, KeelIocpOp **out_op);
bool keel_rx_iocp_submit_write(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                               KeelVal *out_done_res, KeelIocpOp **out_op);
#else
/* POSIX non-blocking operation attempts (keel_reactor_posix.c) */
bool keel_rx_is_wouldblock_err(int err);
bool keel_rx_set_fd_nonblock_cloexec(int fd);
bool keel_rx_set_socket_nonblock_cloexec(keel_sock_t fd);
bool keel_rx_park_on_slot_locked(KeelRt *rt, KeelReactor *r, uint32_t slot_idx,
                                 bool for_write, KeelWaitToken **out_tok);
int keel_rx_try_accept_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal *out_res);
int keel_rx_try_read_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                             KeelVal *out_res);
int keel_rx_try_write_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                              KeelVal *out_res);
#endif

#endif /* !__wasi__ */
#endif /* KEEL_REACTOR_INTERNAL_H */
