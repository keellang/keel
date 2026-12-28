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

#ifdef __wasi__

static KeelVal wasi_make_result_err(KeelRt *rt, const char *msg) {
    size_t mark = rt->temp_root_count;
    KeelObjString *s = keel_alloc_string(rt, msg, strlen(msg));
    size_t r_s = keel_gc_root_push(rt, keel_val_obj(&s->hdr));
    KeelObjVariant *v = keel_alloc_variant1(rt, "Result", "Err", r_s);
    keel_gc_root_pop(rt, mark);
    return keel_val_obj(&v->hdr);
}

void keel_reactor_destroy(KeelRt *rt) { (void)rt; }
void keel_reactor_reset_call_state(KeelRt *rt) { (void)rt; }
bool keel_reactor_has_waiters(const KeelRt *rt) { (void)rt; return false; }
void keel_reactor_poll(KeelRt *rt, int timeout_ms) { (void)rt; (void)timeout_ms; }
void keel_reactor_unlink_waiter(KeelWaitToken *tok) { (void)tok; }
int32_t keel_reactor_step_cont(KeelRt *rt, KeelFrame *f) { (void)rt; (void)f; return KEEL_STEP_DONE; }
void keel_reactor_cont_on_panic(KeelRt *rt, KeelFrame *f) { (void)rt; (void)f; }

int32_t keel_reactor_sync_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                             const int32_t *args, int32_t argc, int32_t span_id, bool *handled) {
    (void)args; (void)argc; (void)span_id;
    if (strncmp(op, "net_", 4) == 0) {
        *handled = true;
        frame->hdr.slots[dst] = wasi_make_result_err(rt, "unsupported");
        return KEEL_OK;
    }
    *handled = false;
    return KEEL_OK;
}

int32_t keel_rt_async_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                            const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    (void)op; (void)args; (void)argc; (void)next_pc;
    if (rt->ctfe_budget != NULL) {
        return keel_raise_fatal_span_id(
            rt, "async IO operation is not allowed in constant evaluation", span_id);
    }
    if (rt->current_task && rt->current_task->pending_cancel) {
        KeelObjFailure *reason = rt->current_task->pending_cancel;
        rt->current_task->pending_cancel = NULL;
        rt->current_task->pending_panic = reason;
        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &reason->hdr);
        return KEEL_STEP_PANICKED;
    }
    frame->hdr.slots[dst] = wasi_make_result_err(rt, "unsupported");
    return KEEL_OK;
}

#else /* !__wasi__ */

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
#define KEEL_REACTOR_MAX_SLOTS            65536u
#define KEEL_REACTOR_MAX_TIMERS           65536u
#define KEEL_REACTOR_MAX_WAITERS          65536u
#define KEEL_REACTOR_MAX_IOCP_OPS         16384u
#define KEEL_REACTOR_MAX_IOCP_BUF_BYTES   (64u * 1024u * 1024u)
#define KEEL_NET_EV_READ                  1u
#define KEEL_NET_EV_WRITE                 2u
#define KEEL_NET_EV_REGISTERED            4u

typedef enum KeelNetSlotKind {
    KEEL_NET_FREE       = 0,
    KEEL_NET_LISTENER   = 1,
    KEEL_NET_STREAM     = 2,
    KEEL_NET_CONNECTING = 3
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
#if defined(KEEL_REACTOR_KQUEUE) || defined(KEEL_REACTOR_EPOLL)
    int backend_fd;
#elif defined(KEEL_REACTOR_IOCP)
    bool wsa_started;
    HANDLE iocp;
    HANDLE sleep_timer;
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
#endif
    KeelNetSlot *slots;
    size_t slot_cap;
    size_t active_slots;

    KeelWaitToken **timers;
    size_t timer_len;
    size_t timer_cap;
    uint64_t next_timer_seq;

    size_t active_waiters;
};

static uint64_t monotonic_ms(const KeelReactor *r) {
#ifdef _WIN32
    LARGE_INTEGER now;
    if (r->counter_freq.QuadPart > 0 && QueryPerformanceCounter(&now)) {
        uint64_t ticks = (uint64_t)now.QuadPart;
        uint64_t freq = (uint64_t)r->counter_freq.QuadPart;
        return (ticks / freq) * 1000ULL + ((ticks % freq) * 1000ULL) / freq;
    }
    return (uint64_t)GetTickCount64();
#else
    (void)r;
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
        return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
    }
    return 0;
#endif
}

#ifdef _WIN32
#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 0x00000002
#endif
static void win_sleep_hires_ms(KeelReactor *r, DWORD ms) {
    if (r->sleep_timer) {
        LARGE_INTEGER due;
        due.QuadPart = -((LONGLONG)ms * 10000LL);
        if (SetWaitableTimer(r->sleep_timer, &due, 0, NULL, NULL, FALSE) &&
            WaitForSingleObject(r->sleep_timer, INFINITE) == WAIT_OBJECT_0) return;
    }
    Sleep(ms);
}
#endif

#if !defined(KEEL_REACTOR_IOCP)
static bool is_wouldblock_err(int err) {
    return err == EAGAIN || err == EWOULDBLOCK || err == EINPROGRESS;
}
#endif

static const char *map_sock_error(int err) {
#ifdef _WIN32
    switch (err) {
    case WSAEADDRINUSE: return "in use";
    case WSAECONNREFUSED:
    case ERROR_CONNECTION_REFUSED: return "refused";
    case WSAECONNRESET:
    case WSAECONNABORTED:
    case ERROR_NETNAME_DELETED:
    case ERROR_CONNECTION_ABORTED:
    case ERROR_GRACEFUL_DISCONNECT: return "reset";
    case WSAESHUTDOWN: return "broken pipe";
    case WSAENETUNREACH:
    case WSAEHOSTUNREACH:
    case ERROR_NETWORK_UNREACHABLE:
    case ERROR_HOST_UNREACHABLE: return "unreachable";
    case WSAEACCES:
    case ERROR_ACCESS_DENIED: return "denied";
    case WSAETIMEDOUT:
    case ERROR_SEM_TIMEOUT: return "timeout";
    case WSAEADDRNOTAVAIL:
    case WSAEINVAL: return "invalid address";
    case WSA_OPERATION_ABORTED: return "closed";
    default: return "io error";
    }
#else
    switch (err) {
    case EADDRINUSE: return "in use";
    case ECONNREFUSED: return "refused";
    case ECONNRESET:
    case ECONNABORTED: return "reset";
    case EPIPE:
    case ESHUTDOWN: return "broken pipe";
    case ENETUNREACH:
    case EHOSTUNREACH: return "unreachable";
    case EACCES:
    case EPERM: return "denied";
    case ETIMEDOUT: return "timeout";
    case EADDRNOTAVAIL:
    case EINVAL: return "invalid address";
    default: return "io error";
    }
#endif
}

#if !defined(KEEL_REACTOR_IOCP)
static bool set_socket_nonblock_cloexec(keel_sock_t fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return false;
    if (fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return false;
    int fdflags = fcntl(fd, F_GETFD, 0);
    if (fdflags >= 0) {
        (void)fcntl(fd, F_SETFD, fdflags | FD_CLOEXEC);
    }
#ifdef SO_NOSIGPIPE
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, (socklen_t)sizeof(one));
#endif
    return true;
}
#endif

/* ============================================================================
 * Reactor Lifecycle & Handle Table
 * ============================================================================ */

static KeelReactor *ensure_reactor(KeelRt *rt) {
    if (rt->reactor) return rt->reactor;
    KeelReactor *r = (KeelReactor *)calloc(1, sizeof(KeelReactor));
    if (!r) return NULL;
#if defined(KEEL_REACTOR_KQUEUE)
    r->backend_fd = kqueue();
    if (r->backend_fd < 0) {
        free(r);
        return NULL;
    }
    int fdflags = fcntl(r->backend_fd, F_GETFD, 0);
    if (fdflags >= 0) (void)fcntl(r->backend_fd, F_SETFD, fdflags | FD_CLOEXEC);
#elif defined(KEEL_REACTOR_EPOLL)
    r->backend_fd = epoll_create1(EPOLL_CLOEXEC);
    if (r->backend_fd < 0) {
        free(r);
        return NULL;
    }
#elif defined(KEEL_REACTOR_IOCP)
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) {
        free(r);
        return NULL;
    }
    r->wsa_started = true;
    r->iocp = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, 1);
    if (r->iocp == NULL) {
        WSACleanup();
        free(r);
        return NULL;
    }
#endif
    r->slot_cap = 16;
    r->slots = (KeelNetSlot *)calloc(r->slot_cap, sizeof(KeelNetSlot));
    if (!r->slots) {
#if defined(KEEL_REACTOR_KQUEUE) || defined(KEEL_REACTOR_EPOLL)
        if (r->backend_fd >= 0) close(r->backend_fd);
#elif defined(KEEL_REACTOR_IOCP)
        if (r->iocp != NULL) CloseHandle(r->iocp);
        if (r->wsa_started) WSACleanup();
#endif
        free(r);
        return NULL;
    }
    for (size_t i = 0; i < r->slot_cap; i++) {
        r->slots[i].fd = KEEL_INVALID_SOCK;
        r->slots[i].gen = 1;
    }
#if defined(KEEL_REACTOR_IOCP)
    if (!QueryPerformanceFrequency(&r->counter_freq)) r->counter_freq.QuadPart = 0;
    r->sleep_timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);
#endif
    r->next_timer_seq = 1;
    rt->reactor = r;
    return r;
}

static int64_t encode_handle(uint32_t gen, uint32_t slot_idx) {
    return ((int64_t)gen << 24) | (int64_t)slot_idx;
}

static bool decode_handle(int64_t h, uint32_t *out_idx, uint32_t *out_gen) {
    if (h <= 0) return false;
    uint32_t idx = (uint32_t)(h & 0xFFFFFFLL);
    uint32_t gen = (uint32_t)((uint64_t)h >> 24);
    if (idx == 0 || gen == 0) return false;
    *out_idx = idx;
    *out_gen = gen;
    return true;
}

static uint32_t next_gen(uint32_t g) {
    return (g >= 0x7FFFFFFEu) ? 1u : (g + 1u);
}

static int64_t alloc_slot(KeelReactor *r, KeelNetSlotKind kind, keel_sock_t fd, uint32_t *out_idx) {
    if (r->active_slots >= KEEL_REACTOR_MAX_SLOTS) return 0;
    uint32_t idx = 0;
    for (size_t i = 1; i < r->slot_cap; i++) {
        if (r->slots[i].kind == KEEL_NET_FREE) {
            idx = (uint32_t)i;
            break;
        }
    }
    if (idx == 0) {
        if (r->slot_cap >= KEEL_REACTOR_MAX_SLOTS + 1u) return 0;
        size_t new_cap = r->slot_cap * 2;
        if (new_cap > KEEL_REACTOR_MAX_SLOTS + 1u) new_cap = KEEL_REACTOR_MAX_SLOTS + 1u;
        if (new_cap <= r->slot_cap || new_cap > SIZE_MAX / sizeof(KeelNetSlot)) return 0;
        KeelNetSlot *ns = (KeelNetSlot *)realloc(r->slots, new_cap * sizeof(KeelNetSlot));
        if (!ns) return 0;
        for (size_t i = r->slot_cap; i < new_cap; i++) {
            memset(&ns[i], 0, sizeof(KeelNetSlot));
            ns[i].fd = KEEL_INVALID_SOCK;
            ns[i].gen = 1;
        }
        idx = (uint32_t)r->slot_cap;
        r->slots = ns;
        r->slot_cap = new_cap;
    }
    KeelNetSlot *s = &r->slots[idx];
    s->fd = fd;
    s->kind = (uint8_t)kind;
    s->armed_mask = 0;
#if defined(KEEL_REACTOR_IOCP)
    s->family = AF_INET;
    s->iocp_bound = false;
    s->skip_iocp_on_success = false;
    s->ops_head = NULL;
    s->ops_tail = NULL;
#endif
    s->read_head = NULL;
    s->read_tail = NULL;
    s->write_head = NULL;
    s->write_tail = NULL;
    r->active_slots++;
    if (out_idx) *out_idx = idx;
    return encode_handle(s->gen, idx);
}

static KeelNetSlot *lookup_slot(KeelReactor *r, int64_t h, uint32_t *out_idx, const char **err_out) {
    uint32_t idx = 0, gen = 0;
    if (!r || !decode_handle(h, &idx, &gen) || idx >= r->slot_cap) {
        if (err_out) *err_out = "invalid handle";
        return NULL;
    }
    KeelNetSlot *s = &r->slots[idx];
    if (s->kind == KEEL_NET_FREE) {
        if (err_out) *err_out = (s->gen != gen) ? "closed" : "invalid handle";
        return NULL;
    }
    if (s->gen != gen) {
        if (err_out) *err_out = "closed";
        return NULL;
    }
    if (out_idx) *out_idx = idx;
    return s;
}

#if defined(KEEL_REACTOR_IOCP)
/* ============================================================================
 * Windows IOCP Helpers (Overlapped Socket Ops & Deferred Reclamation)
 * ============================================================================ */

static keel_sock_t iocp_create_socket(int family) {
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

static bool iocp_bind_slot(KeelReactor *r, uint32_t slot_idx) {
    if (!r || slot_idx == 0 || slot_idx >= r->slot_cap) return false;
    KeelNetSlot *s = &r->slots[slot_idx];
    if (s->iocp_bound) return true;
    if (s->fd == KEEL_INVALID_SOCK || r->iocp == NULL) return false;
    if (CreateIoCompletionPort((HANDLE)s->fd, r->iocp, (ULONG_PTR)slot_idx, 0) == NULL) {
        return false;
    }
    s->iocp_bound = true;
    /* Fast-path synchronous completions when supported by the Winsock provider (Vista+).
     * Guard gracefully: if an LSP rejects this mode, fall back to always-IOCP completions. */
    s->skip_iocp_on_success =
        SetFileCompletionNotificationModes(
            (HANDLE)s->fd,
            FILE_SKIP_COMPLETION_PORT_ON_SUCCESS | FILE_SKIP_SET_EVENT_ON_HANDLE) != 0;
    return true;
}

static bool iocp_ensure_accept_fns(KeelReactor *r, keel_sock_t fd, int family) {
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

static bool iocp_ensure_connect_fn(KeelReactor *r, keel_sock_t fd, int family) {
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

static void iocp_all_append(KeelReactor *r, KeelIocpOp *op) {
    op->all_prev = r->all_ops_tail;
    op->all_next = NULL;
    if (r->all_ops_tail) r->all_ops_tail->all_next = op;
    else r->all_ops_head = op;
    r->all_ops_tail = op;
}

static void iocp_all_unlink(KeelReactor *r, KeelIocpOp *op) {
    if (op->all_prev) op->all_prev->all_next = op->all_next;
    else if (r->all_ops_head == op) r->all_ops_head = op->all_next;
    if (op->all_next) op->all_next->all_prev = op->all_prev;
    else if (r->all_ops_tail == op) r->all_ops_tail = op->all_prev;
    op->all_prev = NULL;
    op->all_next = NULL;
}

static void iocp_slot_append(KeelNetSlot *s, KeelIocpOp *op) {
    op->slot_prev = s->ops_tail;
    op->slot_next = NULL;
    if (s->ops_tail) s->ops_tail->slot_next = op;
    else s->ops_head = op;
    s->ops_tail = op;
}

static void iocp_slot_unlink(KeelNetSlot *s, KeelIocpOp *op) {
    if (op->slot_prev) op->slot_prev->slot_next = op->slot_next;
    else if (s->ops_head == op) s->ops_head = op->slot_next;
    if (op->slot_next) op->slot_next->slot_prev = op->slot_prev;
    else if (s->ops_tail == op) s->ops_tail = op->slot_prev;
    op->slot_prev = NULL;
    op->slot_next = NULL;
}

static KeelIocpOp *iocp_op_alloc(KeelReactor *r, uint32_t slot_idx, uint32_t slot_gen,
                                 KeelNetOpKind kind) {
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
    op->slot_idx = slot_idx;
    op->slot_gen = slot_gen;
    op->op_kind = kind;
    op->accept_sock = KEEL_INVALID_SOCK;
    iocp_all_append(r, op);
    r->total_ops_count++;
    return op;
}

static bool iocp_op_alloc_buf(KeelReactor *r, KeelIocpOp *op, size_t len, bool zero_fill) {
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

static void iocp_op_free(KeelReactor *r, KeelIocpOp *op) {
    if (!op) return;
    if (op->in_flight) {
        /* Kernel still owns OVERLAPPED; defer free until completion arrives. */
        op->orphaned = true;
        op->token = NULL;
        return;
    }
    if (r) {
        iocp_all_unlink(r, op);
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

static void iocp_cancel_op(KeelReactor *r, KeelIocpOp *op) {
    if (!r || !op || !op->in_flight) return;
    if (op->slot_idx > 0 && op->slot_idx < r->slot_cap) {
        KeelNetSlot *s = &r->slots[op->slot_idx];
        if (s->kind != KEEL_NET_FREE && s->gen == op->slot_gen && s->fd != KEEL_INVALID_SOCK) {
            (void)CancelIoEx((HANDLE)s->fd, &op->ov);
        }
    }
}

static void iocp_handle_completion(KeelRt *rt, KeelReactor *r, const OVERLAPPED_ENTRY *entry) {
    if (!entry || !entry->lpOverlapped) return;
    KeelIocpOp *op = (KeelIocpOp *)entry->lpOverlapped;
    if (!op->in_flight) return;
    op->in_flight = false;
    op->completed = true;
    if (r->inflight_count > 0) r->inflight_count--;

    KeelNetSlot *s = NULL;
    if (op->slot_idx > 0 && op->slot_idx < r->slot_cap) {
        KeelNetSlot *cand = &r->slots[op->slot_idx];
        if (cand->gen == op->slot_gen && cand->kind != KEEL_NET_FREE) {
            s = cand;
            iocp_slot_unlink(s, op);
        }
    }

    if (op->orphaned) {
        iocp_op_free(r, op);
        return;
    }

    op->transferred = entry->dwNumberOfBytesTransferred;
    op->win_err = 0;

    if (!s || s->fd == KEEL_INVALID_SOCK) {
        op->win_err = (DWORD)WSA_OPERATION_ABORTED;
    } else if (entry->Internal != 0) {
        /* GQCSEx already supplies the successful byte count. Only failed
         * NTSTATUS completions need the provider's exact Winsock mapping. */
        DWORD xfer = 0;
        DWORD wsa_flags = 0;
        if (!WSAGetOverlappedResult(s->fd, &op->ov, &xfer, FALSE, &wsa_flags)) {
            DWORD err = (DWORD)WSAGetLastError();
            op->win_err = (err != 0) ? err : (DWORD)WSA_OPERATION_ABORTED;
        } else {
            op->transferred = xfer;
        }
    }

    if (op->win_err == 0 && s && s->fd != KEEL_INVALID_SOCK) {
        if (op->op_kind == KEEL_NET_OP_ACCEPT && op->accept_sock != KEEL_INVALID_SOCK) {
            if (setsockopt(op->accept_sock, SOL_SOCKET, SO_UPDATE_ACCEPT_CONTEXT,
                           (const char *)&s->fd, (int)sizeof(s->fd)) != 0) {
                op->win_err = (DWORD)WSAGetLastError();
            } else {
                int fam_idx = (s->family == AF_INET6) ? 1 : 0;
                if (r->fn_getacceptaddrs[fam_idx] && op->buf) {
                    struct sockaddr *loc_sa = NULL;
                    struct sockaddr *rem_sa = NULL;
                    INT loc_len = 0, rem_len = 0;
                    r->fn_getacceptaddrs[fam_idx](
                        op->buf, 0, KEEL_IOCP_ADDR_STRIDE, KEEL_IOCP_ADDR_STRIDE,
                        &loc_sa, &loc_len, &rem_sa, &rem_len);
                    if (rem_sa && rem_len > 0 && (size_t)rem_len <= sizeof(op->peer_addr)) {
                        memset(&op->peer_addr, 0, sizeof(op->peer_addr));
                        memcpy(&op->peer_addr, rem_sa, (size_t)rem_len);
                        op->has_peer_addr = true;
                    }
                }
                if (!op->has_peer_addr) {
                    socklen_t plen = (socklen_t)sizeof(op->peer_addr);
                    memset(&op->peer_addr, 0, sizeof(op->peer_addr));
                    if (getpeername(op->accept_sock, (struct sockaddr *)&op->peer_addr, &plen) == 0) {
                        op->has_peer_addr = true;
                    }
                }
            }
        } else if (op->op_kind == KEEL_NET_OP_CONNECT) {
            if (setsockopt(s->fd, SOL_SOCKET, SO_UPDATE_CONNECT_CONTEXT, NULL, 0) != 0) {
                op->win_err = (DWORD)WSAGetLastError();
            }
        }
    }

    KeelWaitToken *tok = op->token;
    if (tok) {
        keel_reactor_unlink_waiter(tok);
        if (rt) {
            (void)keel_sched_token_wake(rt, tok, keel_val_unit());
        }
    }
}

static void iocp_drain_nonblocking(KeelReactor *r) {
    if (!r || r->iocp == NULL || r->inflight_count == 0) return;
    OVERLAPPED_ENTRY entries[64];
    ULONG count = 0;
    while (r->inflight_count > 0 &&
           GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, 0, FALSE)) {
        if (count == 0) break;
        for (ULONG i = 0; i < count; i++) {
            iocp_handle_completion(NULL, r, &entries[i]);
        }
    }
}
#endif

/* ============================================================================
 * OS Interest Arm / Disarm
 * ============================================================================ */

static bool reactor_update_interest(KeelReactor *r, uint32_t slot_idx) {
    if (!r || slot_idx == 0 || slot_idx >= r->slot_cap) return false;
    KeelNetSlot *s = &r->slots[slot_idx];
    if (s->kind == KEEL_NET_FREE || s->fd == KEEL_INVALID_SOCK) return false;
    uint8_t want = 0;
    if (s->read_head != NULL) want |= KEEL_NET_EV_READ;
    if (s->write_head != NULL) want |= KEEL_NET_EV_WRITE;
    uint8_t cur = (uint8_t)(s->armed_mask & (KEEL_NET_EV_READ | KEEL_NET_EV_WRITE));
    if (want == cur) return true;

#if defined(KEEL_REACTOR_KQUEUE)
    /* Persistent edge-triggered (EV_CLEAR) lazy registration: register each
       needed filter once on first wait, never EV_DELETE until close. */
    struct kevent changes[2];
    int n = 0;
    uint8_t added = 0;
    if ((want & KEEL_NET_EV_READ) && !(cur & KEEL_NET_EV_READ)) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_READ, EV_ADD | EV_ENABLE | EV_CLEAR, 0, 0,
               (void *)(uintptr_t)slot_idx);
        added |= KEEL_NET_EV_READ;
    }
    if ((want & KEEL_NET_EV_WRITE) && !(cur & KEEL_NET_EV_WRITE)) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_WRITE, EV_ADD | EV_ENABLE | EV_CLEAR, 0, 0,
               (void *)(uintptr_t)slot_idx);
        added |= KEEL_NET_EV_WRITE;
    }
    if (n > 0) {
        struct timespec zero = { 0, 0 };
        if (kevent(r->backend_fd, changes, n, NULL, 0, &zero) < 0) {
            return false;
        }
        s->armed_mask = (uint8_t)(cur | added | KEEL_NET_EV_REGISTERED);
    }
    return true;
#elif defined(KEEL_REACTOR_EPOLL)
    /* Persistent edge-triggered (EPOLLET) lazy registration: register once on
       first wait (EAGAIN/EINPROGRESS), keep registered until close. Safe because
       try_*_now() only returns 0 (parks) on EAGAIN/EWOULDBLOCK/EINPROGRESS, and
       woken tasks always retry try_*_now() before re-parking. */
    if (want == 0 || (s->armed_mask & KEEL_NET_EV_REGISTERED) != 0) {
        return true;
    }
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = (s->kind == KEEL_NET_LISTENER)
                    ? (EPOLLIN | EPOLLRDHUP | EPOLLET)
                    : (EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET);
    ev.data.u32 = slot_idx;
    if (epoll_ctl(r->backend_fd, EPOLL_CTL_ADD, s->fd, &ev) != 0) {
        return false;
    }
    s->armed_mask = (uint8_t)(KEEL_NET_EV_REGISTERED | KEEL_NET_EV_READ |
                              ((s->kind == KEEL_NET_LISTENER) ? 0u : KEEL_NET_EV_WRITE));
    return true;
#else
    s->armed_mask = want;
    return true;
#endif
}

static void reactor_disarm_for_close(KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = &r->slots[slot_idx];
#if defined(KEEL_REACTOR_KQUEUE)
    struct kevent changes[2];
    int n = 0;
    if (s->armed_mask & KEEL_NET_EV_READ) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
    }
    if (s->armed_mask & KEEL_NET_EV_WRITE) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
    }
    if (n > 0) {
        struct timespec zero = { 0, 0 };
        (void)kevent(r->backend_fd, changes, n, NULL, 0, &zero);
    }
#elif defined(KEEL_REACTOR_EPOLL)
    if (s->armed_mask & KEEL_NET_EV_REGISTERED) {
        (void)epoll_ctl(r->backend_fd, EPOLL_CTL_DEL, s->fd, NULL);
    }
#elif defined(KEEL_REACTOR_IOCP)
    KeelIocpOp *op = s->ops_head;
    while (op) {
        KeelIocpOp *next = op->slot_next;
        op->slot_prev = NULL;
        op->slot_next = NULL;
        if (op->in_flight && s->fd != KEEL_INVALID_SOCK) {
            (void)CancelIoEx((HANDLE)s->fd, &op->ov);
        }
        op = next;
    }
    s->ops_head = NULL;
    s->ops_tail = NULL;
    s->iocp_bound = false;
    s->skip_iocp_on_success = false;
#endif
    s->armed_mask = 0;
}

/* ============================================================================
 * Waiter Queue & Timer Min-Heap Management
 * ============================================================================ */

static void net_list_append(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    node->prev = *tail;
    node->next = NULL;
    if (*tail) (*tail)->next = node;
    else *head = node;
    *tail = node;
}

static void net_list_unlink(KeelWaitNode **head, KeelWaitNode **tail, KeelWaitNode *node) {
    if (node->prev) node->prev->next = node->next;
    else *head = node->next;
    if (node->next) node->next->prev = node->prev;
    else *tail = node->prev;
    node->prev = NULL;
    node->next = NULL;
}

static bool timer_less(const KeelWaitToken *a, const KeelWaitToken *b) {
    if (a->timer_deadline_ms != b->timer_deadline_ms) {
        return a->timer_deadline_ms < b->timer_deadline_ms;
    }
    return a->timer_seq < b->timer_seq;
}

static void timer_heap_swap(KeelReactor *r, size_t i, size_t j) {
    KeelWaitToken *tmp = r->timers[i];
    r->timers[i] = r->timers[j];
    r->timers[j] = tmp;
    r->timers[i]->timer_heap_idx = i;
    r->timers[j]->timer_heap_idx = j;
}

static void timer_heap_sift_up(KeelReactor *r, size_t idx) {
    while (idx > 0) {
        size_t parent = (idx - 1) / 2;
        if (timer_less(r->timers[idx], r->timers[parent])) {
            timer_heap_swap(r, idx, parent);
            idx = parent;
        } else {
            break;
        }
    }
}

static void timer_heap_sift_down(KeelReactor *r, size_t idx) {
    for (;;) {
        size_t left = 2 * idx + 1;
        size_t right = left + 1;
        size_t smallest = idx;
        if (left < r->timer_len && timer_less(r->timers[left], r->timers[smallest])) {
            smallest = left;
        }
        if (right < r->timer_len && timer_less(r->timers[right], r->timers[smallest])) {
            smallest = right;
        }
        if (smallest != idx) {
            timer_heap_swap(r, idx, smallest);
            idx = smallest;
        } else {
            break;
        }
    }
}

static bool timer_heap_push(KeelReactor *r, KeelWaitToken *tok) {
    if (r->timer_len >= KEEL_REACTOR_MAX_TIMERS) return false;
    if (r->timer_len == r->timer_cap) {
        size_t new_cap = r->timer_cap ? r->timer_cap * 2 : 16;
        if (new_cap > KEEL_REACTOR_MAX_TIMERS) new_cap = KEEL_REACTOR_MAX_TIMERS;
        if (new_cap <= r->timer_cap || new_cap > SIZE_MAX / sizeof(KeelWaitToken *)) return false;
        KeelWaitToken **nt = (KeelWaitToken **)realloc(r->timers, new_cap * sizeof(KeelWaitToken *));
        if (!nt) return false;
        r->timers = nt;
        r->timer_cap = new_cap;
    }
    size_t idx = r->timer_len++;
    r->timers[idx] = tok;
    tok->timer_heap_idx = idx;
    timer_heap_sift_up(r, idx);
    return true;
}

static void timer_heap_remove(KeelReactor *r, KeelWaitToken *tok) {
    size_t idx = tok->timer_heap_idx;
    if (idx == SIZE_MAX || idx >= r->timer_len || r->timers[idx] != tok) return;
    size_t last = r->timer_len - 1;
    if (idx != last) {
        timer_heap_swap(r, idx, last);
    }
    r->timer_len--;
    tok->timer_heap_idx = SIZE_MAX;
    if (idx < r->timer_len) {
        timer_heap_sift_up(r, idx);
        timer_heap_sift_down(r, idx);
    }
}

void keel_reactor_unlink_waiter(KeelWaitToken *tok) {
    if (!tok || !tok->linked) return;
    tok->linked = false;
    KeelReactor *r = tok->reactor;
    tok->reactor = NULL;
#if defined(KEEL_REACTOR_IOCP)
    KeelIocpOp *iocp_op = (KeelIocpOp *)tok->reactor_op;
    tok->reactor_op = NULL;
    if (iocp_op) {
        if (iocp_op->token == tok) iocp_op->token = NULL;
        if (r && iocp_op->in_flight) {
            iocp_cancel_op(r, iocp_op);
        }
    }
#else
    tok->reactor_op = NULL;
#endif
    if (!r) {
        if (tok->node) {
            free(tok->node);
            tok->node = NULL;
        }
        tok->timer_heap_idx = SIZE_MAX;
        return;
    }
    if (tok->kind == KEEL_WAIT_TIMER) {
        timer_heap_remove(r, tok);
    } else if ((tok->kind == KEEL_WAIT_NET_READ || tok->kind == KEEL_WAIT_NET_WRITE) &&
               tok->node != NULL) {
        uint32_t sidx = tok->reactor_slot;
        if (sidx > 0 && sidx < r->slot_cap) {
            KeelNetSlot *s = &r->slots[sidx];
            if (tok->kind == KEEL_WAIT_NET_READ) {
                net_list_unlink(&s->read_head, &s->read_tail, tok->node);
            } else {
                net_list_unlink(&s->write_head, &s->write_tail, tok->node);
            }
#if !defined(KEEL_REACTOR_EPOLL) && !defined(KEEL_REACTOR_KQUEUE)
            reactor_update_interest(r, sidx);
#endif
        }
        free(tok->node);
        tok->node = NULL;
    }
    if (r->active_waiters > 0) r->active_waiters--;
}

static void wake_slot_waiters(KeelRt *rt, KeelNetSlot *s, bool wake_read, bool wake_write) {
    if (wake_read) {
        while (s->read_head) {
            KeelWaitToken *tok = s->read_head->token;
            keel_reactor_unlink_waiter(tok);
            if (tok) (void)keel_sched_token_wake(rt, tok, keel_val_unit());
        }
    }
    if (wake_write) {
        while (s->write_head) {
            KeelWaitToken *tok = s->write_head->token;
            keel_reactor_unlink_waiter(tok);
            if (tok) (void)keel_sched_token_wake(rt, tok, keel_val_unit());
        }
    }
}

static void close_slot_and_wake(KeelRt *rt, KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = &r->slots[slot_idx];
    if (s->kind == KEEL_NET_FREE) return;
    reactor_disarm_for_close(r, slot_idx);
    if (s->fd != KEEL_INVALID_SOCK) {
        keel_sock_close(s->fd);
        s->fd = KEEL_INVALID_SOCK;
    }
    s->kind = KEEL_NET_FREE;
    if (r->active_slots > 0) r->active_slots--;
    s->gen = next_gen(s->gen);
    wake_slot_waiters(rt, s, true, true);
}

void keel_reactor_reset_call_state(KeelRt *rt) {
    if (!rt || !rt->reactor) return;
    KeelReactor *r = rt->reactor;
    /* Unlink all remaining timers/waiters without waking torn-down tasks, and
       close transient KEEL_NET_CONNECTING sockets directly. */
    while (r->timer_len > 0) {
        KeelWaitToken *tok = r->timers[0];
        keel_reactor_unlink_waiter(tok);
    }
    for (size_t i = 1; i < r->slot_cap; i++) {
        KeelNetSlot *s = &r->slots[i];
        while (s->read_head) keel_reactor_unlink_waiter(s->read_head->token);
        while (s->write_head) keel_reactor_unlink_waiter(s->write_head->token);
        if (s->kind == KEEL_NET_CONNECTING) {
            reactor_disarm_for_close(r, (uint32_t)i);
            if (s->fd != KEEL_INVALID_SOCK) {
                keel_sock_close(s->fd);
                s->fd = KEEL_INVALID_SOCK;
            }
            s->kind = KEEL_NET_FREE;
            if (r->active_slots > 0) r->active_slots--;
            s->gen = next_gen(s->gen);
        } else if (s->kind != KEEL_NET_FREE) {
            (void)reactor_update_interest(r, (uint32_t)i);
        }
    }
#if defined(KEEL_REACTOR_IOCP)
    /* Orphan all ops belonging to torn-down call frames; cancel any still in flight
       and immediately free completed ops whose frames were freed without step_cont. */
    KeelIocpOp *op = r->all_ops_head;
    while (op) {
        KeelIocpOp *next = op->all_next;
        op->token = NULL;
        op->orphaned = true;
        if (op->in_flight) {
            iocp_cancel_op(r, op);
        } else {
            iocp_op_free(r, op);
        }
        op = next;
    }
    iocp_drain_nonblocking(r);
#endif
}

void keel_reactor_destroy(KeelRt *rt) {
    if (!rt || !rt->reactor) return;
    KeelReactor *r = rt->reactor;
    rt->reactor = NULL;
    while (r->timer_len > 0) {
        KeelWaitToken *tok = r->timers[0];
        tok->linked = false;
        tok->reactor = NULL;
        tok->reactor_op = NULL;
        tok->timer_heap_idx = SIZE_MAX;
        r->timers[0] = r->timers[--r->timer_len];
        if (r->timer_len > 0) r->timers[0]->timer_heap_idx = 0;
    }
    for (size_t i = 1; i < r->slot_cap; i++) {
        KeelNetSlot *s = &r->slots[i];
        while (s->read_head) {
            KeelWaitNode *n = s->read_head;
            s->read_head = n->next;
            if (n->token) {
                n->token->linked = false;
                n->token->reactor = NULL;
                n->token->reactor_op = NULL;
                n->token->node = NULL;
            }
            free(n);
        }
        while (s->write_head) {
            KeelWaitNode *n = s->write_head;
            s->write_head = n->next;
            if (n->token) {
                n->token->linked = false;
                n->token->reactor = NULL;
                n->token->reactor_op = NULL;
                n->token->node = NULL;
            }
            free(n);
        }
#if defined(KEEL_REACTOR_IOCP)
        reactor_disarm_for_close(r, (uint32_t)i);
#endif
        if (s->fd != KEEL_INVALID_SOCK) {
            keel_sock_close(s->fd);
            s->fd = KEEL_INVALID_SOCK;
        }
        s->kind = KEEL_NET_FREE;
        s->gen = next_gen(s->gen);
    }
#if defined(KEEL_REACTOR_KQUEUE) || defined(KEEL_REACTOR_EPOLL)
    if (r->backend_fd >= 0) close(r->backend_fd);
#elif defined(KEEL_REACTOR_IOCP)
    KeelIocpOp *op = r->all_ops_head;
    while (op) {
        KeelIocpOp *next = op->all_next;
        op->token = NULL;
        op->orphaned = true;
        if (op->in_flight) {
            iocp_cancel_op(r, op);
        } else {
            iocp_op_free(r, op);
        }
        op = next;
    }
    /* All sockets have been CancelIoEx'd and closed above; drain EVERY in-flight
       overlapped completion before CloseHandle(r->iocp), WSACleanup(), or free(r)
       so the Windows kernel never writes into freed OVERLAPPED memory. */
    while (r->iocp != NULL && r->inflight_count > 0) {
        OVERLAPPED_ENTRY entries[64];
        ULONG count = 0;
        BOOL ok = GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, 1000, FALSE);
        if (ok) {
            for (ULONG i = 0; i < count; i++) {
                iocp_handle_completion(NULL, r, &entries[i]);
            }
        } else {
            DWORD err = GetLastError();
            if (err == WAIT_TIMEOUT) {
                for (KeelIocpOp *rem = r->all_ops_head; rem; rem = rem->all_next) {
                    if (rem->in_flight) iocp_cancel_op(r, rem);
                }
                continue;
            }
            break;
        }
    }
    while (r->free_ops_head != NULL) {
        KeelIocpOp *fop = r->free_ops_head;
        r->free_ops_head = fop->all_next;
        free(fop);
    }
    r->free_ops_count = 0;
    if (r->sleep_timer) CloseHandle(r->sleep_timer);
    if (r->iocp != NULL) {
        CloseHandle(r->iocp);
        r->iocp = NULL;
    }
    if (r->wsa_started) WSACleanup();
#endif
    free(r->slots);
    free(r->timers);
    free(r);
}

bool keel_reactor_has_waiters(const KeelRt *rt) {
    return rt && rt->reactor && rt->reactor->active_waiters > 0;
}

static bool expire_due_timers(KeelRt *rt, KeelReactor *r) {
    uint64_t now = monotonic_ms(r);
    bool fired = false;
    while (r->timer_len > 0 && r->timers[0]->timer_deadline_ms <= now) {
        KeelWaitToken *tok = r->timers[0];
        keel_reactor_unlink_waiter(tok);
        if (keel_sched_token_wake(rt, tok, keel_val_unit())) {
            fired = true;
        }
    }
    return fired;
}

void keel_reactor_poll(KeelRt *rt, int timeout_ms) {
    if (!rt || !rt->reactor) return;
    KeelReactor *r = rt->reactor;
    bool fired = expire_due_timers(rt, r);

    int eff = timeout_ms;
    if (timeout_ms == 0 || fired || rt->ready_len > 0) {
        eff = 0;
    } else if (r->timer_len > 0) {
        uint64_t now = monotonic_ms(r);
        uint64_t dl = r->timers[0]->timer_deadline_ms;
        uint64_t delta = (dl <= now) ? 0ULL : (dl - now);
        int clamped = (delta > (uint64_t)INT_MAX) ? INT_MAX : (int)delta;
        if (eff < 0 || clamped < eff) eff = clamped;
    }

#if defined(KEEL_REACTOR_KQUEUE)
    struct kevent events[64];
    struct timespec ts;
    struct timespec *ts_ptr = NULL;
    if (eff >= 0) {
        ts.tv_sec = eff / 1000;
        ts.tv_nsec = (long)(eff % 1000) * 1000000L;
        ts_ptr = &ts;
    }
    int n = kevent(r->backend_fd, NULL, 0, events, 64, ts_ptr);
    if (n > 0) {
        for (int i = 0; i < n; i++) {
            uint32_t sidx = (uint32_t)(uintptr_t)events[i].udata;
            if (sidx == 0 || sidx >= r->slot_cap) continue;
            KeelNetSlot *s = &r->slots[sidx];
            if (s->kind == KEEL_NET_FREE) continue;
            bool is_err = (events[i].flags & (EV_EOF | EV_ERROR)) != 0;
            bool wr_read = (events[i].filter == EVFILT_READ) || is_err;
            bool wr_write = (events[i].filter == EVFILT_WRITE) || is_err;
            wake_slot_waiters(rt, s, wr_read, wr_write);
        }
    }
#elif defined(KEEL_REACTOR_EPOLL)
    struct epoll_event events[64];
    int n = epoll_wait(r->backend_fd, events, 64, eff);
    if (n > 0) {
        for (int i = 0; i < n; i++) {
            uint32_t sidx = events[i].data.u32;
            if (sidx == 0 || sidx >= r->slot_cap) continue;
            KeelNetSlot *s = &r->slots[sidx];
            if (s->kind == KEEL_NET_FREE) continue;
            uint32_t ev = events[i].events;
            bool wr_read = (ev & (EPOLLIN | EPOLLRDHUP | EPOLLERR | EPOLLHUP)) != 0;
            bool wr_write = (ev & (EPOLLOUT | EPOLLERR | EPOLLHUP)) != 0;
            wake_slot_waiters(rt, s, wr_read, wr_write);
        }
    }
#elif defined(KEEL_REACTOR_IOCP)
    if (r->inflight_count > 0) {
        DWORD wait_ms = (eff < 0) ? INFINITE : (DWORD)eff;
        OVERLAPPED_ENTRY entries[64];
        ULONG count = 0;
        if (GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, wait_ms, FALSE)) {
            for (ULONG i = 0; i < count; i++) {
                iocp_handle_completion(rt, r, &entries[i]);
            }
        }
    } else if (eff > 0) {
        win_sleep_hires_ms(r, (DWORD)eff);
    }
#else
    size_t poll_count = 0;
    for (size_t i = 1; i < r->slot_cap; i++) {
        KeelNetSlot *s = &r->slots[i];
        if (s->kind != KEEL_NET_FREE && s->fd != KEEL_INVALID_SOCK &&
            (s->read_head != NULL || s->write_head != NULL)) {
            poll_count++;
        }
    }
    if (poll_count > 0) {
        struct pollfd stack_pfds[64];
        uint32_t stack_pidx[64];
        struct pollfd *pfds = stack_pfds;
        uint32_t *pidx = stack_pidx;
        size_t use_count = poll_count;
        if (poll_count > 64) {
            struct pollfd *hp = (struct pollfd *)calloc(poll_count, sizeof(struct pollfd));
            uint32_t *hi = (uint32_t *)calloc(poll_count, sizeof(uint32_t));
            if (hp && hi) {
                pfds = hp;
                pidx = hi;
            } else {
                free(hp);
                free(hi);
                use_count = 64;
            }
        }
        size_t k = 0;
        for (size_t i = 1; i < r->slot_cap && k < use_count; i++) {
            KeelNetSlot *s = &r->slots[i];
            if (s->kind == KEEL_NET_FREE || s->fd == KEEL_INVALID_SOCK) continue;
            if (s->read_head == NULL && s->write_head == NULL) continue;
            pfds[k].fd = s->fd;
            pfds[k].events = 0;
            if (s->read_head != NULL) pfds[k].events |= POLLIN;
            if (s->write_head != NULL) pfds[k].events |= POLLOUT;
            pidx[k] = (uint32_t)i;
            k++;
        }
        int pr = poll(pfds, (nfds_t)k, eff);
        if (pr > 0) {
            for (size_t i = 0; i < k; i++) {
                short rev = pfds[i].revents;
                if (rev == 0) continue;
                KeelNetSlot *s = &r->slots[pidx[i]];
                bool is_err = (rev & (POLLERR | POLLHUP | POLLNVAL)) != 0;
                wake_slot_waiters(rt, s, ((rev & POLLIN) != 0) || is_err,
                                  ((rev & POLLOUT) != 0) || is_err);
            }
        }
        if (pfds != stack_pfds) free(pfds);
        if (pidx != stack_pidx) free(pidx);
    } else if (eff > 0) {
        struct timespec req = { eff / 1000, (long)(eff % 1000) * 1000000L };
        (void)nanosleep(&req, NULL);
    }
#endif
    (void)expire_due_timers(rt, r);
}

/* ============================================================================
 * Address & Result Helpers
 * ============================================================================ */

static bool parse_sockaddr(const KeelObjString *host_obj, int64_t port, bool allow_zero,
                           struct sockaddr_storage *out_ss, socklen_t *out_len, int *out_family) {
    if (!host_obj || host_obj->len == 0 || memchr(host_obj->data, '\0', host_obj->len) != NULL) {
        return false;
    }
    if (port < (allow_zero ? 0 : 1) || port > 65535) return false;
    const char *host = host_obj->data;
    if (strcmp(host, "localhost") == 0) host = "127.0.0.1";

    memset(out_ss, 0, sizeof(*out_ss));
    struct sockaddr_in *sin4 = (struct sockaddr_in *)out_ss;
    if (inet_pton(AF_INET, host, &sin4->sin_addr) == 1) {
        sin4->sin_family = AF_INET;
        sin4->sin_port = htons((uint16_t)port);
        *out_len = (socklen_t)sizeof(struct sockaddr_in);
        *out_family = AF_INET;
        return true;
    }
    struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)out_ss;
    if (inet_pton(AF_INET6, host, &sin6->sin6_addr) == 1) {
        sin6->sin6_family = AF_INET6;
        sin6->sin6_port = htons((uint16_t)port);
        *out_len = (socklen_t)sizeof(struct sockaddr_in6);
        *out_family = AF_INET6;
        return true;
    }
    return false;
}

static bool format_sockaddr(const struct sockaddr_storage *ss, char *ip_buf, size_t ip_cap, int64_t *out_port) {
    if (ss->ss_family == AF_INET) {
        const struct sockaddr_in *sin4 = (const struct sockaddr_in *)ss;
        if (!inet_ntop(AF_INET, &sin4->sin_addr, ip_buf, (socklen_t)ip_cap)) return false;
        *out_port = (int64_t)ntohs(sin4->sin_port);
        return true;
    }
    if (ss->ss_family == AF_INET6) {
        const struct sockaddr_in6 *sin6 = (const struct sockaddr_in6 *)ss;
        if (!inet_ntop(AF_INET6, &sin6->sin6_addr, ip_buf, (socklen_t)ip_cap)) return false;
        *out_port = (int64_t)ntohs(sin6->sin6_port);
        return true;
    }
    return false;
}

static KeelVal make_result_err(KeelRt *rt, const char *err_tag) {
    size_t mark = rt->temp_root_count;
    KeelObjString *es = keel_alloc_string(rt, err_tag, strlen(err_tag));
    size_t re = keel_gc_root_push(rt, keel_val_obj(&es->hdr));
    KeelObjVariant *v = keel_alloc_variant1(rt, "Result", "Err", re);
    keel_gc_root_pop(rt, mark);
    return keel_val_obj(&v->hdr);
}

static KeelVal make_result_ok_rooted(KeelRt *rt, size_t val_root) {
    KeelObjVariant *v = keel_alloc_variant1(rt, "Result", "Ok", val_root);
    return keel_val_obj(&v->hdr);
}

static KeelVal make_result_ok_val(KeelRt *rt, KeelVal val) {
    size_t mark = rt->temp_root_count;
    size_t rv = keel_gc_root_push(rt, val);
    KeelVal res = make_result_ok_rooted(rt, rv);
    keel_gc_root_pop(rt, mark);
    return res;
}

static KeelObjTuple *alloc_net_tuple_rooted(KeelRt *rt, const size_t *item_roots, size_t n) {
    size_t sz = keel_flex_alloc_size(sizeof(KeelObjTuple), offsetof(KeelObjTuple, items),
                                     n, sizeof(KeelVal), 0);
    KeelObjTuple *t = (KeelObjTuple *)keel_gc_alloc_young(rt, KEEL_OBJ_TUPLE, sz);
    t->len = n;
    for (size_t i = 0; i < n; i++) {
        KeelVal v = rt->temp_roots[item_roots[i]];
        t->items[i] = v;
        keel_gc_write_barrier(rt, &t->hdr, v);
    }
    return t;
}

/* ============================================================================
 * Parking Helpers
 * ============================================================================ */

#if defined(KEEL_REACTOR_IOCP)
static bool park_on_iocp_op(KeelRt *rt, KeelReactor *r, uint32_t slot_idx,
                            bool for_write, KeelIocpOp *op) {
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS) return false;
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) {
        if (tok) { tok->refs = 1; keel_token_release(tok); }
        keel_wait_node_free(node);
        return false;
    }
    tok->kind = for_write ? KEEL_WAIT_NET_WRITE : KEEL_WAIT_NET_READ;
    keel_atomic_store_u32(&tok->refs, 1u);
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->reactor_slot = slot_idx;
    tok->timer_heap_idx = SIZE_MAX;
    tok->node = node;
    tok->reactor_op = op;
    node->token = tok;
    op->token = tok;

    KeelNetSlot *s = &r->slots[slot_idx];
    if (for_write) net_list_append(&s->write_head, &s->write_tail, node);
    else net_list_append(&s->read_head, &s->read_tail, node);
    r->active_waiters++;
    keel_sched_park_token(rt, task, tok);
    return true;
}
#else
static bool park_on_slot(KeelRt *rt, KeelReactor *r, uint32_t slot_idx, bool for_write) {
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS) return false;
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) {
        if (tok) { tok->refs = 1; keel_token_release(tok); }
        keel_wait_node_free(node);
        return false;
    }
    tok->kind = for_write ? KEEL_WAIT_NET_WRITE : KEEL_WAIT_NET_READ;
    keel_atomic_store_u32(&tok->refs, 1u);
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->reactor_slot = slot_idx;
    tok->timer_heap_idx = SIZE_MAX;
    tok->node = node;
    node->token = tok;

    KeelNetSlot *s = &r->slots[slot_idx];
    if (for_write) net_list_append(&s->write_head, &s->write_tail, node);
    else net_list_append(&s->read_head, &s->read_tail, node);
    r->active_waiters++;
    if (!reactor_update_interest(r, slot_idx)) {
        keel_reactor_unlink_waiter(tok);
        keel_token_release(tok);
        return false;
    }
    keel_sched_park_token(rt, task, tok);
    return true;
}
#endif

static bool park_on_timer(KeelRt *rt, KeelReactor *r, uint64_t deadline_ms) {
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS || r->timer_len >= KEEL_REACTOR_MAX_TIMERS) {
        return false;
    }
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) return false;
    tok->kind = KEEL_WAIT_TIMER;
    keel_atomic_store_u32(&tok->refs, 1u);
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 1u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->timer_deadline_ms = deadline_ms;
    tok->timer_seq = r->next_timer_seq++;
    tok->timer_heap_idx = SIZE_MAX;

    if (!timer_heap_push(r, tok)) {
        keel_token_release(tok);
        return false;
    }
    r->active_waiters++;
    keel_sched_park_token(rt, task, tok);
    return true;
}

#if defined(KEEL_REACTOR_IOCP)
/* ============================================================================
 * Windows IOCP Overlapped Submissions (All Buffers C-Heap/Inline Owned)
 * Return value for submit helpers:
 *   true  = pending on IOCP (*out_op and *out_slot populated; caller must park)
 *   false = completed synchronously (success or error; *out_done_res populated)
 * ============================================================================ */

static KeelVal iocp_finish_accepted_sock(KeelRt *rt, KeelReactor *r, keel_sock_t cfd,
                                         bool has_peer, const struct sockaddr_storage *peer) {
    uint32_t csidx = 0;
    int64_t cid = alloc_slot(r, KEEL_NET_STREAM, cfd, &csidx);
    if (cid == 0) {
        keel_sock_close(cfd);
        return make_result_err(rt, "io error");
    }
    r->slots[csidx].family = (has_peer && peer->ss_family == AF_INET6) ? AF_INET6 : AF_INET;
    if (!iocp_bind_slot(r, csidx)) {
        close_slot_and_wake(rt, r, csidx);
        return make_result_err(rt, "io error");
    }
    char ip_buf[INET6_ADDRSTRLEN];
    int64_t peer_port = 0;
    if (!has_peer || !format_sockaddr(peer, ip_buf, sizeof(ip_buf), &peer_port)) {
        ip_buf[0] = '\0';
        peer_port = 0;
    }
    size_t mark = rt->temp_root_count;
    size_t r_id = keel_gc_root_push(rt, keel_val_int(cid));
    KeelObjString *ip_s = keel_alloc_string(rt, ip_buf, strlen(ip_buf));
    size_t r_ip = keel_gc_root_push(rt, keel_val_obj(&ip_s->hdr));
    size_t r_pt = keel_gc_root_push(rt, keel_val_int(peer_port));
    size_t tup_roots[3] = { r_id, r_ip, r_pt };
    KeelObjTuple *tup = alloc_net_tuple_rooted(rt, tup_roots, 3);
    size_t r_tup = keel_gc_root_push(rt, keel_val_obj(&tup->hdr));
    KeelVal out = make_result_ok_rooted(rt, r_tup);
    keel_gc_root_pop(rt, mark);
    return out;
}

static bool iocp_submit_accept(KeelRt *rt, KeelReactor *r, int64_t handle_id,
                               KeelVal *out_done_res, KeelIocpOp **out_op, uint32_t *out_slot) {
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    if (!iocp_bind_slot(r, sidx) || !iocp_ensure_accept_fns(r, s->fd, s->family)) {
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_sock_t cfd = iocp_create_socket(s->family);
    if (cfd == KEEL_INVALID_SOCK) {
        *out_done_res = make_result_err(rt, map_sock_error(keel_sock_errno()));
        return false;
    }
    KeelIocpOp *op = iocp_op_alloc(r, sidx, s->gen, KEEL_NET_OP_ACCEPT);
    if (!op) {
        keel_sock_close(cfd);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    op->accept_sock = cfd;
    if (!iocp_op_alloc_buf(r, op, (size_t)(2u * KEEL_IOCP_ADDR_STRIDE), true)) {
        iocp_op_free(r, op);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }

    int fam_idx = (s->family == AF_INET6) ? 1 : 0;
    DWORD bytes_xfer = 0;
    BOOL ok = r->fn_acceptex[fam_idx](
        s->fd, op->accept_sock, op->buf, 0,
        KEEL_IOCP_ADDR_STRIDE, KEEL_IOCP_ADDR_STRIDE,
        &bytes_xfer, &op->ov);
    if (ok && s->skip_iocp_on_success) {
        /* Synchronous completion with FILE_SKIP_COMPLETION_PORT_ON_SUCCESS: no IOCP packet. */
        if (setsockopt(op->accept_sock, SOL_SOCKET, SO_UPDATE_ACCEPT_CONTEXT,
                       (const char *)&s->fd, (int)sizeof(s->fd)) != 0) {
            int e = WSAGetLastError();
            iocp_op_free(r, op);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
        bool has_peer = false;
        struct sockaddr_storage peer;
        memset(&peer, 0, sizeof(peer));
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
        keel_sock_t accepted = op->accept_sock;
        op->accept_sock = KEEL_INVALID_SOCK;
        iocp_op_free(r, op);
        if (!has_peer) {
            socklen_t plen = (socklen_t)sizeof(peer);
            if (getpeername(accepted, (struct sockaddr *)&peer, &plen) == 0) {
                has_peer = true;
            }
        }
        *out_done_res = iocp_finish_accepted_sock(rt, r, accepted, has_peer, &peer);
        return false;
    }
    if (!ok) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free(r, op);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append(s, op);
    *out_op = op;
    *out_slot = sidx;
    return true;
}

static bool iocp_submit_connect(KeelRt *rt, KeelReactor *r,
                                const struct sockaddr_storage *ss, socklen_t slen, int family,
                                KeelVal *out_done_res, int64_t *out_hid,
                                KeelIocpOp **out_op, uint32_t *out_slot) {
    keel_sock_t fd = iocp_create_socket(family);
    if (fd == KEEL_INVALID_SOCK) {
        *out_done_res = make_result_err(rt, map_sock_error(keel_sock_errno()));
        return false;
    }
    /* ConnectEx requires the socket to be bound to a wildcard local address first. */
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
        *out_done_res = make_result_err(rt, map_sock_error(e));
        return false;
    }
    uint32_t sidx = 0;
    int64_t hid = alloc_slot(r, KEEL_NET_CONNECTING, fd, &sidx);
    if (hid == 0) {
        keel_sock_close(fd);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    KeelNetSlot *s = &r->slots[sidx];
    s->family = family;
    if (!iocp_bind_slot(r, sidx) || !iocp_ensure_connect_fn(r, fd, family)) {
        close_slot_and_wake(rt, r, sidx);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }

    KeelIocpOp *op = iocp_op_alloc(r, sidx, s->gen, KEEL_NET_OP_CONNECT);
    if (!op) {
        close_slot_and_wake(rt, r, sidx);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }

    int fam_idx = (family == AF_INET6) ? 1 : 0;
    DWORD bytes_xfer = 0;
    BOOL ok = r->fn_connectex[fam_idx](
        fd, (const struct sockaddr *)ss, (int)slen, NULL, 0, &bytes_xfer, &op->ov);
    if (ok && s->skip_iocp_on_success) {
        iocp_op_free(r, op);
        if (setsockopt(fd, SOL_SOCKET, SO_UPDATE_CONNECT_CONTEXT, NULL, 0) != 0) {
            int e = WSAGetLastError();
            close_slot_and_wake(rt, r, sidx);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
        s->kind = KEEL_NET_STREAM;
        *out_done_res = make_result_ok_val(rt, keel_val_int(hid));
        return false;
    }
    if (!ok) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free(r, op);
            close_slot_and_wake(rt, r, sidx);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append(s, op);
    *out_hid = hid;
    *out_op = op;
    *out_slot = sidx;
    return true;
}

static bool iocp_submit_read(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                             KeelVal *out_done_res, KeelIocpOp **out_op, uint32_t *out_slot) {
    if (max_bytes <= 0) {
        *out_done_res = make_result_err(rt, "invalid argument");
        return false;
    }
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    if (!iocp_bind_slot(r, sidx)) {
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    size_t cap = ((uint64_t)max_bytes > KEEL_NET_MAX_READ_BYTES)
                     ? KEEL_NET_MAX_READ_BYTES
                     : (size_t)max_bytes;
    KeelIocpOp *op = iocp_op_alloc(r, sidx, s->gen, KEEL_NET_OP_READ);
    if (!op) {
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    if (!iocp_op_alloc_buf(r, op, cap, false)) {
        iocp_op_free(r, op);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    op->wsabuf.buf = (CHAR *)op->buf;
    op->wsabuf.len = (ULONG)cap;
    op->flags = 0;

    DWORD bytes_xfer = 0;
    int rc = WSARecv(s->fd, &op->wsabuf, 1, &bytes_xfer, &op->flags, &op->ov, NULL);
    if (rc == 0 && s->skip_iocp_on_success) {
        size_t mark = rt->temp_root_count;
        KeelObjBytes *bs = keel_alloc_bytes_copy(rt, op->buf, (size_t)bytes_xfer);
        iocp_op_free(r, op);
        size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
        *out_done_res = make_result_ok_rooted(rt, r_bs);
        keel_gc_root_pop(rt, mark);
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free(r, op);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append(s, op);
    *out_op = op;
    *out_slot = sidx;
    return true;
}

static bool iocp_submit_write(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                              KeelVal *out_done_res, KeelIocpOp **out_op, uint32_t *out_slot) {
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_done_res = make_result_err(rt, "invalid argument");
        return false;
    }
    if (bs->len == 0) {
        *out_done_res = make_result_ok_val(rt, keel_val_int(0));
        return false;
    }
    if (!iocp_bind_slot(r, sidx)) {
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    size_t to_send = (bs->len > KEEL_NET_MAX_WRITE_BYTES) ? KEEL_NET_MAX_WRITE_BYTES : bs->len;
    const uint8_t *src = bs->buf ? (bs->buf->data + bs->start) : (const uint8_t *)"";

    /* Copy out of GC nursery/heap into op inline/C-heap buffer before posting overlapped WSASend. */
    KeelIocpOp *op = iocp_op_alloc(r, sidx, s->gen, KEEL_NET_OP_WRITE);
    if (!op) {
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    if (!iocp_op_alloc_buf(r, op, to_send, false)) {
        iocp_op_free(r, op);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    memcpy(op->buf, src, to_send);
    op->wsabuf.buf = (CHAR *)op->buf;
    op->wsabuf.len = (ULONG)to_send;

    DWORD bytes_xfer = 0;
    int rc = WSASend(s->fd, &op->wsabuf, 1, &bytes_xfer, 0, &op->ov, NULL);
    if (rc == 0 && s->skip_iocp_on_success) {
        iocp_op_free(r, op);
        *out_done_res = make_result_ok_val(rt, keel_val_int((int64_t)bytes_xfer));
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free(r, op);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append(s, op);
    *out_op = op;
    *out_slot = sidx;
    return true;
}
#else
/* ============================================================================
 * Non-Blocking Operation Attempts (Shared by Initial Call & Continuation Resume)
 * Returns: 1 = completed (out_res filled), 0 = would block (caller must park)
 * ============================================================================ */

static int try_accept_now(KeelRt *rt, KeelReactor *r, int64_t handle_id,
                          uint32_t *out_slot, KeelVal *out_res) {
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        *out_res = make_result_err(rt, "invalid handle");
        return 1;
    }
    struct sockaddr_storage peer;
    socklen_t peer_len = (socklen_t)sizeof(peer);
    keel_sock_t cfd = KEEL_INVALID_SOCK;
    for (;;) {
        peer_len = (socklen_t)sizeof(peer);
        cfd = accept(s->fd, (struct sockaddr *)&peer, &peer_len);
        if (cfd != KEEL_INVALID_SOCK) break;
        int e = keel_sock_errno();
        if (e == EINTR) continue;
        if (is_wouldblock_err(e)) {
            if (out_slot) *out_slot = sidx;
            return 0;
        }
        *out_res = make_result_err(rt, map_sock_error(e));
        return 1;
    }
    if (!set_socket_nonblock_cloexec(cfd)) {
        keel_sock_close(cfd);
        *out_res = make_result_err(rt, "io error");
        return 1;
    }
    int64_t cid = alloc_slot(r, KEEL_NET_STREAM, cfd, NULL);
    if (cid == 0) {
        keel_sock_close(cfd);
        *out_res = make_result_err(rt, "io error");
        return 1;
    }
    char ip_buf[INET6_ADDRSTRLEN];
    int64_t peer_port = 0;
    if (!format_sockaddr(&peer, ip_buf, sizeof(ip_buf), &peer_port)) {
        ip_buf[0] = '\0';
        peer_port = 0;
    }
    size_t mark = rt->temp_root_count;
    size_t r_id = keel_gc_root_push(rt, keel_val_int(cid));
    KeelObjString *ip_s = keel_alloc_string(rt, ip_buf, strlen(ip_buf));
    size_t r_ip = keel_gc_root_push(rt, keel_val_obj(&ip_s->hdr));
    size_t r_pt = keel_gc_root_push(rt, keel_val_int(peer_port));
    size_t tup_roots[3] = { r_id, r_ip, r_pt };
    KeelObjTuple *tup = alloc_net_tuple_rooted(rt, tup_roots, 3);
    size_t r_tup = keel_gc_root_push(rt, keel_val_obj(&tup->hdr));
    *out_res = make_result_ok_rooted(rt, r_tup);
    keel_gc_root_pop(rt, mark);
    return 1;
}

static int try_read_now(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                        uint32_t *out_slot, KeelVal *out_res) {
    if (max_bytes <= 0) {
        *out_res = make_result_err(rt, "invalid argument");
        return 1;
    }
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        *out_res = make_result_err(rt, "invalid handle");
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

    ssize_t n;
    do {
        n = recv(s->fd, buf, cap, 0);
    } while (n < 0 && errno == EINTR);
    if (n < 0) {
        int e = keel_sock_errno();
        if (buf != stack_buf) free(buf);
        if (is_wouldblock_err(e)) {
            if (out_slot) *out_slot = sidx;
            return 0;
        }
        *out_res = make_result_err(rt, map_sock_error(e));
        return 1;
    }
    size_t mark = rt->temp_root_count;
    KeelObjBytes *bs = keel_alloc_bytes_copy(rt, buf, (size_t)n);
    if (buf != stack_buf) free(buf);
    size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
    *out_res = make_result_ok_rooted(rt, r_bs);
    keel_gc_root_pop(rt, mark);
    return 1;
}

static int try_write_now(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                         uint32_t *out_slot, KeelVal *out_res) {
    const char *err_tag = NULL;
    uint32_t sidx = 0;
    KeelNetSlot *s = lookup_slot(r, handle_id, &sidx, &err_tag);
    if (!s) {
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        *out_res = make_result_err(rt, "invalid handle");
        return 1;
    }
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_res = make_result_err(rt, "invalid argument");
        return 1;
    }
    if (bs->len == 0) {
        *out_res = make_result_ok_val(rt, keel_val_int(0));
        return 1;
    }
    const uint8_t *ptr = bs->buf ? (bs->buf->data + bs->start) : (const uint8_t *)"";
    size_t len = bs->len;
#if defined(MSG_NOSIGNAL)
    ssize_t n;
    do {
        n = send(s->fd, ptr, len, MSG_NOSIGNAL);
    } while (n < 0 && errno == EINTR);
#else
    ssize_t n;
    do {
        n = send(s->fd, ptr, len, 0);
    } while (n < 0 && errno == EINTR);
#endif
    if (n < 0) {
        int e = keel_sock_errno();
        if (is_wouldblock_err(e)) {
            if (out_slot) *out_slot = sidx;
            return 0;
        }
        *out_res = make_result_err(rt, map_sock_error(e));
        return 1;
    }
    *out_res = make_result_ok_val(rt, keel_val_int((int64_t)n));
    return 1;
}
#endif

/* ============================================================================
 * Continuation Stepping & Cancellation Cleanup
 * ============================================================================ */

int32_t keel_reactor_step_cont(KeelRt *rt, KeelFrame *f) {
    KeelReactor *r = ensure_reactor(rt);
    if (!r) {
        f->hdr.result = make_result_err(rt, "io error");
        return KEEL_STEP_DONE;
    }
    KeelNetOpKind op = (KeelNetOpKind)f->cont_aux0;
    if (op == KEEL_NET_OP_SLEEP) {
        uint64_t dl = (uint64_t)f->cont_i64;
        if (monotonic_ms(r) >= dl) {
            f->hdr.result = make_result_ok_val(rt, keel_val_unit());
            return KEEL_STEP_DONE;
        }
        if (!park_on_timer(rt, r, dl)) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        return KEEL_STEP_SUSPENDED;
    }
    if (op == KEEL_NET_OP_CONNECT) {
        int64_t hid = f->hdr.slots[0].payload;
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        if (!iop) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        if (iop->in_flight) {
            iop->orphaned = true;
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        DWORD win_err = iop->win_err;
        iocp_op_free(r, iop);
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(r, hid, &sidx, &err_tag);
        if (!s) {
            f->hdr.result = make_result_err(rt, err_tag);
            return KEEL_STEP_DONE;
        }
        if (s->kind != KEEL_NET_CONNECTING) {
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (win_err != 0) {
            close_slot_and_wake(rt, r, sidx);
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        s->kind = KEEL_NET_STREAM;
        f->hdr.result = make_result_ok_val(rt, keel_val_int(hid));
        return KEEL_STEP_DONE;
#else
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(r, hid, &sidx, &err_tag);
        if (!s) {
            f->hdr.result = make_result_err(rt, err_tag);
            return KEEL_STEP_DONE;
        }
        if (s->kind != KEEL_NET_CONNECTING) {
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        int so_err = 0;
        socklen_t optlen = (socklen_t)sizeof(so_err);
        if (getsockopt(s->fd, SOL_SOCKET, SO_ERROR, (char *)&so_err, &optlen) != 0) {
            int e = keel_sock_errno();
            close_slot_and_wake(rt, r, sidx);
            f->hdr.result = make_result_err(rt, map_sock_error(e));
            return KEEL_STEP_DONE;
        }
        if (so_err != 0) {
            close_slot_and_wake(rt, r, sidx);
            f->hdr.result = make_result_err(rt, map_sock_error(so_err));
            return KEEL_STEP_DONE;
        }
        s->kind = KEEL_NET_STREAM;
        f->hdr.result = make_result_ok_val(rt, keel_val_int(hid));
        return KEEL_STEP_DONE;
#endif
    }
    if (op == KEEL_NET_OP_ACCEPT) {
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        if (!iop) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        if (iop->in_flight) {
            iop->orphaned = true;
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (iop->win_err != 0 || iop->accept_sock == KEEL_INVALID_SOCK) {
            DWORD win_err = iop->win_err;
            iocp_op_free(r, iop);
            f->hdr.result = make_result_err(rt, win_err ? map_sock_error((int)win_err) : "closed");
            return KEEL_STEP_DONE;
        }
        keel_sock_t cfd = iop->accept_sock;
        iop->accept_sock = KEEL_INVALID_SOCK;
        bool has_peer = iop->has_peer_addr;
        struct sockaddr_storage peer = iop->peer_addr;
        iocp_op_free(r, iop);
        f->hdr.result = iocp_finish_accepted_sock(rt, r, cfd, has_peer, &peer);
        return KEEL_STEP_DONE;
#else
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
        if (try_accept_now(rt, r, f->hdr.slots[0].payload, &sidx, &res)) {
            f->hdr.result = res;
            return KEEL_STEP_DONE;
        }
        if (!park_on_slot(rt, r, sidx, false)) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        return KEEL_STEP_SUSPENDED;
#endif
    }
    if (op == KEEL_NET_OP_READ) {
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        if (!iop) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        if (iop->in_flight) {
            iop->orphaned = true;
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (iop->win_err != 0) {
            DWORD win_err = iop->win_err;
            iocp_op_free(r, iop);
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        size_t mark = rt->temp_root_count;
        KeelObjBytes *bs = keel_alloc_bytes_copy(
            rt, iop->buf ? iop->buf : (const uint8_t *)"", (size_t)iop->transferred);
        iocp_op_free(r, iop);
        size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
        f->hdr.result = make_result_ok_rooted(rt, r_bs);
        keel_gc_root_pop(rt, mark);
        return KEEL_STEP_DONE;
#else
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
        if (try_read_now(rt, r, f->hdr.slots[0].payload, f->hdr.slots[1].payload, &sidx, &res)) {
            f->hdr.result = res;
            return KEEL_STEP_DONE;
        }
        if (!park_on_slot(rt, r, sidx, false)) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        return KEEL_STEP_SUSPENDED;
#endif
    }
    if (op == KEEL_NET_OP_WRITE) {
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        if (!iop) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        if (iop->in_flight) {
            iop->orphaned = true;
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        DWORD win_err = iop->win_err;
        DWORD xfer = iop->transferred;
        iocp_op_free(r, iop);
        if (win_err != 0) {
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        f->hdr.result = make_result_ok_val(rt, keel_val_int((int64_t)xfer));
        return KEEL_STEP_DONE;
#else
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
        /* Reload slots[1] fresh after any GC while suspended */
        if (try_write_now(rt, r, f->hdr.slots[0].payload, f->hdr.slots[1], &sidx, &res)) {
            f->hdr.result = res;
            return KEEL_STEP_DONE;
        }
        if (!park_on_slot(rt, r, sidx, true)) {
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        return KEEL_STEP_SUSPENDED;
#endif
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_io_op", f->last_span);
}

void keel_reactor_cont_on_panic(KeelRt *rt, KeelFrame *f) {
    if (!rt || !rt->reactor || !f) return;
    KeelNetOpKind kind = (KeelNetOpKind)f->cont_aux0;
#if defined(KEEL_REACTOR_IOCP)
    if (kind != KEEL_NET_OP_SLEEP && f->cont_i64 != 0) {
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        iop->orphaned = true;
        if (iop->token) {
            keel_reactor_unlink_waiter(iop->token);
        }
        if (iop->in_flight) {
            iocp_cancel_op(rt->reactor, iop);
        } else {
            iocp_op_free(rt->reactor, iop);
        }
    }
#endif
    if (kind == KEEL_NET_OP_CONNECT) {
        int64_t hid = f->hdr.slots[0].payload;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(rt->reactor, hid, &sidx, NULL);
        if (s && s->kind == KEEL_NET_CONNECTING) {
            close_slot_and_wake(rt, rt->reactor, sidx);
        }
    }
}

/* ============================================================================
 * Public ABI Entrypoint: keel_rt_async_io_op (Suspendable / {IO, Async})
 * ============================================================================ */

int32_t keel_rt_async_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                            const int32_t *args, int32_t argc, int32_t span_id, int32_t next_pc) {
    if (frame && span_id >= 0) frame->last_span = span_id;
    if (rt->ctfe_budget != NULL) {
        return keel_raise_fatal_span_id(
            rt, "async IO operation is not allowed in constant evaluation", span_id);
    }
    if (rt->current_task && rt->current_task->pending_cancel) {
        KeelObjFailure *reason = rt->current_task->pending_cancel;
        rt->current_task->pending_cancel = NULL;
        rt->current_task->pending_panic = reason;
        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &reason->hdr);
        return KEEL_STEP_PANICKED;
    }
    KeelReactor *r = ensure_reactor(rt);
    if (!r) {
        frame->hdr.slots[dst] = make_result_err(rt, "io error");
        return KEEL_OK;
    }

    if (strcmp(op, "tcp_listen") == 0 && argc == 2) {
        KeelObjHdr *h0 = keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!h0 || h0->kind != KEEL_OBJ_STRING || frame->hdr.slots[args[1]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_listen", span_id);
        }
        struct sockaddr_storage ss;
        socklen_t slen = 0;
        int family = AF_INET;
        if (!parse_sockaddr((KeelObjString *)h0, frame->hdr.slots[args[1]].payload, true,
                            &ss, &slen, &family)) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid address");
            return KEEL_OK;
        }
#if defined(KEEL_REACTOR_IOCP)
        keel_sock_t fd = iocp_create_socket(family);
        if (fd == KEEL_INVALID_SOCK) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        if (bind(fd, (struct sockaddr *)&ss, (int)slen) != 0 || listen(fd, 128) != 0) {
            int e = keel_sock_errno();
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(e));
            return KEEL_OK;
        }
        uint32_t sidx = 0;
        int64_t hid = alloc_slot(r, KEEL_NET_LISTENER, fd, &sidx);
        if (hid == 0) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        r->slots[sidx].family = family;
        if (!iocp_bind_slot(r, sidx)) {
            close_slot_and_wake(rt, r, sidx);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_int(hid));
        return KEEL_OK;
#else
        keel_sock_t fd = socket(family, SOCK_STREAM, 0);
        if (fd == KEEL_INVALID_SOCK) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, (const char *)&one, (socklen_t)sizeof(one));
        if (!set_socket_nonblock_cloexec(fd)) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        if (bind(fd, (struct sockaddr *)&ss, slen) != 0 || listen(fd, 128) != 0) {
            int e = keel_sock_errno();
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(e));
            return KEEL_OK;
        }
        int64_t hid = alloc_slot(r, KEEL_NET_LISTENER, fd, NULL);
        if (hid == 0) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_int(hid));
        return KEEL_OK;
#endif
    }

    if (strcmp(op, "tcp_accept") == 0 && argc == 1) {
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_accept", span_id);
        }
        int64_t hid = frame->hdr.slots[args[0]].payload;
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_accept(rt, r, hid, &res, &iop, &sidx)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_iocp_op(rt, r, sidx, false, iop)) {
            iop->orphaned = true;
            iocp_cancel_op(r, iop);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_ACCEPT;
        cf->cont_i64 = (int64_t)(uintptr_t)iop;
        cf->hdr.slots[0] = keel_val_int(hid);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#else
        if (try_accept_now(rt, r, hid, &sidx, &res)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_slot(rt, r, sidx, false)) {
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_ACCEPT;
        cf->hdr.slots[0] = keel_val_int(hid);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#endif
    }

    if (strcmp(op, "tcp_connect") == 0 && argc == 2) {
        KeelObjHdr *h0 = keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!h0 || h0->kind != KEEL_OBJ_STRING || frame->hdr.slots[args[1]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_connect", span_id);
        }
        struct sockaddr_storage ss;
        socklen_t slen = 0;
        int family = AF_INET;
        if (!parse_sockaddr((KeelObjString *)h0, frame->hdr.slots[args[1]].payload, false,
                            &ss, &slen, &family)) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid address");
            return KEEL_OK;
        }
#if defined(KEEL_REACTOR_IOCP)
        KeelVal err_res = keel_val_unit();
        int64_t hid = 0;
        KeelIocpOp *iop = NULL;
        uint32_t sidx = 0;
        if (!iocp_submit_connect(rt, r, &ss, slen, family, &err_res, &hid, &iop, &sidx)) {
            frame->hdr.slots[dst] = err_res;
            return KEEL_OK;
        }
        if (!park_on_iocp_op(rt, r, sidx, true, iop)) {
            iop->orphaned = true;
            iocp_cancel_op(r, iop);
            close_slot_and_wake(rt, r, sidx);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_CONNECT;
        cf->cont_i64 = (int64_t)(uintptr_t)iop;
        cf->hdr.slots[0] = keel_val_int(hid);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#else
        keel_sock_t fd = socket(family, SOCK_STREAM, 0);
        if (fd == KEEL_INVALID_SOCK) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        if (!set_socket_nonblock_cloexec(fd)) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        int cr = connect(fd, (struct sockaddr *)&ss, slen);
        if (cr == 0) {
            int64_t hid = alloc_slot(r, KEEL_NET_STREAM, fd, NULL);
            if (hid == 0) {
                keel_sock_close(fd);
                frame->hdr.slots[dst] = make_result_err(rt, "io error");
                return KEEL_OK;
            }
            frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_int(hid));
            return KEEL_OK;
        }
        int e = keel_sock_errno();
        if (!is_wouldblock_err(e)) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(e));
            return KEEL_OK;
        }
        uint32_t sidx = 0;
        int64_t hid = alloc_slot(r, KEEL_NET_CONNECTING, fd, &sidx);
        if (hid == 0) {
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        if (!park_on_slot(rt, r, sidx, true)) {
            close_slot_and_wake(rt, r, sidx);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_CONNECT;
        cf->hdr.slots[0] = keel_val_int(hid);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#endif
    }

    if (strcmp(op, "tcp_read") == 0 && argc == 2) {
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT ||
            frame->hdr.slots[args[1]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_read", span_id);
        }
        int64_t hid = frame->hdr.slots[args[0]].payload;
        int64_t max_b = frame->hdr.slots[args[1]].payload;
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_read(rt, r, hid, max_b, &res, &iop, &sidx)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_iocp_op(rt, r, sidx, false, iop)) {
            iop->orphaned = true;
            iocp_cancel_op(r, iop);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_READ;
        cf->cont_i64 = (int64_t)(uintptr_t)iop;
        cf->hdr.slots[0] = keel_val_int(hid);
        cf->hdr.slots[1] = keel_val_int(max_b);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#else
        if (try_read_now(rt, r, hid, max_b, &sidx, &res)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_slot(rt, r, sidx, false)) {
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_READ;
        cf->hdr.slots[0] = keel_val_int(hid);
        cf->hdr.slots[1] = keel_val_int(max_b);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#endif
    }

    if (strcmp(op, "tcp_write") == 0 && argc == 2) {
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_write", span_id);
        }
        int64_t hid = frame->hdr.slots[args[0]].payload;
        KeelVal bval = frame->hdr.slots[args[1]];
        uint32_t sidx = 0;
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_write(rt, r, hid, bval, &res, &iop, &sidx)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_iocp_op(rt, r, sidx, true, iop)) {
            iop->orphaned = true;
            iocp_cancel_op(r, iop);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_WRITE;
        cf->cont_i64 = (int64_t)(uintptr_t)iop;
        cf->hdr.slots[0] = keel_val_int(hid);
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#else
        if (try_write_now(rt, r, hid, bval, &sidx, &res)) {
            frame->hdr.slots[dst] = res;
            return KEEL_OK;
        }
        if (!park_on_slot(rt, r, sidx, true)) {
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_WRITE;
        cf->hdr.slots[0] = keel_val_int(hid);
        cf->hdr.slots[1] = frame->hdr.slots[args[1]]; /* GC-rooted slot */
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
#endif
    }

    if (strcmp(op, "sleep_ms") == 0 && argc == 1) {
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.sleep_ms", span_id);
        }
        int64_t ms = frame->hdr.slots[args[0]].payload;
        if (ms < 0) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid argument");
            return KEEL_OK;
        }
        if (ms == 0) {
            KeelVal ok_u = make_result_ok_val(rt, keel_val_unit());
            frame->hdr.pc = next_pc;
            frame->resume_dst = dst;
            keel_sched_park_yield(rt, rt->current_task, ok_u);
            return KEEL_STEP_SUSPENDED;
        }
        uint64_t now = monotonic_ms(r);
        uint64_t u_ms = (uint64_t)ms;
        uint64_t dl = (UINT64_MAX - now < u_ms) ? UINT64_MAX : (now + u_ms);
        if (!park_on_timer(rt, r, dl)) {
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        frame->hdr.pc = next_pc;
        frame->resume_dst = dst;
        KeelFrame *cf = keel_frame_alloc_rt(rt, KEEL_FRAME_CONT_NET_IO, 3, frame->depth, span_id);
        cf->cont_aux0 = (int32_t)KEEL_NET_OP_SLEEP;
        cf->cont_i64 = (int64_t)dl;
        keel_task_push_frame(rt->current_task, cf);
        return KEEL_STEP_SUSPENDED;
    }

    return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_io_op", span_id);
}

/* ============================================================================
 * Synchronous Non-Blocking Handle Control (Dispatched from keel_host_os.c)
 * ============================================================================ */

int32_t keel_reactor_sync_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                             const int32_t *args, int32_t argc, int32_t span_id, bool *handled) {
    if (strcmp(op, "net_close") == 0 && argc == 1) {
        *handled = true;
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.close", span_id);
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(rt->reactor, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        close_slot_and_wake(rt, rt->reactor, sidx);
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_unit());
        return KEEL_OK;
    }

    if (strcmp(op, "net_shutdown_write") == 0 && argc == 1) {
        *handled = true;
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.shutdown_write", span_id);
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(rt->reactor, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (s->kind != KEEL_NET_STREAM) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
#ifdef _WIN32
        int sr = shutdown(s->fd, SD_SEND);
#else
        int sr = shutdown(s->fd, SHUT_WR);
#endif
        if (sr != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_unit());
        return KEEL_OK;
    }

    if ((strcmp(op, "net_local_addr") == 0 || strcmp(op, "net_peer_addr") == 0) && argc == 1) {
        *handled = true;
        bool is_peer = (strcmp(op, "net_peer_addr") == 0);
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net addr", span_id);
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(rt->reactor, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (is_peer ? (s->kind != KEEL_NET_STREAM)
                    : (s->kind != KEEL_NET_LISTENER && s->kind != KEEL_NET_STREAM)) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        struct sockaddr_storage ss;
        socklen_t slen = (socklen_t)sizeof(ss);
        int gr = is_peer ? getpeername(s->fd, (struct sockaddr *)&ss, &slen)
                         : getsockname(s->fd, (struct sockaddr *)&ss, &slen);
        if (gr != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        char ip_buf[INET6_ADDRSTRLEN];
        int64_t port = 0;
        if (!format_sockaddr(&ss, ip_buf, sizeof(ip_buf), &port)) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid address");
            return KEEL_OK;
        }
        size_t mark = rt->temp_root_count;
        KeelObjString *ip_s = keel_alloc_string(rt, ip_buf, strlen(ip_buf));
        size_t r_ip = keel_gc_root_push(rt, keel_val_obj(&ip_s->hdr));
        size_t r_pt = keel_gc_root_push(rt, keel_val_int(port));
        size_t tup_roots[2] = { r_ip, r_pt };
        KeelObjTuple *tup = alloc_net_tuple_rooted(rt, tup_roots, 2);
        size_t r_tup = keel_gc_root_push(rt, keel_val_obj(&tup->hdr));
        frame->hdr.slots[dst] = make_result_ok_rooted(rt, r_tup);
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }

    if (strcmp(op, "net_tcp_set_nodelay") == 0 && argc == 2) {
        *handled = true;
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT ||
            frame->hdr.slots[args[1]].tag != KEEL_VAL_BOOL) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.tcp_set_nodelay", span_id);
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0;
        KeelNetSlot *s = lookup_slot(rt->reactor, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (s->kind != KEEL_NET_STREAM) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        int on = (frame->hdr.slots[args[1]].payload != 0) ? 1 : 0;
        if (setsockopt(s->fd, IPPROTO_TCP, TCP_NODELAY, (const char *)&on, (socklen_t)sizeof(on)) != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(keel_sock_errno()));
            return KEEL_OK;
        }
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_unit());
        return KEEL_OK;
    }

    *handled = false;
    return KEEL_OK;
}

#endif /* !__wasi__ */
