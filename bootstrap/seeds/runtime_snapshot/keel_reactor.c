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

KeelReactor *keel_reactor_create(KeelExecState *exec) { (void)exec; return NULL; }
void keel_reactor_destroy_exec(KeelExecState *exec) { (void)exec; }
void keel_reactor_destroy(KeelRt *rt) { (void)rt; }
void keel_reactor_reset_call_state(KeelRt *rt) { (void)rt; }
bool keel_reactor_has_waiters(const KeelRt *rt) { (void)rt; return false; }
bool keel_reactor_has_waiters_exec(const KeelExecState *exec) { (void)exec; return false; }
size_t keel_reactor_active_waiters_exec(const KeelExecState *exec) { (void)exec; return 0u; }
void keel_reactor_wake(KeelReactor *r) { (void)r; }
void keel_reactor_poll(KeelRt *rt, int timeout_ms) { (void)rt; (void)timeout_ms; }
void keel_reactor_thread_main(KeelExecState *exec) { (void)exec; }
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

static void wake_batch_init(ReactorWakeBatch *b) {
    b->items = b->inline_buf;
    b->len = 0u;
    b->cap = 32u;
}

static void wake_batch_fini(ReactorWakeBatch *b) {
    if (b->items && b->items != b->inline_buf) free(b->items);
    b->items = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static void wake_batch_push(ReactorWakeBatch *b, KeelWaitToken *tok) {
    if (!tok) return;
    if (b->len == b->cap) {
        size_t nc = b->cap * 2u;
        if (nc <= b->cap || nc > SIZE_MAX / sizeof(KeelWaitToken *)) abort();
        KeelWaitToken **nb;
        if (b->items == b->inline_buf) {
            nb = (KeelWaitToken **)malloc(nc * sizeof(KeelWaitToken *));
            if (!nb) abort();
            memcpy(nb, b->inline_buf, b->len * sizeof(KeelWaitToken *));
        } else {
            nb = (KeelWaitToken **)realloc(b->items, nc * sizeof(KeelWaitToken *));
            if (!nb) abort();
        }
        b->items = nb;
        b->cap = nc;
    }
    b->items[b->len++] = tok;
}

static void wake_batch_dispatch_unlocked(KeelExecState *exec, ReactorWakeBatch *b) {
    for (size_t i = 0; i < b->len; i++) {
        keel_sched_q_reactor_wake_token(exec, b->items[i], true);
    }
    b->len = 0u;
}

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
static bool set_fd_nonblock_cloexec(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return false;
    if (fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return false;
    int fdflags = fcntl(fd, F_GETFD, 0);
    if (fdflags < 0) return false;
    if (fcntl(fd, F_SETFD, fdflags | FD_CLOEXEC) < 0) return false;
    return true;
}

static bool set_socket_nonblock_cloexec(keel_sock_t fd) {
    if (!set_fd_nonblock_cloexec(fd)) return false;
#ifdef SO_NOSIGPIPE
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, (socklen_t)sizeof(one));
#endif
    return true;
}
#endif

/* ============================================================================
 * Reactor Lifecycle, Wake Bell & Paged Handle Table
 * ============================================================================ */

static KeelNetSlot *slot_ptr_locked(KeelReactor *r, uint32_t idx) {
    if (!r || idx == 0u || idx > KEEL_REACTOR_MAX_SLOTS) return NULL;
    uint32_t page = idx >> KEEL_REACTOR_SLOT_PAGE_SHIFT;
    if (page >= r->page_count) return NULL;
    KeelNetSlot *p = r->slot_pages[page];
    if (!p) return NULL;
    return &p[idx & (KEEL_REACTOR_SLOT_PAGE_SIZE - 1u)];
}

static bool alloc_slot_page_locked(KeelReactor *r) {
    if (r->page_count >= KEEL_REACTOR_MAX_PAGES) return false;
    KeelNetSlot *page = (KeelNetSlot *)calloc(KEEL_REACTOR_SLOT_PAGE_SIZE, sizeof(KeelNetSlot));
    if (!page) return false;
    for (uint32_t i = 0; i < KEEL_REACTOR_SLOT_PAGE_SIZE; i++) {
        page[i].fd = KEEL_INVALID_SOCK;
        page[i].gen = 1u;
        page[i].kind = (uint8_t)KEEL_NET_FREE;
    }
    r->slot_pages[r->page_count++] = page;
    return true;
}

KeelReactor *keel_reactor_create(KeelExecState *exec) {
    KeelReactor *r = (KeelReactor *)calloc(1, sizeof(KeelReactor));
    if (!r) return NULL;
    r->exec = exec;
    r->lock = keel_os_lock_alloc();
#if defined(KEEL_REACTOR_KQUEUE)
    r->backend_fd = kqueue();
    if (r->backend_fd < 0) {
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    int fdflags = fcntl(r->backend_fd, F_GETFD, 0);
    if (fdflags < 0 || fcntl(r->backend_fd, F_SETFD, fdflags | FD_CLOEXEC) < 0) {
        close(r->backend_fd);
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    struct kevent wake_ev;
    EV_SET(&wake_ev, KEEL_KQUEUE_WAKE_IDENT, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
    if (kevent(r->backend_fd, &wake_ev, 1, NULL, 0, NULL) < 0) {
        close(r->backend_fd);
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
#elif defined(KEEL_REACTOR_EPOLL)
    r->backend_fd = epoll_create1(EPOLL_CLOEXEC);
    if (r->backend_fd < 0) {
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    r->wake_fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if (r->wake_fd < 0) {
        close(r->backend_fd);
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    struct epoll_event wev;
    memset(&wev, 0, sizeof(wev));
    wev.events = EPOLLIN | EPOLLET;
    wev.data.u64 = KEEL_EPOLL_WAKE_TAG;
    if (epoll_ctl(r->backend_fd, EPOLL_CTL_ADD, r->wake_fd, &wev) != 0) {
        close(r->wake_fd);
        close(r->backend_fd);
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
#elif defined(KEEL_REACTOR_IOCP)
    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) {
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    r->wsa_started = true;
    r->iocp = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, 1);
    if (r->iocp == NULL) {
        WSACleanup();
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    if (!QueryPerformanceFrequency(&r->counter_freq)) r->counter_freq.QuadPart = 0;
#else
    r->wake_pipe[0] = -1;
    r->wake_pipe[1] = -1;
    if (pipe(r->wake_pipe) != 0 ||
        !set_fd_nonblock_cloexec(r->wake_pipe[0]) ||
        !set_fd_nonblock_cloexec(r->wake_pipe[1])) {
        if (r->wake_pipe[0] >= 0) close(r->wake_pipe[0]);
        if (r->wake_pipe[1] >= 0) close(r->wake_pipe[1]);
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
#endif
    if (!alloc_slot_page_locked(r)) {
#if defined(KEEL_REACTOR_KQUEUE)
        close(r->backend_fd);
#elif defined(KEEL_REACTOR_EPOLL)
        close(r->wake_fd);
        close(r->backend_fd);
#elif defined(KEEL_REACTOR_IOCP)
        CloseHandle(r->iocp);
        WSACleanup();
#else
        close(r->wake_pipe[0]);
        close(r->wake_pipe[1]);
#endif
        keel_os_lock_free(r->lock);
        free(r);
        return NULL;
    }
    r->next_timer_seq = 1u;
    return r;
}

void keel_reactor_wake(KeelReactor *r) {
    if (!r) return;
#if defined(KEEL_REACTOR_IOCP)
    if (r->iocp != NULL) {
        (void)PostQueuedCompletionStatus(r->iocp, 0, KEEL_IOCP_WAKE_KEY, NULL);
    }
#elif defined(KEEL_REACTOR_EPOLL)
    if (r->wake_fd >= 0) {
        uint64_t one = 1ULL;
        ssize_t wr;
        do {
            wr = write(r->wake_fd, &one, sizeof(one));
        } while (wr < 0 && errno == EINTR);
        (void)wr;
    }
#elif defined(KEEL_REACTOR_KQUEUE)
    if (r->backend_fd >= 0) {
        struct kevent ev;
        EV_SET(&ev, KEEL_KQUEUE_WAKE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
        int kr;
        do {
            kr = kevent(r->backend_fd, &ev, 1, NULL, 0, NULL);
        } while (kr < 0 && errno == EINTR);
        (void)kr;
    }
#else
    if (r->wake_pipe[1] >= 0) {
        uint8_t b = 1u;
        ssize_t wr;
        do {
            wr = write(r->wake_pipe[1], &b, 1);
        } while (wr < 0 && errno == EINTR);
        (void)wr;
    }
#endif
}

static KeelReactor *ensure_reactor(KeelRt *rt) {
    if (!rt || !rt->exec) return NULL;
    KeelExecState *exec = rt->exec;
    KeelReactor *r = NULL;
    keel_os_lock_acquire(exec->sched_lock);
    r = exec->reactor;
    if (!r) {
        r = keel_reactor_create(exec);
        exec->reactor = r;
    }
    bool need_reactor_thr = (r != NULL && exec->mt_active != 0u && exec->reactor_running == 0u);
    keel_os_lock_release(exec->sched_lock);
    if (need_reactor_thr) {
        if (!keel_exec_ensure_mt(rt, false, true)) {
            /* If dedicated reactor thread could not start under active MT workers, fail closed. */
            keel_os_lock_acquire(exec->sched_lock);
            bool mt_still = (exec->mt_active != 0u && exec->reactor_running == 0u);
            keel_os_lock_release(exec->sched_lock);
            if (mt_still) return NULL;
        }
    }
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
    if (idx == 0u || idx > KEEL_REACTOR_MAX_SLOTS || gen == 0u || gen > KEEL_REACTOR_MAX_GEN) {
        return false;
    }
    *out_idx = idx;
    *out_gen = gen;
    return true;
}

static void retire_or_advance_gen_locked(KeelNetSlot *s) {
    if (s->gen >= KEEL_REACTOR_MAX_GEN) {
        s->kind = (uint8_t)KEEL_NET_RETIRED;
    } else {
        s->gen++;
        s->kind = (uint8_t)KEEL_NET_FREE;
    }
}

static int64_t alloc_slot_locked(KeelReactor *r, KeelRt *owner_rt, KeelNetSlotKind kind,
                                 keel_sock_t fd, uint32_t *out_idx) {
    if (r->active_slots >= KEEL_REACTOR_MAX_SLOTS) return 0;
    uint32_t idx = 0u;
    uint32_t max_idx = r->page_count * KEEL_REACTOR_SLOT_PAGE_SIZE;
    if (max_idx > KEEL_REACTOR_MAX_SLOTS + 1u) max_idx = KEEL_REACTOR_MAX_SLOTS + 1u;
    for (uint32_t i = 1u; i < max_idx; i++) {
        KeelNetSlot *cand = slot_ptr_locked(r, i);
        if (cand && cand->kind == KEEL_NET_FREE) {
            idx = i;
            break;
        }
    }
    if (idx == 0u) {
        uint32_t first_new = r->page_count * KEEL_REACTOR_SLOT_PAGE_SIZE;
        if (first_new > KEEL_REACTOR_MAX_SLOTS) return 0;
        if (!alloc_slot_page_locked(r)) return 0;
        idx = (first_new == 0u) ? 1u : first_new;
    }
    KeelNetSlot *s = slot_ptr_locked(r, idx);
    if (!s) return 0;
    s->fd = fd;
    s->kind = (uint8_t)kind;
    s->armed_mask = 0u;
    s->owner_rt = owner_rt;
    s->owner_call_gen = owner_rt ? owner_rt->call_gen : 0u;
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

static KeelNetSlot *lookup_slot_locked(KeelReactor *r, int64_t h, uint32_t *out_idx,
                                       const char **err_out) {
    uint32_t idx = 0u, gen = 0u;
    if (!r || !decode_handle(h, &idx, &gen)) {
        if (err_out) *err_out = "invalid handle";
        return NULL;
    }
    KeelNetSlot *s = slot_ptr_locked(r, idx);
    if (!s) {
        if (err_out) *err_out = "invalid handle";
        return NULL;
    }
    if (s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED) {
        if (err_out) *err_out = (s->gen != gen || s->kind == KEEL_NET_RETIRED) ? "closed" : "invalid handle";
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
 * All helpers in this section require r->lock held unless noted.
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

static bool iocp_bind_slot_locked(KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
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

static bool iocp_ensure_accept_fns_locked(KeelReactor *r, keel_sock_t fd, int family) {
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

static bool iocp_ensure_connect_fn_locked(KeelReactor *r, keel_sock_t fd, int family) {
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

static void iocp_all_append_locked(KeelReactor *r, KeelIocpOp *op) {
    op->all_prev = r->all_ops_tail;
    op->all_next = NULL;
    if (r->all_ops_tail) r->all_ops_tail->all_next = op;
    else r->all_ops_head = op;
    r->all_ops_tail = op;
}

static void iocp_all_unlink_locked(KeelReactor *r, KeelIocpOp *op) {
    if (op->all_prev) op->all_prev->all_next = op->all_next;
    else if (r->all_ops_head == op) r->all_ops_head = op->all_next;
    if (op->all_next) op->all_next->all_prev = op->all_prev;
    else if (r->all_ops_tail == op) r->all_ops_tail = op->all_prev;
    op->all_prev = NULL;
    op->all_next = NULL;
}

static void iocp_slot_append_locked(KeelNetSlot *s, KeelIocpOp *op) {
    op->slot_prev = s->ops_tail;
    op->slot_next = NULL;
    if (s->ops_tail) s->ops_tail->slot_next = op;
    else s->ops_head = op;
    s->ops_tail = op;
}

static void iocp_slot_unlink_locked(KeelNetSlot *s, KeelIocpOp *op) {
    if (op->slot_prev) op->slot_prev->slot_next = op->slot_next;
    else if (s->ops_head == op) s->ops_head = op->slot_next;
    if (op->slot_next) op->slot_next->slot_prev = op->slot_prev;
    else if (s->ops_tail == op) s->ops_tail = op->slot_prev;
    op->slot_prev = NULL;
    op->slot_next = NULL;
}

static KeelIocpOp *iocp_op_alloc_locked(KeelReactor *r, KeelRt *owner_rt, uint32_t slot_idx,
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
    iocp_all_append_locked(r, op);
    r->total_ops_count++;
    return op;
}

static bool iocp_op_alloc_buf_locked(KeelReactor *r, KeelIocpOp *op, size_t len, bool zero_fill) {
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

static void iocp_op_free_locked(KeelReactor *r, KeelIocpOp *op) {
    if (!op) return;
    if (op->in_flight) {
        op->orphaned = true;
        op->token = NULL;
        return;
    }
    if (r) {
        iocp_all_unlink_locked(r, op);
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

static void iocp_cancel_op_locked(KeelReactor *r, KeelIocpOp *op) {
    if (!r || !op || !op->in_flight) return;
    KeelNetSlot *s = slot_ptr_locked(r, op->slot_idx);
    if (s && s->kind != KEEL_NET_FREE && s->kind != KEEL_NET_RETIRED &&
        s->gen == op->slot_gen && s->fd != KEEL_INVALID_SOCK) {
        (void)CancelIoEx((HANDLE)s->fd, &op->ov);
    }
}
#endif

/* ============================================================================
 * OS Interest Arm / Disarm (Requires r->lock)
 * ============================================================================ */

static bool reactor_update_interest_locked(KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
    if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED || s->fd == KEEL_INVALID_SOCK) {
        return false;
    }
    uint8_t want = 0;
    if (s->read_head != NULL) want |= KEEL_NET_EV_READ;
    if (s->write_head != NULL) want |= KEEL_NET_EV_WRITE;
    uint8_t cur = (uint8_t)(s->armed_mask & (KEEL_NET_EV_READ | KEEL_NET_EV_WRITE));
    if (want == cur) return true;

#if defined(KEEL_REACTOR_KQUEUE)
    struct kevent changes[2];
    int n = 0;
    uint8_t added = 0;
#if UINTPTR_MAX == UINT64_MAX
    void *ud = (void *)(uintptr_t)(((uint64_t)s->gen << 24) | (uint64_t)slot_idx);
#else
    void *ud = (void *)(uintptr_t)slot_idx;
#endif
    if ((want & KEEL_NET_EV_READ) && !(cur & KEEL_NET_EV_READ)) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_READ, EV_ADD | EV_ENABLE | EV_CLEAR, 0, 0, ud);
        added |= KEEL_NET_EV_READ;
    }
    if ((want & KEEL_NET_EV_WRITE) && !(cur & KEEL_NET_EV_WRITE)) {
        EV_SET(&changes[n++], (uintptr_t)s->fd, EVFILT_WRITE, EV_ADD | EV_ENABLE | EV_CLEAR, 0, 0, ud);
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
    if (want == 0 || (s->armed_mask & KEEL_NET_EV_REGISTERED) != 0) {
        return true;
    }
    struct epoll_event ev;
    memset(&ev, 0, sizeof(ev));
    ev.events = (s->kind == KEEL_NET_LISTENER)
                    ? (EPOLLIN | EPOLLRDHUP | EPOLLET)
                    : (EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET);
    ev.data.u64 = ((uint64_t)s->gen << 32) | (uint64_t)slot_idx;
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

static void reactor_disarm_for_close_locked(KeelReactor *r, uint32_t slot_idx) {
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
    if (!s) return;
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
 * Waiter Queue & Timer Min-Heap Management (Requires r->lock)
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

static void timer_heap_swap_locked(KeelReactor *r, size_t i, size_t j) {
    KeelWaitToken *tmp = r->timers[i];
    r->timers[i] = r->timers[j];
    r->timers[j] = tmp;
    r->timers[i]->timer_heap_idx = i;
    r->timers[j]->timer_heap_idx = j;
}

static void timer_heap_sift_up_locked(KeelReactor *r, size_t idx) {
    while (idx > 0) {
        size_t parent = (idx - 1) / 2;
        if (timer_less(r->timers[idx], r->timers[parent])) {
            timer_heap_swap_locked(r, idx, parent);
            idx = parent;
        } else {
            break;
        }
    }
}

static void timer_heap_sift_down_locked(KeelReactor *r, size_t idx) {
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
            timer_heap_swap_locked(r, idx, smallest);
            idx = smallest;
        } else {
            break;
        }
    }
}

static bool timer_heap_push_locked(KeelReactor *r, KeelWaitToken *tok) {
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
    timer_heap_sift_up_locked(r, idx);
    return true;
}

static void timer_heap_remove_locked(KeelReactor *r, KeelWaitToken *tok) {
    size_t idx = tok->timer_heap_idx;
    if (idx == SIZE_MAX || idx >= r->timer_len || r->timers[idx] != tok) return;
    size_t last = r->timer_len - 1;
    if (idx != last) {
        timer_heap_swap_locked(r, idx, last);
    }
    r->timer_len--;
    tok->timer_heap_idx = SIZE_MAX;
    if (idx < r->timer_len) {
        timer_heap_sift_up_locked(r, idx);
        timer_heap_sift_down_locked(r, idx);
    }
}

/* Unlinks tok from r while r->lock is ALREADY held. Does NOT release tok's reactor ref
 * and does NOT touch sched_lock; returns true iff tok was actually unlinked here. */
static bool reactor_unlink_waiter_locked(KeelReactor *r, KeelWaitToken *tok, bool cancel_iocp) {
    if (!tok || !tok->linked) return false;
    tok->linked = false;
    tok->reactor = NULL;
#if defined(KEEL_REACTOR_IOCP)
    KeelIocpOp *iocp_op = (KeelIocpOp *)tok->reactor_op;
    tok->reactor_op = NULL;
    if (iocp_op) {
        if (iocp_op->token == tok) iocp_op->token = NULL;
        if (cancel_iocp && r && iocp_op->in_flight) {
            iocp_cancel_op_locked(r, iocp_op);
        }
    }
#else
    (void)cancel_iocp;
    tok->reactor_op = NULL;
#endif
    if (tok->kind == KEEL_WAIT_TIMER) {
        timer_heap_remove_locked(r, tok);
    } else if ((tok->kind == KEEL_WAIT_NET_READ || tok->kind == KEEL_WAIT_NET_WRITE) &&
               tok->node != NULL) {
        KeelNetSlot *s = slot_ptr_locked(r, tok->reactor_slot);
        if (s) {
            if (tok->kind == KEEL_WAIT_NET_READ) {
                net_list_unlink(&s->read_head, &s->read_tail, tok->node);
            } else {
                net_list_unlink(&s->write_head, &s->write_tail, tok->node);
            }
#if !defined(KEEL_REACTOR_EPOLL) && !defined(KEEL_REACTOR_KQUEUE) && !defined(KEEL_REACTOR_IOCP)
            (void)reactor_update_interest_locked(r, tok->reactor_slot);
#endif
        }
        free(tok->node);
        tok->node = NULL;
    }
    if (r && r->active_waiters > 0) r->active_waiters--;
    return true;
}

void keel_reactor_unlink_waiter(KeelWaitToken *tok) {
    if (!tok) return;
    KeelReactor *r = tok->reactor;
    if (!r) return;
    KeelExecState *exec = r->exec;
    keel_os_lock_acquire(r->lock);
    bool did_unlink = reactor_unlink_waiter_locked(r, tok, true);
    keel_os_lock_release(r->lock);
    if (did_unlink) {
        if (exec) keel_sched_q_external_dec(exec, 1u);
        keel_token_release(tok); /* drop reactor's retained ref */
    }
}

static void detach_slot_waiters_locked(KeelReactor *r, KeelNetSlot *s,
                                       bool wake_read, bool wake_write,
                                       ReactorWakeBatch *batch) {
    if (wake_read) {
        while (s->read_head) {
            KeelWaitToken *tok = s->read_head->token;
            if (reactor_unlink_waiter_locked(r, tok, false)) {
                wake_batch_push(batch, tok);
            } else {
                /* Defensive break if corrupted node */
                KeelWaitNode *n = s->read_head;
                net_list_unlink(&s->read_head, &s->read_tail, n);
                free(n);
            }
        }
    }
    if (wake_write) {
        while (s->write_head) {
            KeelWaitToken *tok = s->write_head->token;
            if (reactor_unlink_waiter_locked(r, tok, false)) {
                wake_batch_push(batch, tok);
            } else {
                KeelWaitNode *n = s->write_head;
                net_list_unlink(&s->write_head, &s->write_tail, n);
                free(n);
            }
        }
    }
}

static void close_slot_detach_locked(KeelReactor *r, uint32_t slot_idx, ReactorWakeBatch *batch) {
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
    if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED) return;
    reactor_disarm_for_close_locked(r, slot_idx);
    if (s->fd != KEEL_INVALID_SOCK) {
        keel_sock_close(s->fd);
        s->fd = KEEL_INVALID_SOCK;
    }
    if (r->active_slots > 0) r->active_slots--;
    s->owner_rt = NULL;
    s->owner_call_gen = 0u;
    retire_or_advance_gen_locked(s);
    detach_slot_waiters_locked(r, s, true, true, batch);
}

#if defined(KEEL_REACTOR_IOCP)
static void iocp_handle_completion_locked(KeelReactor *r, const OVERLAPPED_ENTRY *entry,
                                          ReactorWakeBatch *batch) {
    if (!entry || !entry->lpOverlapped) return;
    KeelIocpOp *op = (KeelIocpOp *)entry->lpOverlapped;
    if (!op->in_flight) return;
    op->in_flight = false;
    op->completed = true;
    if (r->inflight_count > 0) r->inflight_count--;

    KeelNetSlot *s = slot_ptr_locked(r, op->slot_idx);
    if (s && s->gen == op->slot_gen && s->kind != KEEL_NET_FREE && s->kind != KEEL_NET_RETIRED) {
        iocp_slot_unlink_locked(s, op);
    } else {
        s = NULL;
    }

    if (op->orphaned) {
        iocp_op_free_locked(r, op);
        return;
    }

    op->transferred = entry->dwNumberOfBytesTransferred;
    op->win_err = 0;

    if (!s || s->fd == KEEL_INVALID_SOCK) {
        op->win_err = (DWORD)WSA_OPERATION_ABORTED;
    } else if (entry->Internal != 0) {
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
    if (tok && reactor_unlink_waiter_locked(r, tok, false)) {
        if (batch) {
            wake_batch_push(batch, tok);
        } else {
            keel_token_release(tok);
        }
    }
}

static void iocp_drain_nonblocking_locked(KeelReactor *r) {
    if (!r || r->iocp == NULL || r->inflight_count == 0) return;
    OVERLAPPED_ENTRY entries[64];
    ULONG count = 0;
    while (r->inflight_count > 0 &&
           GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, 0, FALSE)) {
        if (count == 0) break;
        for (ULONG i = 0; i < count; i++) {
            if (entries[i].lpCompletionKey == KEEL_IOCP_WAKE_KEY && entries[i].lpOverlapped == NULL) {
                continue;
            }
            iocp_handle_completion_locked(r, &entries[i], NULL);
        }
    }
}
#endif

/* Scoped per-invocation reset: only cancels waiters and connecting sockets
 * belonging to (rt, rt->call_gen). Never wipes executor-wide state of other shards. */
void keel_reactor_reset_call_state(KeelRt *rt) {
    if (!rt || !rt->exec || !rt->exec->reactor) return;
    KeelReactor *r = rt->exec->reactor;
    uint64_t cg = rt->call_gen;
    ReactorWakeBatch cancelled;
    wake_batch_init(&cancelled);

    keel_os_lock_acquire(r->lock);
    /* H2: Partition timers by (rt, cg) in one pass and rebuild min-heap in O(n) so
     * sift-up can never move an unexamined matching timer into an already-scanned index. */
    size_t kept = 0u;
    for (size_t ti = 0u; ti < r->timer_len; ti++) {
        KeelWaitToken *tok = r->timers[ti];
        if (tok && tok->owner_rt == rt && tok->call_gen == cg) {
            tok->linked = false;
            tok->reactor = NULL;
            tok->timer_heap_idx = SIZE_MAX;
            if (r->active_waiters > 0u) r->active_waiters--;
            wake_batch_push(&cancelled, tok);
        } else {
            r->timers[kept] = tok;
            if (tok) tok->timer_heap_idx = kept;
            kept++;
        }
    }
    if (kept != r->timer_len) {
        r->timer_len = kept;
        for (size_t i = kept / 2u; i > 0u; i--) {
            timer_heap_sift_down_locked(r, i - 1u);
        }
    }
    uint32_t max_idx = r->page_count * KEEL_REACTOR_SLOT_PAGE_SIZE;
    if (max_idx > KEEL_REACTOR_MAX_SLOTS + 1u) max_idx = KEEL_REACTOR_MAX_SLOTS + 1u;
    for (uint32_t i = 1u; i < max_idx; i++) {
        KeelNetSlot *s = slot_ptr_locked(r, i);
        if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED) continue;
        KeelWaitNode *n = s->read_head;
        while (n) {
            KeelWaitNode *next = n->next;
            KeelWaitToken *tok = n->token;
            if (tok && tok->owner_rt == rt && tok->call_gen == cg) {
                if (reactor_unlink_waiter_locked(r, tok, true)) {
                    wake_batch_push(&cancelled, tok);
                }
            }
            n = next;
        }
        n = s->write_head;
        while (n) {
            KeelWaitNode *next = n->next;
            KeelWaitToken *tok = n->token;
            if (tok && tok->owner_rt == rt && tok->call_gen == cg) {
                if (reactor_unlink_waiter_locked(r, tok, true)) {
                    wake_batch_push(&cancelled, tok);
                }
            }
            n = next;
        }
        if (s->kind == KEEL_NET_CONNECTING && s->owner_rt == rt && s->owner_call_gen == cg) {
            close_slot_detach_locked(r, i, &cancelled);
        } else if (s->kind != KEEL_NET_FREE && s->kind != KEEL_NET_RETIRED) {
            (void)reactor_update_interest_locked(r, i);
        }
    }
#if defined(KEEL_REACTOR_IOCP)
    /* M1: Unconditionally orphan matching (owner_rt, owner_call_gen) IOCP ops
     * using immutable ownership stored directly on KeelIocpOp at submission. */
    KeelIocpOp *op = r->all_ops_head;
    while (op) {
        KeelIocpOp *next = op->all_next;
        if (op->owner_rt == rt && op->owner_call_gen == cg) {
            op->token = NULL;
            op->orphaned = true;
            if (op->in_flight) {
                iocp_cancel_op_locked(r, op);
            } else {
                iocp_op_free_locked(r, op);
            }
        }
        op = next;
    }
    iocp_drain_nonblocking_locked(r);
#endif
    keel_os_lock_release(r->lock);

    if (cancelled.len > 0u) {
        keel_sched_q_external_dec(rt->exec, (uint64_t)cancelled.len);
        for (size_t i = 0; i < cancelled.len; i++) {
            keel_token_release(cancelled.items[i]);
        }
    }
    wake_batch_fini(&cancelled);
}

void keel_reactor_destroy(KeelRt *rt) {
    if (!rt) return;
    keel_reactor_reset_call_state(rt);
    rt->reactor = NULL;
}

/* Called exclusively during executor teardown after all worker & reactor threads joined. */
void keel_reactor_destroy_exec(KeelExecState *exec) {
    if (!exec || !exec->reactor) return;
    KeelReactor *r = exec->reactor;
    exec->reactor = NULL;

    while (r->timer_len > 0) {
        KeelWaitToken *tok = r->timers[0];
        r->timers[0] = r->timers[--r->timer_len];
        if (r->timer_len > 0) r->timers[0]->timer_heap_idx = 0;
        if (tok) {
            tok->linked = false;
            tok->reactor = NULL;
            tok->reactor_op = NULL;
            tok->timer_heap_idx = SIZE_MAX;
            keel_token_release(tok);
        }
    }

    uint32_t max_idx = r->page_count * KEEL_REACTOR_SLOT_PAGE_SIZE;
    if (max_idx > KEEL_REACTOR_MAX_SLOTS + 1u) max_idx = KEEL_REACTOR_MAX_SLOTS + 1u;
    for (uint32_t i = 1u; i < max_idx; i++) {
        KeelNetSlot *s = slot_ptr_locked(r, i);
        if (!s) continue;
        while (s->read_head) {
            KeelWaitNode *n = s->read_head;
            s->read_head = n->next;
            if (n->token) {
                n->token->linked = false;
                n->token->reactor = NULL;
                n->token->reactor_op = NULL;
                n->token->node = NULL;
                keel_token_release(n->token);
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
                keel_token_release(n->token);
            }
            free(n);
        }
#if defined(KEEL_REACTOR_IOCP)
        reactor_disarm_for_close_locked(r, i);
#endif
        if (s->fd != KEEL_INVALID_SOCK) {
            keel_sock_close(s->fd);
            s->fd = KEEL_INVALID_SOCK;
        }
        s->kind = (uint8_t)KEEL_NET_FREE;
    }

#if defined(KEEL_REACTOR_KQUEUE)
    if (r->backend_fd >= 0) close(r->backend_fd);
#elif defined(KEEL_REACTOR_EPOLL)
    if (r->wake_fd >= 0) close(r->wake_fd);
    if (r->backend_fd >= 0) close(r->backend_fd);
#elif defined(KEEL_REACTOR_IOCP)
    KeelIocpOp *op = r->all_ops_head;
    while (op) {
        KeelIocpOp *next = op->all_next;
        op->token = NULL;
        op->orphaned = true;
        if (op->in_flight) {
            iocp_cancel_op_locked(r, op);
        } else {
            iocp_op_free_locked(r, op);
        }
        op = next;
    }
    /* Drain EVERY in-flight OVERLAPPED completion before closing IOCP/WSACleanup/free. */
    while (r->iocp != NULL && r->inflight_count > 0) {
        OVERLAPPED_ENTRY entries[64];
        ULONG count = 0;
        BOOL ok = GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, 1000, FALSE);
        if (ok) {
            for (ULONG i = 0; i < count; i++) {
                if (entries[i].lpCompletionKey == KEEL_IOCP_WAKE_KEY &&
                    entries[i].lpOverlapped == NULL) {
                    continue;
                }
                iocp_handle_completion_locked(r, &entries[i], NULL);
            }
        } else {
            DWORD err = GetLastError();
            if (err == WAIT_TIMEOUT) {
                for (KeelIocpOp *rem = r->all_ops_head; rem; rem = rem->all_next) {
                    if (rem->in_flight) iocp_cancel_op_locked(r, rem);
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
    if (r->iocp != NULL) {
        CloseHandle(r->iocp);
        r->iocp = NULL;
    }
    if (r->wsa_started) WSACleanup();
#else
    if (r->wake_pipe[0] >= 0) close(r->wake_pipe[0]);
    if (r->wake_pipe[1] >= 0) close(r->wake_pipe[1]);
#endif

    for (uint32_t p = 0; p < r->page_count; p++) {
        free(r->slot_pages[p]);
        r->slot_pages[p] = NULL;
    }
    free(r->timers);
    keel_os_lock_free(r->lock);
    free(r);
}

size_t keel_reactor_active_waiters_exec(const KeelExecState *exec) {
    if (!exec || !exec->reactor) return 0u;
    KeelReactor *r = exec->reactor;
    keel_os_lock_acquire(r->lock);
    size_t n = r->active_waiters;
    keel_os_lock_release(r->lock);
    return n;
}

bool keel_reactor_has_waiters_exec(const KeelExecState *exec) {
    return keel_reactor_active_waiters_exec(exec) > 0u;
}

bool keel_reactor_has_waiters(const KeelRt *rt) {
    return rt ? keel_reactor_has_waiters_exec(rt->exec) : false;
}

static size_t expire_due_timers_locked(KeelReactor *r, ReactorWakeBatch *batch) {
    uint64_t now = monotonic_ms(r);
    size_t fired = 0u;
    while (r->timer_len > 0 && r->timers[0]->timer_deadline_ms <= now) {
        KeelWaitToken *tok = r->timers[0];
        if (reactor_unlink_waiter_locked(r, tok, false)) {
            wake_batch_push(batch, tok);
            fired++;
        } else {
            break;
        }
    }
    return fired;
}

static void reactor_poll_once(KeelExecState *exec, KeelReactor *r, int timeout_ms, bool dedicated_thread) {
    if (!exec || !r) return;
    ReactorWakeBatch woken;
    wake_batch_init(&woken);

    keel_os_lock_acquire(r->lock);
    size_t pre_fired = expire_due_timers_locked(r, &woken);
    int eff = timeout_ms;
    if (timeout_ms == 0 || pre_fired > 0u) {
        eff = 0;
    } else if (r->timer_len > 0) {
        uint64_t now = monotonic_ms(r);
        uint64_t dl = r->timers[0]->timer_deadline_ms;
        uint64_t delta = (dl <= now) ? 0ULL : (dl - now);
        int clamped = (delta > (uint64_t)INT_MAX) ? INT_MAX : (int)delta;
        if (eff < 0 || clamped < eff) eff = clamped;
    }
#if defined(KEEL_REACTOR_POLL)
    size_t poll_cap = 0;
    struct pollfd stack_pfds[65];
    uint32_t stack_pidx[65];
    uint32_t stack_pgen[65];
    struct pollfd *pfds = stack_pfds;
    uint32_t *pidx = stack_pidx;
    uint32_t *pgen = stack_pgen;
    pfds[0].fd = r->wake_pipe[0];
    pfds[0].events = POLLIN;
    pfds[0].revents = 0;
    pidx[0] = 0u;
    pgen[0] = 0u;
    size_t k = 1u;
    uint32_t max_idx = r->page_count * KEEL_REACTOR_SLOT_PAGE_SIZE;
    if (max_idx > KEEL_REACTOR_MAX_SLOTS + 1u) max_idx = KEEL_REACTOR_MAX_SLOTS + 1u;
    for (uint32_t i = 1u; i < max_idx; i++) {
        KeelNetSlot *s = slot_ptr_locked(r, i);
        if (s && s->kind != KEEL_NET_FREE && s->kind != KEEL_NET_RETIRED &&
            s->fd != KEEL_INVALID_SOCK && (s->read_head != NULL || s->write_head != NULL)) {
            poll_cap++;
        }
    }
    bool poll_truncated = false;
    if (poll_cap > 64u) {
        struct pollfd *hp = (struct pollfd *)calloc(poll_cap + 1u, sizeof(struct pollfd));
        uint32_t *hi = (uint32_t *)calloc(poll_cap + 1u, sizeof(uint32_t));
        uint32_t *hg = (uint32_t *)calloc(poll_cap + 1u, sizeof(uint32_t));
        if (hp && hi && hg) {
            hp[0] = pfds[0];
            pfds = hp;
            pidx = hi;
            pgen = hg;
        } else {
            free(hp);
            free(hi);
            free(hg);
            poll_cap = 64u;
            poll_truncated = true;
            /* H4: Never enter infinite poll with an incomplete snapshot; rotate cursor. */
            if (eff < 0 || eff > 5) eff = 5;
        }
    }
    uint32_t scan_span = (max_idx > 1u) ? (max_idx - 1u) : 0u;
    uint32_t start_off = (poll_truncated && scan_span > 0u) ? (r->poll_cursor % scan_span) : 0u;
    if (poll_truncated && scan_span > 0u) {
        r->poll_cursor = (start_off + 64u) % scan_span;
    }
    for (uint32_t step = 0u; step < scan_span && k <= poll_cap; step++) {
        uint32_t i = 1u + ((start_off + step) % scan_span);
        KeelNetSlot *s = slot_ptr_locked(r, i);
        if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED ||
            s->fd == KEEL_INVALID_SOCK) {
            continue;
        }
        if (s->read_head == NULL && s->write_head == NULL) continue;
        pfds[k].fd = s->fd;
        pfds[k].events = 0;
        pfds[k].revents = 0;
        if (s->read_head != NULL) pfds[k].events |= POLLIN;
        if (s->write_head != NULL) pfds[k].events |= POLLOUT;
        pidx[k] = i;
        pgen[k] = s->gen;
        k++;
    }
#endif
    keel_os_lock_release(r->lock);

    if (woken.len > 0u) {
        wake_batch_dispatch_unlocked(exec, &woken);
        eff = 0;
    }

    if (dedicated_thread && eff != 0) {
        /* Re-check stop flag & quiescence before entering blocking OS wait. */
        keel_os_lock_acquire(exec->sched_lock);
        bool stop_now = (exec->reactor_stop != 0u);
        bool has_cand = (exec->q_candidate_epoch != 0u && exec->reactor_ack_epoch != exec->q_candidate_epoch);
        keel_os_lock_release(exec->sched_lock);
        if (stop_now || has_cand) eff = 0;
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
        keel_os_lock_acquire(r->lock);
        for (int i = 0; i < n; i++) {
            if (events[i].filter == EVFILT_USER && events[i].ident == KEEL_KQUEUE_WAKE_IDENT) {
                continue;
            }
#if UINTPTR_MAX == UINT64_MAX
            uint64_t tag = (uint64_t)(uintptr_t)events[i].udata;
            uint32_t sidx = (uint32_t)(tag & 0xFFFFFFULL);
            uint32_t sgen = (uint32_t)(tag >> 24);
#else
            uint32_t sidx = (uint32_t)(uintptr_t)events[i].udata;
            uint32_t sgen = 0u;
#endif
            KeelNetSlot *s = slot_ptr_locked(r, sidx);
            if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED) continue;
#if UINTPTR_MAX == UINT64_MAX
            if (s->gen != sgen) continue;
#endif
            bool is_err = (events[i].flags & (EV_EOF | EV_ERROR)) != 0;
            bool wr_read = (events[i].filter == EVFILT_READ) || is_err;
            bool wr_write = (events[i].filter == EVFILT_WRITE) || is_err;
            detach_slot_waiters_locked(r, s, wr_read, wr_write, &woken);
        }
        keel_os_lock_release(r->lock);
    }
#elif defined(KEEL_REACTOR_EPOLL)
    struct epoll_event events[64];
    int n = epoll_wait(r->backend_fd, events, 64, eff);
    if (n > 0) {
        bool drain_wake = false;
        keel_os_lock_acquire(r->lock);
        for (int i = 0; i < n; i++) {
            uint64_t tag = events[i].data.u64;
            if (tag == KEEL_EPOLL_WAKE_TAG) {
                drain_wake = true;
                continue;
            }
            uint32_t sidx = (uint32_t)(tag & 0xFFFFFFFFULL);
            uint32_t sgen = (uint32_t)(tag >> 32);
            KeelNetSlot *s = slot_ptr_locked(r, sidx);
            if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED || s->gen != sgen) {
                continue;
            }
            uint32_t ev = events[i].events;
            bool wr_read = (ev & (EPOLLIN | EPOLLRDHUP | EPOLLERR | EPOLLHUP)) != 0;
            bool wr_write = (ev & (EPOLLOUT | EPOLLERR | EPOLLHUP)) != 0;
            detach_slot_waiters_locked(r, s, wr_read, wr_write, &woken);
        }
        keel_os_lock_release(r->lock);
        if (drain_wake && r->wake_fd >= 0) {
            uint64_t cnt = 0;
            while (read(r->wake_fd, &cnt, sizeof(cnt)) > 0) {}
        }
    }
#elif defined(KEEL_REACTOR_IOCP)
    /* Always wait in GetQueuedCompletionStatusEx (never uninterruptible Sleep),
     * so PostQueuedCompletionStatus(KEEL_IOCP_WAKE_KEY) immediately interrupts timer waits. */
    DWORD wait_ms = (eff < 0) ? INFINITE : (DWORD)eff;
    OVERLAPPED_ENTRY entries[64];
    ULONG count = 0;
    if (GetQueuedCompletionStatusEx(r->iocp, entries, 64, &count, wait_ms, FALSE) && count > 0) {
        keel_os_lock_acquire(r->lock);
        for (ULONG i = 0; i < count; i++) {
            if (entries[i].lpCompletionKey == KEEL_IOCP_WAKE_KEY &&
                entries[i].lpOverlapped == NULL) {
                continue;
            }
            iocp_handle_completion_locked(r, &entries[i], &woken);
        }
        keel_os_lock_release(r->lock);
    }
#else
    int pr = poll(pfds, (nfds_t)k, eff);
    if (pr > 0) {
        if ((pfds[0].revents & POLLIN) != 0) {
            uint8_t sink[64];
            while (read(r->wake_pipe[0], sink, sizeof(sink)) > 0) {}
        }
        keel_os_lock_acquire(r->lock);
        for (size_t i = 1u; i < k; i++) {
            short rev = pfds[i].revents;
            if (rev == 0) continue;
            KeelNetSlot *s = slot_ptr_locked(r, pidx[i]);
            if (!s || s->kind == KEEL_NET_FREE || s->kind == KEEL_NET_RETIRED || s->gen != pgen[i]) {
                continue;
            }
            bool is_err = (rev & (POLLERR | POLLHUP | POLLNVAL)) != 0;
            detach_slot_waiters_locked(r, s, ((rev & POLLIN) != 0) || is_err,
                                       ((rev & POLLOUT) != 0) || is_err, &woken);
        }
        keel_os_lock_release(r->lock);
    }
    if (pfds != stack_pfds) free(pfds);
    if (pidx != stack_pidx) free(pidx);
    if (pgen != stack_pgen) free(pgen);
#endif

    keel_os_lock_acquire(r->lock);
    (void)expire_due_timers_locked(r, &woken);
    keel_os_lock_release(r->lock);

    wake_batch_dispatch_unlocked(exec, &woken);
    wake_batch_fini(&woken);
}

void keel_reactor_poll(KeelRt *rt, int timeout_ms) {
    if (!rt || !rt->exec || !rt->exec->reactor) return;
    int eff = (timeout_ms == 0 || rt->ready_len > 0u) ? 0 : timeout_ms;
    reactor_poll_once(rt->exec, rt->exec->reactor, eff, false);
}

void keel_reactor_thread_main(KeelExecState *exec) {
    if (!exec || !exec->reactor) return;
    KeelReactor *r = exec->reactor;
    for (;;) {
        keel_os_lock_acquire(exec->sched_lock);
        bool stop = (exec->reactor_stop != 0u);
        keel_os_lock_release(exec->sched_lock);
        if (stop) break;

        reactor_poll_once(exec, r, -1, true);
        keel_sched_q_reactor_idle_check(exec);
    }
}

/* ============================================================================
 * Address & Result Helpers (No r->lock held when allocating GC objects)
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

static KeelVal make_accepted_result(KeelRt *rt, int64_t cid, bool has_peer,
                                    const struct sockaddr_storage *peer) {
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

/* ============================================================================
 * Parking Helpers (Locked Registration + External Quiescence Credit)
 * ============================================================================ */

#if defined(KEEL_REACTOR_IOCP)
static bool park_on_iocp_op_locked(KeelRt *rt, KeelReactor *r, uint32_t slot_idx,
                                   bool for_write, KeelIocpOp *op, KeelWaitToken **out_tok) {
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS) return false;
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
    if (!s) return false;
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) {
        if (tok) { keel_atomic_store_u32(&tok->refs, 1u); keel_token_release_on(rt, tok); }
        keel_wait_node_free_on(rt, node);
        return false;
    }
    tok->kind = for_write ? KEEL_WAIT_NET_WRITE : KEEL_WAIT_NET_READ;
    keel_atomic_store_u32(&tok->refs, 2u); /* 1: task->active_wait, 1: reactor slot */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->reactor_slot = slot_idx;
    tok->reactor_slot_gen = s->gen;
    tok->timer_heap_idx = SIZE_MAX;
    tok->node = node;
    tok->reactor_op = op;
    node->token = tok;
    op->token = tok;

    if (for_write) net_list_append(&s->write_head, &s->write_tail, node);
    else net_list_append(&s->read_head, &s->read_tail, node);
    r->active_waiters++;
    *out_tok = tok;
    return true;
}
#else
static bool park_on_slot_locked(KeelRt *rt, KeelReactor *r, uint32_t slot_idx,
                                bool for_write, KeelWaitToken **out_tok) {
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS) return false;
    KeelNetSlot *s = slot_ptr_locked(r, slot_idx);
    if (!s) return false;
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    KeelWaitNode *node = keel_wait_node_alloc(rt);
    if (!tok || !node) {
        if (tok) { keel_atomic_store_u32(&tok->refs, 1u); keel_token_release_on(rt, tok); }
        keel_wait_node_free_on(rt, node);
        return false;
    }
    tok->kind = for_write ? KEEL_WAIT_NET_WRITE : KEEL_WAIT_NET_READ;
    keel_atomic_store_u32(&tok->refs, 2u); /* 1: task->active_wait, 1: reactor slot */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->reactor_slot = slot_idx;
    tok->reactor_slot_gen = s->gen;
    tok->timer_heap_idx = SIZE_MAX;
    tok->node = node;
    node->token = tok;

    if (for_write) net_list_append(&s->write_head, &s->write_tail, node);
    else net_list_append(&s->read_head, &s->read_tail, node);
    r->active_waiters++;
    if (!reactor_update_interest_locked(r, slot_idx)) {
        (void)reactor_unlink_waiter_locked(r, tok, false);
        keel_atomic_store_u32(&tok->refs, 1u);
        keel_token_release_on(rt, tok);
        return false;
    }
    *out_tok = tok;
    return true;
}
#endif

static bool park_on_timer(KeelRt *rt, KeelReactor *r, uint64_t deadline_ms) {
    KeelObjTask *task = rt->current_task;
    KeelWaitToken *tok = keel_token_alloc(rt);
    if (!tok) return false;

    /* H1: Reserve external quiescence credit strictly BEFORE publishing timer under r->lock. */
    keel_sched_q_external_inc(rt->exec);
    bool should_wake_reactor = false;
    keel_os_lock_acquire(r->lock);
    if (r->active_waiters >= KEEL_REACTOR_MAX_WAITERS || r->timer_len >= KEEL_REACTOR_MAX_TIMERS) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_atomic_store_u32(&tok->refs, 1u);
        keel_token_release_on(rt, tok);
        return false;
    }
    bool was_empty = (r->timer_len == 0u);
    uint64_t prev_earliest = was_empty ? UINT64_MAX : r->timers[0]->timer_deadline_ms;
    tok->kind = KEEL_WAIT_TIMER;
    keel_atomic_store_u32(&tok->refs, 2u); /* 1: task->active_wait, 1: timer heap */
    keel_atomic_store_u32(&tok->state, (uint32_t)KEEL_WAIT_STATE_WAITING);
    keel_atomic_store_u32(&tok->runnable, 0u);
    tok->linked = true;
    tok->task = task;
    tok->reactor = r;
    tok->timer_deadline_ms = deadline_ms;
    tok->timer_seq = r->next_timer_seq++;
    tok->timer_heap_idx = SIZE_MAX;

    if (!timer_heap_push_locked(r, tok)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_atomic_store_u32(&tok->refs, 1u);
        keel_token_release_on(rt, tok);
        return false;
    }
    r->active_waiters++;
    if (was_empty || deadline_ms < prev_earliest) should_wake_reactor = true;
    keel_os_lock_release(r->lock);

    if (should_wake_reactor) keel_reactor_wake(r);
    keel_sched_park_token(rt, task, tok);
    return true;
}

#if defined(KEEL_REACTOR_IOCP)
/* ============================================================================
 * Windows IOCP Overlapped Submissions (Locked, Zero GC Under r->lock)
 * ============================================================================ */

static KeelVal iocp_finish_accepted_sock(KeelRt *rt, KeelReactor *r, keel_sock_t cfd,
                                         bool has_peer, const struct sockaddr_storage *peer) {
    ReactorWakeBatch wakes;
    wake_batch_init(&wakes);
    int64_t cid = 0;

    keel_os_lock_acquire(r->lock);
    uint32_t csidx = 0u;
    cid = alloc_slot_locked(r, rt, KEEL_NET_STREAM, cfd, &csidx);
    if (cid == 0) {
        keel_os_lock_release(r->lock);
        wake_batch_fini(&wakes);
        keel_sock_close(cfd);
        return make_result_err(rt, "io error");
    }
    KeelNetSlot *cs = slot_ptr_locked(r, csidx);
    cs->family = (has_peer && peer->ss_family == AF_INET6) ? AF_INET6 : AF_INET;
    if (!iocp_bind_slot_locked(r, csidx)) {
        close_slot_detach_locked(r, csidx, &wakes);
        keel_os_lock_release(r->lock);
        wake_batch_dispatch_unlocked(rt->exec, &wakes);
        wake_batch_fini(&wakes);
        return make_result_err(rt, "io error");
    }
    keel_os_lock_release(r->lock);
    wake_batch_fini(&wakes);
    return make_accepted_result(rt, cid, has_peer, peer);
}

static bool iocp_submit_accept(KeelRt *rt, KeelReactor *r, int64_t handle_id,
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
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    if (!iocp_bind_slot_locked(r, sidx) || !iocp_ensure_accept_fns_locked(r, s->fd, s->family)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_sock_t cfd = iocp_create_socket(s->family);
    if (cfd == KEEL_INVALID_SOCK) {
        int e = keel_sock_errno();
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, map_sock_error(e));
        return false;
    }
    KeelIocpOp *op = iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_ACCEPT);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_sock_close(cfd);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    op->accept_sock = cfd;
    if (!iocp_op_alloc_buf_locked(r, op, (size_t)(2u * KEEL_IOCP_ADDR_STRIDE), true)) {
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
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
        if (setsockopt(op->accept_sock, SOL_SOCKET, SO_UPDATE_ACCEPT_CONTEXT,
                       (const char *)&s->fd, (int)sizeof(s->fd)) != 0) {
            int e = WSAGetLastError();
            iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = make_result_err(rt, map_sock_error(e));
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
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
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
            iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append_locked(s, op);
    if (!park_on_iocp_op_locked(rt, r, sidx, false, op, &parked_tok)) {
        op->orphaned = true;
        iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}

static bool iocp_submit_connect(KeelRt *rt, KeelReactor *r,
                                const struct sockaddr_storage *ss, socklen_t slen, int family,
                                KeelVal *out_done_res, int64_t *out_hid, KeelIocpOp **out_op) {
    keel_sock_t fd = iocp_create_socket(family);
    if (fd == KEEL_INVALID_SOCK) {
        *out_done_res = make_result_err(rt, map_sock_error(keel_sock_errno()));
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
        *out_done_res = make_result_err(rt, map_sock_error(e));
        return false;
    }

    ReactorWakeBatch wakes;
    wake_batch_init(&wakes);
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering op. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    int64_t hid = alloc_slot_locked(r, rt, KEEL_NET_CONNECTING, fd, &sidx);
    if (hid == 0) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        wake_batch_fini(&wakes);
        keel_sock_close(fd);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    KeelNetSlot *s = slot_ptr_locked(r, sidx);
    s->family = family;
    if (!iocp_bind_slot_locked(r, sidx) || !iocp_ensure_connect_fn_locked(r, fd, family)) {
        close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        wake_batch_dispatch_unlocked(rt->exec, &wakes);
        wake_batch_fini(&wakes);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    KeelIocpOp *op = iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_CONNECT);
    if (!op) {
        close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        wake_batch_dispatch_unlocked(rt->exec, &wakes);
        wake_batch_fini(&wakes);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }

    int fam_idx = (family == AF_INET6) ? 1 : 0;
    DWORD bytes_xfer = 0;
    BOOL ok = r->fn_connectex[fam_idx](
        fd, (const struct sockaddr *)ss, (int)slen, NULL, 0, &bytes_xfer, &op->ov);
    if (ok && s->skip_iocp_on_success) {
        iocp_op_free_locked(r, op);
        if (setsockopt(fd, SOL_SOCKET, SO_UPDATE_CONNECT_CONTEXT, NULL, 0) != 0) {
            int e = WSAGetLastError();
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
        s->kind = (uint8_t)KEEL_NET_STREAM;
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        wake_batch_fini(&wakes);
        *out_done_res = make_result_ok_val(rt, keel_val_int(hid));
        return false;
    }
    if (!ok) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free_locked(r, op);
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append_locked(s, op);
    if (!park_on_iocp_op_locked(rt, r, sidx, true, op, &parked_tok)) {
        op->orphaned = true;
        iocp_cancel_op_locked(r, op);
        close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        wake_batch_dispatch_unlocked(rt->exec, &wakes);
        wake_batch_fini(&wakes);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);
    wake_batch_fini(&wakes);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_hid = hid;
    *out_op = op;
    return true;
}

static bool iocp_submit_read(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                             KeelVal *out_done_res, KeelIocpOp **out_op) {
    if (max_bytes <= 0) {
        *out_done_res = make_result_err(rt, "invalid argument");
        return false;
    }
    const char *err_tag = NULL;
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering op. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    if (!iocp_bind_slot_locked(r, sidx)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    size_t cap = ((uint64_t)max_bytes > KEEL_NET_MAX_READ_BYTES)
                     ? KEEL_NET_MAX_READ_BYTES
                     : (size_t)max_bytes;
    KeelIocpOp *op = iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_READ);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    if (!iocp_op_alloc_buf_locked(r, op, cap, false)) {
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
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
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);

        size_t mark = rt->temp_root_count;
        KeelObjBytes *bs = keel_alloc_bytes_copy(rt, copy_buf, nbytes);
        if (free_copy) free(copy_buf);
        size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
        *out_done_res = make_result_ok_rooted(rt, r_bs);
        keel_gc_root_pop(rt, mark);
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append_locked(s, op);
    if (!park_on_iocp_op_locked(rt, r, sidx, false, op, &parked_tok)) {
        op->orphaned = true;
        iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}

static bool iocp_submit_write(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                              KeelVal *out_done_res, KeelIocpOp **out_op) {
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_done_res = make_result_err(rt, "invalid argument");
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
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, err_tag);
        return false;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "invalid handle");
        return false;
    }
    if (to_send == 0u) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_ok_val(rt, keel_val_int(0));
        return false;
    }
    if (!iocp_bind_slot_locked(r, sidx)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    KeelIocpOp *op = iocp_op_alloc_locked(r, rt, sidx, s->gen, KEEL_NET_OP_WRITE);
    if (!op) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    if (!iocp_op_alloc_buf_locked(r, op, to_send, false)) {
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    memcpy(op->buf, src, to_send);
    op->wsabuf.buf = (CHAR *)op->buf;
    op->wsabuf.len = (ULONG)to_send;

    DWORD bytes_xfer = 0;
    int rc = WSASend(s->fd, &op->wsabuf, 1, &bytes_xfer, 0, &op->ov, NULL);
    if (rc == 0 && s->skip_iocp_on_success) {
        iocp_op_free_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_ok_val(rt, keel_val_int((int64_t)bytes_xfer));
        return false;
    }
    if (rc == SOCKET_ERROR) {
        int e = WSAGetLastError();
        if (e != WSA_IO_PENDING) {
            iocp_op_free_locked(r, op);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            *out_done_res = make_result_err(rt, map_sock_error(e));
            return false;
        }
    }
    op->in_flight = true;
    r->inflight_count++;
    iocp_slot_append_locked(s, op);
    if (!park_on_iocp_op_locked(rt, r, sidx, true, op, &parked_tok)) {
        op->orphaned = true;
        iocp_cancel_op_locked(r, op);
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_done_res = make_result_err(rt, "io error");
        return false;
    }
    keel_os_lock_release(r->lock);

    keel_sched_park_token(rt, rt->current_task, parked_tok);
    *out_op = op;
    return true;
}
#else
/* ============================================================================
 * POSIX Non-Blocking Operation Attempts (Atomic Try + Park Under r->lock)
 * Returns: 1 = completed (out_res filled), 0 = parked on reactor (external credited)
 * ============================================================================ */

static int try_accept_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal *out_res) {
    const char *err_tag = NULL;
    struct sockaddr_storage peer;
    socklen_t peer_len = (socklen_t)sizeof(peer);
    int64_t cid = 0;
    KeelWaitToken *parked_tok = NULL;

    /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering waiter. */
    keel_sched_q_external_inc(rt->exec);
    keel_os_lock_acquire(r->lock);
    uint32_t sidx = 0u;
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_LISTENER) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = make_result_err(rt, "invalid handle");
        return 1;
    }
    keel_sock_t cfd = KEEL_INVALID_SOCK;
    for (;;) {
        peer_len = (socklen_t)sizeof(peer);
        cfd = accept(s->fd, (struct sockaddr *)&peer, &peer_len);
        if (cfd != KEEL_INVALID_SOCK) break;
        int e = keel_sock_errno();
        if (e == EINTR) continue;
        if (is_wouldblock_err(e)) {
            bool ok = park_on_slot_locked(rt, r, sidx, false, &parked_tok);
            keel_os_lock_release(r->lock);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = make_result_err(rt, "io error");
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
        *out_res = make_result_err(rt, map_sock_error(e));
        return 1;
    }
    if (!set_socket_nonblock_cloexec(cfd)) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_sock_close(cfd);
        *out_res = make_result_err(rt, "io error");
        return 1;
    }
    cid = alloc_slot_locked(r, rt, KEEL_NET_STREAM, cfd, NULL);
    keel_os_lock_release(r->lock);
    keel_sched_q_external_dec(rt->exec, 1u);
    if (cid == 0) {
        keel_sock_close(cfd);
        *out_res = make_result_err(rt, "io error");
        return 1;
    }
    *out_res = make_accepted_result(rt, cid, true, &peer);
    return 1;
}

static int try_read_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, int64_t max_bytes,
                            KeelVal *out_res) {
    if (max_bytes <= 0) {
        *out_res = make_result_err(rt, "invalid argument");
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
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        if (buf != stack_buf) free(buf);
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        if (buf != stack_buf) free(buf);
        *out_res = make_result_err(rt, "invalid handle");
        return 1;
    }
    do {
        n = recv(s->fd, buf, cap, 0);
    } while (n < 0 && errno == EINTR);
    if (n < 0) {
        err_no = keel_sock_errno();
        if (is_wouldblock_err(err_no)) {
            bool ok = park_on_slot_locked(rt, r, sidx, false, &parked_tok);
            keel_os_lock_release(r->lock);
            if (buf != stack_buf) free(buf);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = make_result_err(rt, "io error");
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
        *out_res = make_result_err(rt, map_sock_error(err_no));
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

static int try_write_or_park(KeelRt *rt, KeelReactor *r, int64_t handle_id, KeelVal bytes_val,
                             KeelVal *out_res) {
    KeelObjBytes *bs = (KeelObjBytes *)keel_val_as_obj(bytes_val);
    if (!bs || bs->hdr.kind != KEEL_OBJ_BYTES) {
        *out_res = make_result_err(rt, "invalid argument");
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
    KeelNetSlot *s = lookup_slot_locked(r, handle_id, &sidx, &err_tag);
    if (!s) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = make_result_err(rt, err_tag);
        return 1;
    }
    if (s->kind != KEEL_NET_STREAM) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = make_result_err(rt, "invalid handle");
        return 1;
    }
    if (len == 0u) {
        keel_os_lock_release(r->lock);
        keel_sched_q_external_dec(rt->exec, 1u);
        *out_res = make_result_ok_val(rt, keel_val_int(0));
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
        if (is_wouldblock_err(err_no)) {
            bool ok = park_on_slot_locked(rt, r, sidx, true, &parked_tok);
            keel_os_lock_release(r->lock);
            if (!ok) {
                keel_sched_q_external_dec(rt->exec, 1u);
                *out_res = make_result_err(rt, "io error");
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
        *out_res = make_result_err(rt, map_sock_error(err_no));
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
    if (rt->current_task && rt->current_task->pending_cancel) {
        KeelObjFailure *reason = rt->current_task->pending_cancel;
        rt->current_task->pending_cancel = NULL;
        rt->current_task->pending_panic = reason;
        keel_gc_write_barrier_obj(rt, &rt->current_task->hdr, &reason->hdr);
        return KEEL_STEP_PANICKED;
    }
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
        ReactorWakeBatch wakes;
        wake_batch_init(&wakes);
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        if (!iop) {
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, "io error");
            return KEEL_STEP_DONE;
        }
        keel_os_lock_acquire(r->lock);
        if (iop->in_flight) {
            iop->orphaned = true;
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        DWORD win_err = iop->win_err;
        iocp_op_free_locked(r, iop);
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        KeelNetSlot *s = lookup_slot_locked(r, hid, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, err_tag);
            return KEEL_STEP_DONE;
        }
        if (s->kind != KEEL_NET_CONNECTING) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (win_err != 0) {
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        s->kind = (uint8_t)KEEL_NET_STREAM;
        keel_os_lock_release(r->lock);
        wake_batch_fini(&wakes);
        f->hdr.result = make_result_ok_val(rt, keel_val_int(hid));
        return KEEL_STEP_DONE;
#else
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        int so_err = 0;
        int get_err = 0;
        keel_os_lock_acquire(r->lock);
        KeelNetSlot *s = lookup_slot_locked(r, hid, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, err_tag);
            return KEEL_STEP_DONE;
        }
        if (s->kind != KEEL_NET_CONNECTING) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        socklen_t optlen = (socklen_t)sizeof(so_err);
        if (getsockopt(s->fd, SOL_SOCKET, SO_ERROR, (char *)&so_err, &optlen) != 0) {
            get_err = keel_sock_errno();
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, map_sock_error(get_err));
            return KEEL_STEP_DONE;
        }
        if (so_err != 0) {
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            f->hdr.result = make_result_err(rt, map_sock_error(so_err));
            return KEEL_STEP_DONE;
        }
        s->kind = (uint8_t)KEEL_NET_STREAM;
        keel_os_lock_release(r->lock);
        wake_batch_fini(&wakes);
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
        keel_os_lock_acquire(r->lock);
        if (iop->in_flight) {
            iop->orphaned = true;
            keel_os_lock_release(r->lock);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (iop->win_err != 0 || iop->accept_sock == KEEL_INVALID_SOCK) {
            DWORD win_err = iop->win_err;
            iocp_op_free_locked(r, iop);
            keel_os_lock_release(r->lock);
            f->hdr.result = make_result_err(rt, win_err ? map_sock_error((int)win_err) : "closed");
            return KEEL_STEP_DONE;
        }
        keel_sock_t cfd = iop->accept_sock;
        iop->accept_sock = KEEL_INVALID_SOCK;
        bool has_peer = iop->has_peer_addr;
        struct sockaddr_storage peer = iop->peer_addr;
        iocp_op_free_locked(r, iop);
        keel_os_lock_release(r->lock);
        f->hdr.result = iocp_finish_accepted_sock(rt, r, cfd, has_peer, &peer);
        return KEEL_STEP_DONE;
#else
        KeelVal res = keel_val_unit();
        if (try_accept_or_park(rt, r, f->hdr.slots[0].payload, &res)) {
            f->hdr.result = res;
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
        keel_os_lock_acquire(r->lock);
        if (iop->in_flight) {
            iop->orphaned = true;
            keel_os_lock_release(r->lock);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        if (iop->win_err != 0) {
            DWORD win_err = iop->win_err;
            iocp_op_free_locked(r, iop);
            keel_os_lock_release(r->lock);
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        size_t nbytes = (size_t)iop->transferred;
        uint8_t stack_copy[4096];
        uint8_t *copy_buf = stack_copy;
        if (nbytes > sizeof(stack_copy)) {
            copy_buf = (uint8_t *)malloc(nbytes);
            if (!copy_buf) {
                iocp_op_free_locked(r, iop);
                keel_os_lock_release(r->lock);
                f->hdr.result = make_result_err(rt, "io error");
                return KEEL_STEP_DONE;
            }
        }
        if (nbytes > 0 && iop->buf) memcpy(copy_buf, iop->buf, nbytes);
        iocp_op_free_locked(r, iop);
        keel_os_lock_release(r->lock);

        size_t mark = rt->temp_root_count;
        KeelObjBytes *bs = keel_alloc_bytes_copy(rt, copy_buf, nbytes);
        if (copy_buf != stack_copy) free(copy_buf);
        size_t r_bs = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
        f->hdr.result = make_result_ok_rooted(rt, r_bs);
        keel_gc_root_pop(rt, mark);
        return KEEL_STEP_DONE;
#else
        KeelVal res = keel_val_unit();
        if (try_read_or_park(rt, r, f->hdr.slots[0].payload, f->hdr.slots[1].payload, &res)) {
            f->hdr.result = res;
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
        keel_os_lock_acquire(r->lock);
        if (iop->in_flight) {
            iop->orphaned = true;
            keel_os_lock_release(r->lock);
            f->hdr.result = make_result_err(rt, "closed");
            return KEEL_STEP_DONE;
        }
        DWORD win_err = iop->win_err;
        DWORD xfer = iop->transferred;
        iocp_op_free_locked(r, iop);
        keel_os_lock_release(r->lock);
        if (win_err != 0) {
            f->hdr.result = make_result_err(rt, map_sock_error((int)win_err));
            return KEEL_STEP_DONE;
        }
        f->hdr.result = make_result_ok_val(rt, keel_val_int((int64_t)xfer));
        return KEEL_STEP_DONE;
#else
        KeelVal res = keel_val_unit();
        if (try_write_or_park(rt, r, f->hdr.slots[0].payload, f->hdr.slots[1], &res)) {
            f->hdr.result = res;
            return KEEL_STEP_DONE;
        }
        return KEEL_STEP_SUSPENDED;
#endif
    }
    return keel_raise_fatal_span_id(rt, "invalid verified IR: Async_io_op", f->last_span);
}

void keel_reactor_cont_on_panic(KeelRt *rt, KeelFrame *f) {
    if (!rt || !rt->exec || !rt->exec->reactor || !f) return;
    KeelReactor *r = rt->exec->reactor;
    KeelNetOpKind kind = (KeelNetOpKind)f->cont_aux0;
    ReactorWakeBatch wakes;
    wake_batch_init(&wakes);
    KeelWaitToken *unlinked_tok = NULL;

    keel_os_lock_acquire(r->lock);
#if defined(KEEL_REACTOR_IOCP)
    if (kind != KEEL_NET_OP_SLEEP && f->cont_i64 != 0) {
        KeelIocpOp *iop = (KeelIocpOp *)(uintptr_t)f->cont_i64;
        f->cont_i64 = 0;
        iop->orphaned = true;
        if (iop->token) {
            KeelWaitToken *tok = iop->token;
            if (reactor_unlink_waiter_locked(r, tok, true)) {
                unlinked_tok = tok;
            }
        }
        if (iop->in_flight) {
            iocp_cancel_op_locked(r, iop);
        } else {
            iocp_op_free_locked(r, iop);
        }
    }
#endif
    if (kind == KEEL_NET_OP_CONNECT) {
        int64_t hid = f->hdr.slots[0].payload;
        uint32_t sidx = 0u;
        KeelNetSlot *s = lookup_slot_locked(r, hid, &sidx, NULL);
        if (s && s->kind == KEEL_NET_CONNECTING) {
            close_slot_detach_locked(r, sidx, &wakes);
        }
    }
    keel_os_lock_release(r->lock);

    if (unlinked_tok) {
        keel_sched_q_external_dec(rt->exec, 1u);
        keel_token_release(unlinked_tok);
    }
    wake_batch_dispatch_unlocked(rt->exec, &wakes);
    wake_batch_fini(&wakes);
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
        ReactorWakeBatch wakes;
        wake_batch_init(&wakes);
        keel_os_lock_acquire(r->lock);
        uint32_t sidx = 0u;
        int64_t hid = alloc_slot_locked(r, rt, KEEL_NET_LISTENER, fd, &sidx);
        if (hid == 0) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        KeelNetSlot *ls = slot_ptr_locked(r, sidx);
        ls->family = family;
        if (!iocp_bind_slot_locked(r, sidx)) {
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        keel_os_lock_release(r->lock);
        wake_batch_fini(&wakes);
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
        keel_os_lock_acquire(r->lock);
        int64_t hid = alloc_slot_locked(r, rt, KEEL_NET_LISTENER, fd, NULL);
        keel_os_lock_release(r->lock);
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
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_accept(rt, r, hid, &res, &iop)) {
            frame->hdr.slots[dst] = res;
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
        if (try_accept_or_park(rt, r, hid, &res)) {
            frame->hdr.slots[dst] = res;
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
        if (!iocp_submit_connect(rt, r, &ss, slen, family, &err_res, &hid, &iop)) {
            frame->hdr.slots[dst] = err_res;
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
            keel_os_lock_acquire(r->lock);
            int64_t hid = alloc_slot_locked(r, rt, KEEL_NET_STREAM, fd, NULL);
            keel_os_lock_release(r->lock);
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
        ReactorWakeBatch wakes;
        wake_batch_init(&wakes);
        KeelWaitToken *parked_tok = NULL;
        /* H1: Reserve external credit strictly BEFORE acquiring r->lock & registering waiter. */
        keel_sched_q_external_inc(rt->exec);
        keel_os_lock_acquire(r->lock);
        uint32_t sidx = 0u;
        int64_t hid = alloc_slot_locked(r, rt, KEEL_NET_CONNECTING, fd, &sidx);
        if (hid == 0) {
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            wake_batch_fini(&wakes);
            keel_sock_close(fd);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        if (!park_on_slot_locked(rt, r, sidx, true, &parked_tok)) {
            close_slot_detach_locked(r, sidx, &wakes);
            keel_os_lock_release(r->lock);
            keel_sched_q_external_dec(rt->exec, 1u);
            wake_batch_dispatch_unlocked(rt->exec, &wakes);
            wake_batch_fini(&wakes);
            frame->hdr.slots[dst] = make_result_err(rt, "io error");
            return KEEL_OK;
        }
        keel_os_lock_release(r->lock);
        wake_batch_fini(&wakes);

#if defined(KEEL_REACTOR_POLL)
        keel_reactor_wake(r);
#endif
        keel_sched_park_token(rt, rt->current_task, parked_tok);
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
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_read(rt, r, hid, max_b, &res, &iop)) {
            frame->hdr.slots[dst] = res;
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
        if (try_read_or_park(rt, r, hid, max_b, &res)) {
            frame->hdr.slots[dst] = res;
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
        KeelVal res = keel_val_unit();
#if defined(KEEL_REACTOR_IOCP)
        KeelIocpOp *iop = NULL;
        if (!iocp_submit_write(rt, r, hid, bval, &res, &iop)) {
            frame->hdr.slots[dst] = res;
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
        if (try_write_or_park(rt, r, hid, bval, &res)) {
            frame->hdr.slots[dst] = res;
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
 * All socket syscalls serialized with net_close under r->lock; zero GC under lock.
 * ============================================================================ */

int32_t keel_reactor_sync_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                             const int32_t *args, int32_t argc, int32_t span_id, bool *handled) {
    KeelReactor *r = (rt && rt->exec) ? rt->exec->reactor : NULL;

    if (strcmp(op, "net_close") == 0 && argc == 1) {
        *handled = true;
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.close", span_id);
        }
        if (!r) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        ReactorWakeBatch wakes;
        wake_batch_init(&wakes);
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        keel_os_lock_acquire(r->lock);
        KeelNetSlot *s = lookup_slot_locked(r, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            wake_batch_fini(&wakes);
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        close_slot_detach_locked(r, sidx, &wakes);
        keel_os_lock_release(r->lock);

        wake_batch_dispatch_unlocked(rt->exec, &wakes);
        wake_batch_fini(&wakes);
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_unit());
        return KEEL_OK;
    }

    if (strcmp(op, "net_shutdown_write") == 0 && argc == 1) {
        *handled = true;
        if (frame->hdr.slots[args[0]].tag != KEEL_VAL_INT) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: net.shutdown_write", span_id);
        }
        if (!r) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        int sr = 0;
        int err_no = 0;
        keel_os_lock_acquire(r->lock);
        KeelNetSlot *s = lookup_slot_locked(r, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (s->kind != KEEL_NET_STREAM) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
#ifdef _WIN32
        sr = shutdown(s->fd, SD_SEND);
#else
        sr = shutdown(s->fd, SHUT_WR);
#endif
        if (sr != 0) err_no = keel_sock_errno();
        keel_os_lock_release(r->lock);
        if (sr != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(err_no));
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
        if (!r) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        struct sockaddr_storage ss;
        socklen_t slen = (socklen_t)sizeof(ss);
        int gr = 0;
        int err_no = 0;
        keel_os_lock_acquire(r->lock);
        KeelNetSlot *s = lookup_slot_locked(r, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (is_peer ? (s->kind != KEEL_NET_STREAM)
                    : (s->kind != KEEL_NET_LISTENER && s->kind != KEEL_NET_STREAM)) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        gr = is_peer ? getpeername(s->fd, (struct sockaddr *)&ss, &slen)
                     : getsockname(s->fd, (struct sockaddr *)&ss, &slen);
        if (gr != 0) err_no = keel_sock_errno();
        keel_os_lock_release(r->lock);

        if (gr != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(err_no));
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
        if (!r) {
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        const char *err_tag = NULL;
        uint32_t sidx = 0u;
        int on = (frame->hdr.slots[args[1]].payload != 0) ? 1 : 0;
        int sr = 0;
        int err_no = 0;
        keel_os_lock_acquire(r->lock);
        KeelNetSlot *s = lookup_slot_locked(r, frame->hdr.slots[args[0]].payload, &sidx, &err_tag);
        if (!s) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, err_tag);
            return KEEL_OK;
        }
        if (s->kind != KEEL_NET_STREAM) {
            keel_os_lock_release(r->lock);
            frame->hdr.slots[dst] = make_result_err(rt, "invalid handle");
            return KEEL_OK;
        }
        sr = setsockopt(s->fd, IPPROTO_TCP, TCP_NODELAY, (const char *)&on, (socklen_t)sizeof(on));
        if (sr != 0) err_no = keel_sock_errno();
        keel_os_lock_release(r->lock);

        if (sr != 0) {
            frame->hdr.slots[dst] = make_result_err(rt, map_sock_error(err_no));
            return KEEL_OK;
        }
        frame->hdr.slots[dst] = make_result_ok_val(rt, keel_val_unit());
        return KEEL_OK;
    }

    *handled = false;
    return KEEL_OK;
}

#endif /* !__wasi__ */
