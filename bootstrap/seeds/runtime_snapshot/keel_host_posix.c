#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE 1
#endif

#include "keel_rt_internal.h"
#include "keel_host_internal.h"

#if !defined(_WIN32) && !defined(__wasi__)
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

static bool write_all_errno(int fd, int err_code) {
    const unsigned char *p = (const unsigned char *)&err_code;
    size_t rem = sizeof(err_code);
    while (rem > 0) {
        ssize_t n = write(fd, p, rem);
        if (n > 0) {
            p += (size_t)n;
            rem -= (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            return false;
        }
    }
    return true;
}

static bool lift_fd_above_2(int *fd) {
    if (*fd >= 0 && *fd <= 2) {
        int nfd = fcntl(*fd, F_DUPFD, 3);
        if (nfd < 0) return false;
        close(*fd);
        *fd = nfd;
    }
    return true;
}

static void free_exec_candidates(char **cands, size_t count) {
    if (!cands) return;
    for (size_t i = 0; i < count; i++) free(cands[i]);
    free(cands);
}

static bool build_exec_candidates(const char *prog, const char *path,
                                  char ***out_cands, size_t *out_count) {
    *out_cands = NULL;
    *out_count = 0;
    size_t plen = strlen(prog);
    if (strchr(prog, '/') != NULL) {
        char **arr = (char **)calloc(1, sizeof(char *));
        if (!arr) return false;
        arr[0] = (char *)malloc(plen + 1);
        if (!arr[0]) { free(arr); return false; }
        memcpy(arr[0], prog, plen + 1);
        *out_cands = arr;
        *out_count = 1;
        return true;
    }
    if (!path) path = "/bin:/usr/bin";
    size_t cap = 8, count = 0;
    char **arr = (char **)calloc(cap, sizeof(char *));
    if (!arr) return false;
    const char *p = path;
    for (;;) {
        const char *colon = strchr(p, ':');
        size_t dlen = colon ? (size_t)(colon - p) : strlen(p);
        const char *dir = dlen > 0 ? p : ".";
        size_t dir_len = dlen > 0 ? dlen : 1;
        bool need_slash = dir[dir_len - 1] != '/';
        size_t full_len = dir_len + (need_slash ? 1u : 0u) + plen;
        char *cand = (char *)malloc(full_len + 1);
        if (!cand) { free_exec_candidates(arr, count); return false; }
        memcpy(cand, dir, dir_len);
        size_t pos = dir_len;
        if (need_slash) cand[pos++] = '/';
        memcpy(cand + pos, prog, plen + 1);
        if (count == cap) {
            size_t ncap = cap * 2;
            char **next = (char **)realloc(arr, ncap * sizeof(char *));
            if (!next) { free(cand); free_exec_candidates(arr, count); return false; }
            arr = next;
            cap = ncap;
        }
        arr[count++] = cand;
        if (!colon) break;
        p = colon + 1;
    }
    *out_cands = arr;
    *out_count = count;
    return true;
}

static void close_fd(int *fd) {
    if (*fd >= 0) close(*fd);
    *fd = -1;
}

/* The standalone scheduler ignores SIGPIPE, but embedded callers may not.
   Block it only on this thread, and consume only a newly generated signal. */
static ssize_t feed_pipe(int fd, const uint8_t *data, size_t len) {
#ifdef F_SETNOSIGPIPE
    (void)fcntl(fd, F_SETNOSIGPIPE, 1);
#endif
    sigset_t block, saved, pending;
    sigemptyset(&block);
    sigaddset(&block, SIGPIPE);
    int rc = pthread_sigmask(SIG_BLOCK, &block, &saved);
    if (rc) { errno = rc; return -1; }
    sigpending(&pending);
    bool was_pending = sigismember(&pending, SIGPIPE) == 1;
    ssize_t n = write(fd, data, len);
    int e = errno;
    if (n < 0 && e == EPIPE && !was_pending && !sigpending(&pending) &&
        sigismember(&pending, SIGPIPE) == 1) {
        int signo;
        sigwait(&block, &signo);
    }
    pthread_sigmask(SIG_SETMASK, &saved, NULL);
    errno = e;
    return n;
}

/* Keep the group leader waitable until *all* inherited pipe ends close.
   Otherwise a grandchild could retain a pipe after its parent exits. */
static const char *exchange_pipes(KeelHostProcess *p, pid_t pid, int fds[4], int64_t start) {
    struct pollfd pfds[4];
    if (!p->input_len) close_fd(&fds[0]);
    for (int i = 0; i < 4; i++) {
        if (fds[i] >= 0 && fcntl(fds[i], F_SETFL, O_NONBLOCK) < 0) return "io error";
        pfds[i] = (struct pollfd){fds[i], i == 0 ? POLLOUT : POLLIN, 0};
    }
    size_t sent = 0;
    for (;;) {
        int timeout = -1;
        if (p->timeout_ms > 0) {
            int64_t left = p->timeout_ms - (keel_host_monotonic_ns() - start) / 1000000;
            if (left <= 0) return "timeout";
            timeout = left > INT_MAX ? INT_MAX : (int)left;
        }
        if (fds[0] < 0 && fds[1] < 0 && fds[2] < 0 && fds[3] < 0) {
            int status;
            pid_t got = waitpid(pid, &status, timeout < 0 ? 0 : WNOHANG);
            if (got == pid) {
                p->code = WIFEXITED(status) ? WEXITSTATUS(status) :
                          WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 1;
                return NULL;
            }
            if (got < 0 && errno != EINTR) return "io error";
            if (timeout < 0) continue;
            if (timeout > 2) timeout = 2;
        }
        int ready = poll(pfds, 4, timeout);
        if (ready < 0 && errno == EINTR) continue;
        if (ready < 0) return "io error";
        for (int i = 0; i < 4; i++) {
            if (!pfds[i].revents) continue;
            char chunk[16384];
            ssize_t n;
            if (i == 0) {
                size_t left = p->input_len - sent;
                n = feed_pipe(fds[i], p->input + sent, left < sizeof(chunk) ? left : sizeof(chunk));
                if (n < 0 && errno == EPIPE) n = 0;
                if (n > 0) {
                    sent += (size_t)n;
                    if (sent < p->input_len) continue;
                }
            } else {
                n = read(fds[i], chunk, sizeof(chunk));
                if (n > 0 && i == 3) {
                    int e;
                    if ((size_t)n != sizeof(e)) return "io error";
                    memcpy(&e, chunk, sizeof(e));
                    return keel_host_map_spawn_errno(e);
                }
                if (n > 0) {
                    KeelStrBuf *sb = &p->output[i - 1];
                    if ((size_t)n > KEEL_MAX_PROC_OUTPUT - sb->len) return "io error";
                    keel_sb_append_mem(sb, chunk, (size_t)n);
                    continue;
                }
            }
            if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) continue;
            if (n < 0) return "io error";
            close_fd(&fds[i]);
            pfds[i].fd = -1;
        }
    }
}

const char *keel_host_run_process(KeelHostProcess *p) {
    char **candidates;
    size_t count;
    if (!build_exec_candidates(p->argv[0], p->path, &candidates, &count)) return "io error";
    const char *error = "io error";
    int child[4] = {-1, -1, -1, -1}, parent[4] = {-1, -1, -1, -1};
    for (int i = 0; i < 4; i++) {
        int pair[2];
        if ((i == 0 && p->inherit_stdin) || (i < 3 && p->inherit_stdio)) continue; /* child keeps our fd */
        if (pipe(pair)) goto done;
        child[i] = pair[i != 0];
        parent[i] = pair[i == 0];
        if (!lift_fd_above_2(&child[i]) || !lift_fd_above_2(&parent[i]) ||
            fcntl(child[i], F_SETFD, FD_CLOEXEC) || fcntl(parent[i], F_SETFD, FD_CLOEXEC))
            goto done;
    }
    bool direct = strchr(p->argv[0], '/') != NULL;
    char *empty_env[] = { NULL };
    char **env = p->env.entries ? p->env.entries : empty_env;
    if (p->inherit_stdio) { fflush(stdout); fflush(stderr); }
    int64_t start = keel_host_monotonic_ns();
    pid_t pid = fork();
    if (pid < 0) goto done;
    if (pid == 0) {
        /* Only async-signal-safe operations between fork and execve. */
        int e = ENOENT;
        /* An inherited stdin may be a terminal: stay in our process group so the
           child is not stopped by SIGTTIN. */
        if ((!p->inherit_stdin && setpgid(0, 0)) || signal(SIGPIPE, SIG_DFL) == SIG_ERR ||
            (p->cwd && chdir(p->cwd))) {
            e = errno;
            goto failed;
        }
        for (int i = p->inherit_stdio ? 3 : (p->inherit_stdin ? 1 : 0); i < 3; i++) {
            if (dup2(child[i], i) < 0) { e = errno; goto failed; }
        }
        for (size_t i = 0; i < count; i++) {
            execve(candidates[i], p->argv, env);
            if (direct) { e = errno; break; }
            if (errno == ENOENT || errno == ENOTDIR) continue;
            e = errno;
            if (e != EACCES && e != EPERM) break;
        }
failed:
        (void)write_all_errno(child[3], e);
        _exit(127);
    }
    /* Place the child in its own process group from both parent and child to
       avoid any race before execve; ignore EACCES/ESRCH if child already ran. */
    if (!p->inherit_stdin) (void)setpgid(pid, pid);
    for (int i = 0; i < 4; i++) close_fd(&child[i]);
    error = exchange_pipes(p, pid, parent, start);
    if (error) {
        /* Kill both the process group and the direct leader (it may still be
           between fork and setpgid, or may have moved into another group). */
        (void)kill(-pid, SIGKILL);
        (void)kill(pid, SIGKILL);
        for (int i = 0; i < 4; i++) close_fd(&parent[i]);
        while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
    }
done:
    for (int i = 0; i < 4; i++) { close_fd(&child[i]); close_fd(&parent[i]); }
    free_exec_candidates(candidates, count);
    return error;
}

typedef struct {
    pid_t pid;
    int in_fd;
    int out_fd;
    bool alive;
    int32_t current_idx;
    KeelStrBuf out_buf;
    size_t out_off;
    KeelStrBuf in_buf;
} DagPosixWorker;

const char *keel_host_run_dag_pool(KeelHostProcess *p) {
    int32_t jobs = 0;
    if (!p->dag_exe || !*p->dag_exe || !p->dag_plan || !*p->dag_plan ||
        !p->dag_cache || !*p->dag_cache || !keel_host_parse_strict_nonneg_i32(p->dag_jobs, &jobs) || jobs < 1) {
        keel_dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: invalid pool arguments");
        return NULL;
    }
    if (p->timeout_ms > 0) {
        keel_dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: timeout_ms > 0 unsupported on Windows");
        return NULL;
    }
    KeelDagState st;
    if (!keel_dag_parse_plan(p->dag_plan, &st)) {
        keel_dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: failed parsing dag.plan");
        return NULL;
    }
    if (st.todo_total == 0 || st.heap_len == 0) {
        keel_dag_state_free(&st);
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
        return NULL;
    }
    int32_t num_workers = jobs;
    if (num_workers > 64) num_workers = 64;
    if (num_workers > st.todo_total) num_workers = st.todo_total;

    char **candidates = NULL;
    size_t cand_count = 0;
    if (!build_exec_candidates(p->dag_exe, p->path, &candidates, &cand_count)) {
        keel_dag_state_free(&st);
        return "io error";
    }
    if (!keel_dag_prepare_child_env(&p->env)) {
        free_exec_candidates(candidates, cand_count);
        keel_dag_state_free(&st);
        return "io error";
    }
    int devnull_fd = open("/dev/null", O_WRONLY | O_CLOEXEC);
    if (devnull_fd < 0 || !lift_fd_above_2(&devnull_fd)) {
        close_fd(&devnull_fd);
        free_exec_candidates(candidates, cand_count);
        keel_dag_state_free(&st);
        return "io error";
    }

    char *child_argv[6] = {
        p->dag_exe, "--internal-wave-check", "dag-worker", p->dag_plan, p->dag_cache, NULL
    };
    char *empty_env[] = { NULL };
    char **envp = p->env.entries ? p->env.entries : empty_env;
    bool direct = strchr(p->dag_exe, '/') != NULL;

    DagPosixWorker workers[64];
    memset(workers, 0, sizeof(workers));
    for (int i = 0; i < 64; i++) {
        workers[i].pid = -1;
        workers[i].in_fd = -1;
        workers[i].out_fd = -1;
        workers[i].current_idx = -1;
    }

    int32_t spawned = 0;
    const char *error = NULL;
    for (int32_t i = 0; i < num_workers; i++) {
        int to_c[2] = {-1, -1}, from_c[2] = {-1, -1}, err_p[2] = {-1, -1};
        if (pipe(to_c) || pipe(from_c) || pipe(err_p)) {
            close_fd(&to_c[0]); close_fd(&to_c[1]);
            close_fd(&from_c[0]); close_fd(&from_c[1]);
            close_fd(&err_p[0]); close_fd(&err_p[1]);
            error = "io error";
            break;
        }
        if (!lift_fd_above_2(&to_c[0]) || !lift_fd_above_2(&to_c[1]) ||
            !lift_fd_above_2(&from_c[0]) || !lift_fd_above_2(&from_c[1]) ||
            !lift_fd_above_2(&err_p[0]) || !lift_fd_above_2(&err_p[1]) ||
            fcntl(to_c[0], F_SETFD, FD_CLOEXEC) || fcntl(to_c[1], F_SETFD, FD_CLOEXEC) ||
            fcntl(from_c[0], F_SETFD, FD_CLOEXEC) || fcntl(from_c[1], F_SETFD, FD_CLOEXEC) ||
            fcntl(err_p[0], F_SETFD, FD_CLOEXEC) || fcntl(err_p[1], F_SETFD, FD_CLOEXEC)) {
            close_fd(&to_c[0]); close_fd(&to_c[1]);
            close_fd(&from_c[0]); close_fd(&from_c[1]);
            close_fd(&err_p[0]); close_fd(&err_p[1]);
            error = "io error";
            break;
        }
        pid_t pid = fork();
        if (pid < 0) {
            close_fd(&to_c[0]); close_fd(&to_c[1]);
            close_fd(&from_c[0]); close_fd(&from_c[1]);
            close_fd(&err_p[0]); close_fd(&err_p[1]);
            error = "io error";
            break;
        }
        if (pid == 0) {
            int e = ENOENT;
            if (setpgid(0, 0) || signal(SIGPIPE, SIG_DFL) == SIG_ERR ||
                (p->cwd && chdir(p->cwd)) ||
                dup2(to_c[0], 0) < 0 || dup2(from_c[1], 1) < 0 || dup2(devnull_fd, 2) < 0) {
                e = errno;
                goto child_fail;
            }
            for (size_t ci = 0; ci < cand_count; ci++) {
                execve(candidates[ci], child_argv, envp);
                if (direct) { e = errno; break; }
                if (errno == ENOENT || errno == ENOTDIR) continue;
                e = errno;
                if (e != EACCES && e != EPERM) break;
            }
child_fail:
            (void)write_all_errno(err_p[1], e);
            _exit(127);
        }
        (void)setpgid(pid, pid);
        close_fd(&to_c[0]);
        close_fd(&from_c[1]);
        close_fd(&err_p[1]);
        int spawn_e = 0;
        unsigned char *ep = (unsigned char *)&spawn_e;
        size_t egot = 0;
        while (egot < sizeof(spawn_e)) {
            ssize_t r = read(err_p[0], ep + egot, sizeof(spawn_e) - egot);
            if (r < 0 && errno == EINTR) continue;
            if (r <= 0) break;
            egot += (size_t)r;
        }
        close_fd(&err_p[0]);
        if (egot > 0) {
            close_fd(&to_c[1]);
            close_fd(&from_c[0]);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            error = (egot == sizeof(spawn_e)) ? keel_host_map_spawn_errno(spawn_e) : "io error";
            break;
        }
        if (fcntl(to_c[1], F_SETFL, O_NONBLOCK) < 0 || fcntl(from_c[0], F_SETFL, O_NONBLOCK) < 0) {
            close_fd(&to_c[1]);
            close_fd(&from_c[0]);
            (void)kill(-pid, SIGKILL);
            (void)kill(pid, SIGKILL);
            while (waitpid(pid, NULL, 0) < 0 && errno == EINTR) {}
            error = "io error";
            break;
        }
        workers[spawned].pid = pid;
        workers[spawned].in_fd = to_c[1];
        workers[spawned].out_fd = from_c[0];
        workers[spawned].alive = true;
        workers[spawned].current_idx = -1;
        spawned++;
    }
    close_fd(&devnull_fd);

    int32_t in_flight = 0;
    int32_t alive_workers = spawned;
    int64_t start_ns = keel_host_monotonic_ns();

    while (!error && alive_workers > 0) {
        for (int32_t i = 0; i < spawned && st.heap_len > 0; i++) {
            DagPosixWorker *w = &workers[i];
            if (!w->alive || w->current_idx >= 0 || w->out_off < w->out_buf.len) continue;
            int32_t idx = keel_dag_heap_pop(&st);
            if (!keel_dag_format_task(&st, idx, &w->out_buf)) {
                keel_dag_on_fail(&st, idx);
                continue;
            }
            w->out_off = 0;
            w->current_idx = idx;
            in_flight++;
        }
        if (in_flight == 0 && st.heap_len == 0) break;

        struct pollfd pfds[128];
        int pmap_worker[128];
        bool pmap_is_write[128];
        nfds_t nfds = 0;
        for (int32_t i = 0; i < spawned; i++) {
            DagPosixWorker *w = &workers[i];
            if (!w->alive) continue;
            if (w->out_fd >= 0) {
                pfds[nfds] = (struct pollfd){ w->out_fd, POLLIN, 0 };
                pmap_worker[nfds] = i;
                pmap_is_write[nfds] = false;
                nfds++;
            }
            if (w->in_fd >= 0 && w->out_off < w->out_buf.len) {
                pfds[nfds] = (struct pollfd){ w->in_fd, POLLOUT, 0 };
                pmap_worker[nfds] = i;
                pmap_is_write[nfds] = true;
                nfds++;
            }
        }
        if (nfds == 0) break;

        int timeout = -1;
        if (p->timeout_ms > 0) {
            int64_t left = p->timeout_ms - (keel_host_monotonic_ns() - start_ns) / 1000000;
            if (left <= 0) { error = "timeout"; break; }
            timeout = left > INT_MAX ? INT_MAX : (int)left;
        }
        int ready = poll(pfds, nfds, timeout);
        if (ready < 0 && errno == EINTR) continue;
        if (ready < 0) { error = "io error"; break; }
        if (ready == 0) { error = "timeout"; break; }

        for (nfds_t pi = 0; pi < nfds; pi++) {
            if (!pfds[pi].revents) continue;
            DagPosixWorker *w = &workers[pmap_worker[pi]];
            if (!w->alive) continue;
            if (pmap_is_write[pi]) {
                size_t rem = w->out_buf.len - w->out_off;
                ssize_t n = feed_pipe(w->in_fd, (const uint8_t *)(w->out_buf.data + w->out_off), rem);
                if (n > 0) {
                    w->out_off += (size_t)n;
                    if (w->out_off == w->out_buf.len) {
                        w->out_buf.len = 0;
                        w->out_off = 0;
                    }
                } else if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)) {
                    continue;
                } else {
                    if (w->current_idx >= 0) {
                        int32_t tid = w->current_idx;
                        w->current_idx = -1;
                        in_flight--;
                        keel_dag_on_fail(&st, tid);
                    }
                    close_fd(&w->in_fd);
                    close_fd(&w->out_fd);
                    w->alive = false;
                    alive_workers--;
                }
            } else {
                char chunk[4096];
                bool dead = false;
                for (;;) {
                    ssize_t n = read(w->out_fd, chunk, sizeof(chunk));
                    if (n > 0) {
                        keel_sb_append_mem(&w->in_buf, chunk, (size_t)n);
                        continue;
                    }
                    if (n < 0 && errno == EINTR) continue;
                    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) break;
                    dead = true;
                    break;
                }
                size_t start = 0;
                for (;;) {
                    if (!w->in_buf.data || start >= w->in_buf.len) break;
                    char *nl = (char *)memchr(w->in_buf.data + start, '\n', w->in_buf.len - start);
                    if (!nl) break;
                    *nl = '\0';
                    if (nl > w->in_buf.data + start && nl[-1] == '\r') nl[-1] = '\0';
                    if (w->current_idx >= 0) {
                        int32_t tid = w->current_idx;
                        w->current_idx = -1;
                        in_flight--;
                        keel_dag_on_reply(&st, tid, w->in_buf.data + start);
                    }
                    start = (size_t)(nl - w->in_buf.data) + 1;
                }
                if (start > 0) {
                    size_t rem = w->in_buf.len - start;
                    if (rem > 0) memmove(w->in_buf.data, w->in_buf.data + start, rem);
                    w->in_buf.len = rem;
                }
                if (dead) {
                    if (w->current_idx >= 0) {
                        int32_t tid = w->current_idx;
                        w->current_idx = -1;
                        in_flight--;
                        keel_dag_on_fail(&st, tid);
                    }
                    close_fd(&w->in_fd);
                    close_fd(&w->out_fd);
                    w->alive = false;
                    alive_workers--;
                }
            }
        }
    }

    for (int32_t i = 0; i < spawned; i++) {
        close_fd(&workers[i].in_fd);
        close_fd(&workers[i].out_fd);
        keel_sb_free(&workers[i].out_buf);
        keel_sb_free(&workers[i].in_buf);
    }
    if (error) {
        for (int32_t i = 0; i < spawned; i++) {
            if (workers[i].pid > 0) {
                (void)kill(-workers[i].pid, SIGKILL);
                (void)kill(workers[i].pid, SIGKILL);
            }
        }
    }
    for (int32_t i = 0; i < spawned; i++) {
        if (workers[i].pid > 0) {
            while (waitpid(workers[i].pid, NULL, 0) < 0 && errno == EINTR) {}
        }
    }
    free_exec_candidates(candidates, cand_count);
    keel_dag_state_free(&st);

    if (!error) {
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
    }
    return error;
}

static bool read_self_exe_path_posix(char **out) {
    *out = NULL;
#ifdef __APPLE__
    uint32_t sz = 0;
    _NSGetExecutablePath(NULL, &sz);
    if (sz == 0) return false;
    char *buf = (char *)malloc(sz);
    if (!buf) return false;
    if (_NSGetExecutablePath(buf, &sz) != 0) {
        free(buf);
        return false;
    }
    *out = buf;
    return true;
#else
    size_t cap = 1024;
    for (;;) {
        char *buf = (char *)malloc(cap);
        if (!buf) return false;
        ssize_t n = readlink("/proc/self/exe", buf, cap);
        if (n < 0) { free(buf); return false; }
        if ((size_t)n < cap) {
            buf[n] = '\0';
            *out = buf;
            return true;
        }
        free(buf);
        if (cap >= 1024u * 1024u) return false;
        cap *= 2u;
    }
#endif
}

static int64_t timespec_to_ns(struct timespec ts) {
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

bool keel_host_get_exe_stat_string(char **out) {
    *out = NULL;
    char *exe_path = NULL;
    if (!read_self_exe_path_posix(&exe_path)) return false;
    if (!keel_utf8_is_valid((const uint8_t *)exe_path, strlen(exe_path))) {
        free(exe_path);
        return false;
    }
#ifdef __APPLE__
    int fd = open(exe_path, O_RDONLY | O_CLOEXEC);
#else
    int fd = open("/proc/self/exe", O_RDONLY | O_CLOEXEC);
#endif
    if (fd < 0) { free(exe_path); return false; }
    struct stat st;
    int rc = fstat(fd, &st);
    close(fd);
    if (rc != 0) { free(exe_path); return false; }
#ifdef __APPLE__
    long long mtime_ns = (long long)timespec_to_ns(st.st_mtimespec);
    long long ctime_ns = (long long)timespec_to_ns(st.st_ctimespec);
#else
    long long mtime_ns = (long long)timespec_to_ns(st.st_mtim);
    long long ctime_ns = (long long)timespec_to_ns(st.st_ctim);
#endif
    unsigned long long pid = (unsigned long long)getpid();
    unsigned long long dev = (unsigned long long)st.st_dev;
    unsigned long long ino = (unsigned long long)st.st_ino;
    unsigned long long sz = (unsigned long long)st.st_size;
    int n = snprintf(NULL, 0, "%llu:%s:%llu:%llu:%llu:%lld:%lld",
                     pid, exe_path, dev, ino, sz, mtime_ns, ctime_ns);
    if (n <= 0) { free(exe_path); return false; }
    char *buf = (char *)malloc((size_t)n + 1);
    if (!buf) { free(exe_path); return false; }
    snprintf(buf, (size_t)n + 1, "%llu:%s:%llu:%llu:%llu:%lld:%lld",
             pid, exe_path, dev, ino, sz, mtime_ns, ctime_ns);
    free(exe_path);
    *out = buf;
    return true;
}

static pthread_once_t keel_exe_hash_once = PTHREAD_ONCE_INIT;
static char keel_exe_hash_buf[65];
static bool keel_exe_hash_ok = false;

static void compute_exe_blake256_once(void) {
#ifdef __APPLE__
    char *exe_path = NULL;
    if (!read_self_exe_path_posix(&exe_path)) return;
    int fd = open(exe_path, O_RDONLY | O_CLOEXEC);
    free(exe_path);
#else
    int fd = open("/proc/self/exe", O_RDONLY | O_CLOEXEC);
#endif
    if (fd < 0) return;
    uint8_t *io_buf = (uint8_t *)malloc(65536u);
    if (!io_buf) { close(fd); return; }
    KeelBlake2b256 st;
    keel_b2b_init(&st);
    bool ok = true;
    for (;;) {
        ssize_t got = read(fd, io_buf, 65536u);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) { ok = false; break; }
        if (got == 0) break;
        keel_b2b_update(&st, io_buf, (size_t)got);
    }
    free(io_buf);
    close(fd);
    if (ok) {
        keel_b2b_final_hex(&st, keel_exe_hash_buf);
        keel_exe_hash_ok = true;
    }
}

const char *keel_host_get_exe_blake256_hex(void) {
    pthread_once(&keel_exe_hash_once, compute_exe_blake256_once);
    return keel_exe_hash_ok ? keel_exe_hash_buf : NULL;
}
#endif /* !_WIN32 && !__wasi__ */
