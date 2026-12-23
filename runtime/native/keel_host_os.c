#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE 1
#endif

#include "keel_rt_internal.h"

#ifdef _WIN32
#include <direct.h>
#include <io.h>
#include <windows.h>
#include <wchar.h>
#else
#include <dirent.h>
#include <fcntl.h>
#include <time.h>
#include <sys/stat.h>
#include <unistd.h>
#ifndef __wasi__
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <sys/file.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#include <sys/wait.h>
#endif
extern char **environ;
#endif

#define KEEL_MAX_PROC_OUTPUT (16u * 1024u * 1024u)

/* io.run_with control overrides (INV-064, INV-085):
   - `(KEEL_HOST_INHERIT_STDIN, Some("1"))` hands the child this process's stdin.
   - `(KEEL_HOST_INHERIT_STDIO, Some("1"))` hands the child stdin, stdout, and
     stderr directly with no capture pipes (required for interactive servers such
     as `keel lsp`). Both are consumed by the host and never enter child env. */
#define KEEL_HOST_INHERIT_STDIN "KEEL_HOST_INHERIT_STDIN"
#define KEEL_HOST_INHERIT_STDIO "KEEL_HOST_INHERIT_STDIO"

static bool is_reserved_env_name(const char *s, size_t len) {
    if (len < 8) return false;
#ifdef _WIN32
    static const char pfx[] = "KEEL_RT_";
    for (size_t i = 0; i < 8; i++) {
        char c = s[i];
        if (c >= 'a' && c <= 'z') c = (char)(c - 'a' + 'A');
        if (c != pfx[i]) return false;
    }
    return true;
#else
    return memcmp(s, "KEEL_RT_", 8) == 0;
#endif
}

static const char *map_os_errno(int code) {
    if (code == ENOENT) return "missing";
    if (code == EACCES || code == EPERM) return "denied";
    if (code == EEXIST) return "exists";
    if (code == ENOTDIR) return "not a directory";
    if (code == ENOTEMPTY) return "not empty";
    return "io error";
}

#ifndef _WIN32
static const char *map_spawn_errno(int code) {
    if (code == ENOENT) return "missing";
    if (code == EACCES || code == EPERM) return "denied";
    return "io error";
}
#endif

static int32_t finish_result_rooted(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                    const char *err_tag, size_t ok_root) {
    size_t mark = rt->temp_root_count;
    size_t payload_root = ok_root;
    if (err_tag) {
        KeelObjString *es = keel_alloc_string(rt, err_tag, strlen(err_tag));
        payload_root = keel_gc_root_push(rt, keel_val_obj(&es->hdr));
    }
    KeelObjVariant *res = keel_alloc_variant1(rt, "Result", err_tag ? "Err" : "Ok", payload_root);
    frame->hdr.slots[dst] = keel_val_obj(&res->hdr);
    keel_gc_root_pop(rt, mark);
    return KEEL_OK;
}

static KeelObjTuple *alloc_tuple_rooted(KeelRt *rt, const size_t *item_roots, size_t n) {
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

static int cmp_cstr_ptr(const void *a, const void *b) {
    const char *sa = *(char *const *)a;
    const char *sb = *(char *const *)b;
    return strcmp(sa, sb);
}

static bool has_nul_str(const KeelObjString *s) {
    return s->len > 0 && memchr(s->data, '\0', s->len) != NULL;
}

static KeelObjString *expect_string_slot(KeelFrame *frame, int32_t slot) {
    KeelObjHdr *h = keel_val_as_obj(frame->hdr.slots[slot]);
    if (!h || h->kind != KEEL_OBJ_STRING) return NULL;
    return (KeelObjString *)h;
}

#ifdef _WIN32
static INIT_ONCE keel_host_qpc_once = INIT_ONCE_STATIC_INIT;
static uint64_t keel_host_qpc_freq = 0;

static BOOL CALLBACK keel_host_init_qpc_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    LARGE_INTEGER freq;
    if (QueryPerformanceFrequency(&freq) && freq.QuadPart > 0) {
        keel_host_qpc_freq = (uint64_t)freq.QuadPart;
    }
    return TRUE;
}
#endif

static int64_t monotonic_ns(void) {
#ifdef _WIN32
    InitOnceExecuteOnce(&keel_host_qpc_once, keel_host_init_qpc_cb, NULL, NULL);
    if (keel_host_qpc_freq == 0) return 0;
    LARGE_INTEGER ticks;
    if (!QueryPerformanceCounter(&ticks) || ticks.QuadPart <= 0) return 0;
    uint64_t t = (uint64_t)ticks.QuadPart;
    uint64_t f = keel_host_qpc_freq;
    uint64_t q = t / f;
    uint64_t r = t % f;
    const uint64_t NS_PER_SEC = 1000000000ULL;
    if (q > (uint64_t)INT64_MAX / NS_PER_SEC) return INT64_MAX;
    uint64_t sec_ns = q * NS_PER_SEC;
    uint64_t rem_ns = (r <= UINT64_MAX / NS_PER_SEC)
                          ? ((r * NS_PER_SEC) / f)
                          : (uint64_t)(((double)r * (double)NS_PER_SEC) / (double)f);
    return ((uint64_t)INT64_MAX - sec_ns < rem_ns) ? INT64_MAX : (int64_t)(sec_ns + rem_ns);
#else
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now)) return 0;
    return (int64_t)now.tv_sec * 1000000000LL + now.tv_nsec;
#endif
}

#ifdef _WIN32
static const char *win_error(DWORD code) {
    switch (code) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_DRIVE:
        return "missing";
    case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: case ERROR_PRIVILEGE_NOT_HELD:
        return "denied";
    case ERROR_ALREADY_EXISTS: case ERROR_FILE_EXISTS: return "exists";
    case ERROR_DIRECTORY: return "not a directory";
    case ERROR_DIR_NOT_EMPTY: return "not empty";
    case ERROR_NO_UNICODE_TRANSLATION: return "invalid UTF-8";
    default: return "io error";
    }
}

static wchar_t *to_wide(const char *s) {
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (!n) return NULL;
    wchar_t *p = malloc((size_t)n * sizeof(*p));
    if (p) MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, p, n);
    return p;
}

static char *to_utf8(const wchar_t *s) {
    int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, s, -1, NULL, 0, NULL, NULL);
    if (!n) return NULL;
    char *p = malloc((size_t)n);
    if (!p) { SetLastError(ERROR_NOT_ENOUGH_MEMORY); return NULL; }
    WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, s, -1, p, n, NULL, NULL);
    return p;
}
#endif

/* NULL selects the running executable. Return owned, normalized UTF-8. */
static const char *canonical_path(const char *path, char **out) {
#ifdef __wasi__
    (void)path;
    *out = NULL;
    return "io error";
#elif defined(_WIN32)
    wchar_t *wide = path ? to_wide(path) : malloc(32768 * sizeof(wchar_t));
    if (!wide) return "io error";
    if (!path) {
        DWORD n = GetModuleFileNameW(NULL, wide, 32768);
        if (!n || n >= 32768) { free(wide); return "io error"; }
    }
    HANDLE h = CreateFileW(wide, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
    DWORD e = GetLastError();
    free(wide);
    if (h == INVALID_HANDLE_VALUE) return win_error(e);
    DWORD n = GetFinalPathNameByHandleW(h, NULL, 0, FILE_NAME_NORMALIZED);
    wchar_t *buf = n ? malloc((size_t)n * sizeof(*buf)) : NULL;
    DWORD got = buf ? GetFinalPathNameByHandleW(h, buf, n, FILE_NAME_NORMALIZED) : 0;
    e = GetLastError();
    CloseHandle(h);
    if (!got || got >= n) { free(buf); return win_error(e); }
    wchar_t *p = buf;
    if (wcsncmp(p, L"\\\\?\\UNC\\", 8) == 0) {
        p += 6;
        p[0] = L'\\';
    } else if (wcsncmp(p, L"\\\\?\\", 4) == 0) {
        p += 4;
    }
    *out = to_utf8(p);
    e = GetLastError();
    free(buf);
    if (!*out) return win_error(e);
#else
#ifdef __APPLE__
    char *exe = NULL;
    if (!path) {
        uint32_t n = 0;
        _NSGetExecutablePath(NULL, &n);
        exe = malloc(n);
        if (!exe || _NSGetExecutablePath(exe, &n)) { free(exe); return "io error"; }
        path = exe;
    }
    *out = realpath(path, NULL);
    int e = errno;
    free(exe);
    if (!*out) return map_os_errno(e);
#else
    *out = realpath(path ? path : "/proc/self/exe", NULL);
    if (!*out) return map_os_errno(errno);
#endif
    if (!keel_utf8_is_valid((const uint8_t *)*out, strlen(*out))) {
        free(*out);
        *out = NULL;
        return "invalid UTF-8";
    }
#endif
    return NULL;
}

static const char *create_exclusive(const char *path, const uint8_t *data, size_t len) {
    const char *error = NULL;
#ifdef _WIN32
    wchar_t *wide = to_wide(path);
    if (!wide) return "io error";
    HANDLE h = CreateFileW(wide, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
    DWORD e = GetLastError();
    free(wide);
    if (h == INVALID_HANDLE_VALUE) return win_error(e);
#else
    int flags = O_CREAT | O_WRONLY | O_EXCL | O_CLOEXEC;
#ifdef O_NOFOLLOW
    flags |= O_NOFOLLOW;
#endif
    int fd = open(path, flags, 0666);
    if (fd < 0) return map_os_errno(errno);
#endif
    while (len) {
        size_t chunk = len > 0x40000000u ? 0x40000000u : len;
#ifdef _WIN32
        DWORD n;
        if (!WriteFile(h, data, (DWORD)chunk, &n, NULL)) { error = win_error(GetLastError()); break; }
#else
        ssize_t n = write(fd, data, chunk);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) { error = map_os_errno(errno); break; }
#endif
        if (!n) { error = "io error"; break; }
        data += n;
        len -= (size_t)n;
    }
#ifdef _WIN32
    if (!CloseHandle(h) && !error) error = win_error(GetLastError());
#else
    if (close(fd) && !error) error = map_os_errno(errno);
#endif
    return error;
}

typedef struct KeelFileLock {
    struct KeelFileLock *next;
    int64_t token;
#ifdef _WIN32
    HANDLE file;
#else
    int file;
#endif
} KeelFileLock;

static const char *acquire_lock(KeelRt *rt, const char *path) {
    if (rt->next_lock_token == INT64_MAX) return "io error";
    KeelFileLock *lock = malloc(sizeof(*lock));
    if (!lock) return "io error";
#ifdef __wasi__
    (void)path;
    free(lock);
    return "io error";
#elif defined(_WIN32)
    wchar_t *wide = to_wide(path);
    if (!wide) { free(lock); return "io error"; }
    lock->file = CreateFileW(wide, GENERIC_READ | GENERIC_WRITE,
                             FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                             NULL, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    DWORD e = GetLastError();
    free(wide);
    if (lock->file == INVALID_HANDLE_VALUE) { free(lock); return win_error(e); }
    OVERLAPPED offset = {0};
    if (!LockFileEx(lock->file, LOCKFILE_EXCLUSIVE_LOCK, 0, MAXDWORD, MAXDWORD, &offset)) {
        e = GetLastError();
        CloseHandle(lock->file);
        free(lock);
        return win_error(e);
    }
#else
    int lflags = O_CREAT | O_RDWR | O_CLOEXEC;
#ifdef O_NOFOLLOW
    lflags |= O_NOFOLLOW;
#endif
    lock->file = open(path, lflags, 0666);
    int rc = -1;
    if (lock->file >= 0) {
        do { rc = flock(lock->file, LOCK_EX); } while (rc < 0 && errno == EINTR);
    }
    if (rc < 0) {
        int e = errno;
        if (lock->file >= 0) close(lock->file);
        free(lock);
        return map_os_errno(e);
    }
#endif
    lock->token = ++rt->next_lock_token;
    lock->next = rt->file_locks;
    rt->file_locks = lock;
    return NULL;
}

static const char *release_lock(KeelRt *rt, int64_t token) {
    KeelFileLock **link = &rt->file_locks;
    while (*link && (*link)->token != token) link = &(*link)->next;
    KeelFileLock *lock = *link;
    if (!lock) return "io error";
    *link = lock->next;
    const char *error = NULL;
#ifdef __wasi__
    error = "io error";
    close(lock->file);
#elif defined(_WIN32)
    OVERLAPPED offset = {0};
    if (!UnlockFileEx(lock->file, 0, MAXDWORD, MAXDWORD, &offset))
        error = win_error(GetLastError());
    CloseHandle(lock->file);
#else
    int rc;
    do { rc = flock(lock->file, LOCK_UN); } while (rc < 0 && errno == EINTR);
    if (rc < 0) error = map_os_errno(errno);
    close(lock->file);
#endif
    free(lock);
    return error;
}

void keel_host_release_locks(KeelRt *rt) {
    while (rt->file_locks) release_lock(rt, rt->file_locks->token);
}

/* Keep a private, NUL-terminated vector for execve. Compare keys separately:
   strcmp("A=", "A0=") orders the delimiter ahead of the key's length. */
typedef struct {
    char **entries;
    size_t len, cap;
} Environment;

static void free_env(Environment *env) {
    for (size_t i = 0; i < env->len; i++) free(env->entries[i]);
    free(env->entries);
}

static int cmp_env_keys(const void *a, const void *b) {
    const char *x = *(char *const *)a, *y = *(char *const *)b;
    size_t nx = (size_t)(strchr(x, '=') - x), ny = (size_t)(strchr(y, '=') - y);
    int cmp = memcmp(x, y, nx < ny ? nx : ny);
    return cmp ? cmp : (nx > ny) - (nx < ny);
}

static size_t find_env(const Environment *env, const char *key, size_t len) {
    for (size_t i = 0; i < env->len; i++) {
        const char *entry = env->entries[i];
#ifdef _WIN32
        if (!_strnicmp(entry, key, len) && entry[len] == '=') return i;
#else
        if (!strncmp(entry, key, len) && entry[len] == '=') return i;
#endif
    }
    return env->len;
}

static bool set_env(Environment *env, const char *key, size_t len, const char *value) {
    size_t i = find_env(env, key, len);
    if (!value) {
        if (i < env->len) {
            free(env->entries[i]);
            env->entries[i] = env->entries[--env->len];
            env->entries[env->len] = NULL;
        }
        return true;
    }
    if (env->len + 1 >= env->cap) {
        size_t next = env->cap ? env->cap * 2 : 32;
        char **p = realloc(env->entries, next * sizeof(*p));
        if (!p) return false;
        env->entries = p;
        env->cap = next;
    }
    size_t vlen = strlen(value);
    char *entry = malloc(len + vlen + 2);
    if (!entry) return false;
    memcpy(entry, key, len);
    entry[len] = '=';
    memcpy(entry + len + 1, value, vlen + 1);
    if (i < env->len) free(env->entries[i]);
    else env->len++;
    env->entries[i] = entry;
    env->entries[env->len] = NULL;
    return true;
}

static const char *inherit_entry(Environment *env, const char *entry, bool validate) {
    const char *eq = strchr(entry, '=');
    if (!eq || eq == entry || is_reserved_env_name(entry, (size_t)(eq - entry))) return NULL;
    if (validate && !keel_utf8_is_valid((const uint8_t *)entry, strlen(entry))) return "invalid UTF-8";
    return set_env(env, entry, (size_t)(eq - entry), eq + 1) ? NULL : "io error";
}

static const char *inherit_env(Environment *env, bool validate) {
    const char *error = NULL;
#ifdef _WIN32
    wchar_t *block = GetEnvironmentStringsW();
    if (!block) return "io error";
    for (const wchar_t *p = block; *p && !error; p += wcslen(p) + 1) {
        if (*p == L'=' || !_wcsnicmp(p, L"KEEL_RT_", 8)) continue;
        char *entry = to_utf8(p);
        if (!entry) { error = win_error(GetLastError()); break; }
        error = inherit_entry(env, entry, validate);
        free(entry);
    }
    FreeEnvironmentStringsW(block);
#else
    for (size_t i = 0; environ && environ[i] && !error; i++)
        error = inherit_entry(env, environ[i], validate);
#endif
    return error;
}

static size_t root_text(KeelRt *rt, const char *s, size_t len) {
    return keel_gc_root_push(rt, keel_val_obj(&keel_alloc_string(rt, s, len)->hdr));
}

static int32_t all_env(KeelRt *rt, KeelFrame *frame, int32_t dst) {
    Environment env = {0};
    const char *error = inherit_env(&env, true);
    size_t mark = rt->temp_root_count, list = 0;
    if (!error) {
        if (env.len > 1) qsort(env.entries, env.len, sizeof(char *), cmp_env_keys);
        list = keel_gc_root_push(rt, keel_val_obj(&keel_alloc_list(rt, env.len)->hdr));
        for (size_t i = 0; i < env.len; i++) {
            const char *key = env.entries[i], *eq = strchr(key, '=');
            size_t roots[2];
            roots[0] = root_text(rt, key, (size_t)(eq - key));
            roots[1] = root_text(rt, eq + 1, strlen(eq + 1));
            KeelObjTuple *pair = alloc_tuple_rooted(rt, roots, 2);
            size_t item = keel_gc_root_push(rt, keel_val_obj(&pair->hdr));
            keel_list_push_rooted(rt, list, item);
            keel_gc_root_pop(rt, roots[0]);
        }
    }
    free_env(&env);
    int32_t st = finish_result_rooted(rt, frame, dst, error, list);
    keel_gc_root_pop(rt, mark);
    return st;
}

typedef struct {
    char **argv;
    Environment env;
    const char *path;
    char *cwd;
    const uint8_t *input;
    size_t input_len;
    int64_t timeout_ms;
    bool inherit_stdin;
    bool inherit_stdio;
    KeelStrBuf output[2];
    int64_t code;
} Process;

/* All argument slots are live until the OS exchange finishes. No GC allocation
   or callback runs while argv and input borrow their backing storage. */
static bool optional_string(KeelVal v, KeelObjString **value) {
    KeelObjVariant *opt = (KeelObjVariant *)keel_val_as_obj(v);
    *value = NULL;
    if (!opt || opt->hdr.kind != KEEL_OBJ_VARIANT) return false;
    if (!opt->len) return !strcmp(opt->tag, "None");
    if (opt->len != 1 || strcmp(opt->tag, "Some")) return false;
    *value = (KeelObjString *)keel_val_as_obj(opt->items[0]);
    return *value && (*value)->hdr.kind == KEEL_OBJ_STRING && !has_nul_str(*value);
}

static const char *prepare_process(Process *p, KeelFrame *frame, const int32_t *args, bool extended) {
    KeelObjString *prog = expect_string_slot(frame, args[0]);
    KeelVal *slots = frame->hdr.slots;
    KeelObjList *list = (KeelObjList *)keel_val_as_obj(slots[args[1]]);
    if (!prog || !prog->len || has_nul_str(prog) || !list || list->hdr.kind != KEEL_OBJ_LIST)
        return "io error";
    p->argv = calloc(list->len + 2, sizeof(char *));
    if (!p->argv) return "io error";
    p->argv[0] = prog->data;
    for (size_t i = 0; i < list->len; i++) {
        KeelObjString *arg = (KeelObjString *)keel_val_as_obj(keel_list_get(list, i));
        if (!arg || arg->hdr.kind != KEEL_OBJ_STRING || has_nul_str(arg)) return "io error";
        p->argv[i + 1] = arg->data;
    }
    const char *error = inherit_env(&p->env, false);
    if (error) return error;
    if (extended) {
        KeelObjBytes *input = (KeelObjBytes *)keel_val_as_obj(slots[args[2]]);
        KeelObjList *vars = (KeelObjList *)keel_val_as_obj(slots[args[3]]);
        KeelObjString *cwd;
        if (!input || input->hdr.kind != KEEL_OBJ_BYTES || !vars || vars->hdr.kind != KEEL_OBJ_LIST ||
            !optional_string(slots[args[4]], &cwd) || (cwd && !cwd->len) ||
            slots[args[5]].tag != KEEL_VAL_INT) return "io error";
        p->input_len = input->len;
        if (input->len) p->input = input->buf->data + input->start;
        p->timeout_ms = slots[args[5]].payload;
        for (size_t i = 0; i < vars->len; i++) {
            KeelObjTuple *pair = (KeelObjTuple *)keel_val_as_obj(keel_list_get(vars, i));
            if (!pair || pair->hdr.kind != KEEL_OBJ_TUPLE || pair->len != 2) return "io error";
            KeelObjString *key = (KeelObjString *)keel_val_as_obj(pair->items[0]), *val;
            if (!key || key->hdr.kind != KEEL_OBJ_STRING) return "io error";
            /* Host_file.Os.run_with drops invalid keys before checking values. */
            if (key->len == sizeof(KEEL_HOST_INHERIT_STDIN) - 1 &&
                !memcmp(key->data, KEEL_HOST_INHERIT_STDIN, key->len)) {
                if (!optional_string(pair->items[1], &val)) return "io error";
                p->inherit_stdin = val && val->len == 1 && val->data[0] == '1';
                continue;
            }
            if (key->len == sizeof(KEEL_HOST_INHERIT_STDIO) - 1 &&
                !memcmp(key->data, KEEL_HOST_INHERIT_STDIO, key->len)) {
                if (!optional_string(pair->items[1], &val)) return "io error";
                p->inherit_stdio = val && val->len == 1 && val->data[0] == '1';
                if (p->inherit_stdio) p->inherit_stdin = true;
                continue;
            }
            if (!key->len || has_nul_str(key) || strchr(key->data, '=') ||
                is_reserved_env_name(key->data, key->len)) continue;
            if (!optional_string(pair->items[1], &val) ||
                !set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
        }
        if (cwd && (error = canonical_path(cwd->data, &p->cwd))) return error;
    }
    size_t path = find_env(&p->env, "PATH", 4);
    if (path < p->env.len) p->path = p->env.entries[path] + 5;
    return NULL;
}

#ifdef __wasi__
static const char *run_process(Process *p) {
    (void)p;
    return "io error";
}
#elif !defined(_WIN32)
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
static const char *exchange_pipes(Process *p, pid_t pid, int fds[4], int64_t start) {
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
            int64_t left = p->timeout_ms - (monotonic_ns() - start) / 1000000;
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
                    return map_spawn_errno(e);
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

static const char *run_process(Process *p) {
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
    int64_t start = monotonic_ns();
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
#else
/* CreateProcessW searches the parent's PATH and directory even when passed
   an environment block. Resolve against the child's overrides ourselves. */
static const char *resolve_windows_program(const Process *p, wchar_t **app) {
    const char *name = p->argv[0];
    bool direct = strpbrk(name, "/\\") != NULL;
    bool suffix = !direct && !strchr(name, '.');
    const char *dir = direct || !p->path ? "" : p->path;
    const char *error = "missing";
    for (;;) {
        const char *end = strchr(dir, ';');
        size_t len = end ? (size_t)(end - dir) : strlen(dir);
        const char *base = direct ? name : dir;
        bool absolute = *base == '\\' || *base == '/' || (base[0] && base[1] == ':');
        KeelStrBuf path = {0};
        if (p->cwd && !absolute) {
            keel_sb_append_str(&path, p->cwd);
            keel_sb_append_char(&path, '\\');
        }
        if (len) {
            keel_sb_append_mem(&path, dir, len);
            keel_sb_append_char(&path, '\\');
        } else if (!direct && !p->cwd) {
            keel_sb_append_str(&path, ".\\");
        }
        keel_sb_append_str(&path, name);
        if (suffix) keel_sb_append_str(&path, ".exe");
        wchar_t *candidate = to_wide(path.data);
        keel_sb_free(&path);
        if (!candidate) return "io error";
        DWORD attr = GetFileAttributesW(candidate);
        if (attr != INVALID_FILE_ATTRIBUTES && !(attr & FILE_ATTRIBUTE_DIRECTORY)) {
            *app = candidate;
            return NULL;
        }
        if (attr != INVALID_FILE_ATTRIBUTES || GetLastError() == ERROR_ACCESS_DENIED) error = "denied";
        free(candidate);
        if (!end) return error;
        dir = end + 1;
    }
}

/* CRT quoting: backslashes double only before a quote or the closing quote. */
static wchar_t *command_line(char **argv) {
    KeelStrBuf cmd = {0};
    for (size_t i = 0; argv[i]; i++) {
        if (i) keel_sb_append_char(&cmd, ' ');
        /* Leave plain switches unquoted. Some Windows programs parse the
           raw command line themselves, including cmd.exe's /C switch. */
        if (*argv[i] && !strpbrk(argv[i], " \t\"")) {
            keel_sb_append_str(&cmd, argv[i]);
            continue;
        }
        keel_sb_append_char(&cmd, '"');
        const char *p = argv[i];
        for (;;) {
            size_t n = strspn(p, "\\");
            keel_sb_append_mem(&cmd, p, n);
            if (p[n] == '"' || !p[n]) keel_sb_append_mem(&cmd, p, n);
            p += n;
            if (!*p) break;
            if (*p == '"') keel_sb_append_char(&cmd, '\\');
            keel_sb_append_char(&cmd, *p++);
        }
        keel_sb_append_char(&cmd, '"');
    }
    wchar_t *result = to_wide(cmd.data);
    keel_sb_free(&cmd);
    return result;
}

static int cmp_windows_env(const void *a, const void *b) {
    return _stricmp(*(char *const *)a, *(char *const *)b);
}

static wchar_t *windows_env(Environment *env) {
    if (env->len > 1) qsort(env->entries, env->len, sizeof(char *), cmp_windows_env);
    size_t cap = 2, pos = 0;
    for (size_t i = 0; i < env->len; i++) cap += strlen(env->entries[i]) + 1;
    wchar_t *block = calloc(cap, sizeof(*block));
    if (!block) return NULL;
    for (size_t i = 0; i < env->len; i++) {
        int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, env->entries[i], -1,
                                    block + pos, (int)(cap - pos));
        if (!n) { free(block); return NULL; }
        pos += (size_t)n;
    }
    return block;
}

typedef struct {
    HANDLE pipe;
    const uint8_t *input;
    size_t len;
    KeelStrBuf *output;
} PipeWorker;

static DWORD WINAPI pump_pipe(void *arg) {
    PipeWorker *w = arg;
    DWORD result = 0;
    char chunk[16384];
    while (w->output || w->len) {
        DWORD n = 0;
        BOOL ok = w->output ? ReadFile(w->pipe, chunk, sizeof(chunk), &n, NULL)
                            : WriteFile(w->pipe, w->input,
                                        w->len < sizeof(chunk) ? (DWORD)w->len : sizeof(chunk), &n, NULL);
        if (!ok) {
            DWORD e = GetLastError();
            if (e != ERROR_BROKEN_PIPE && e != ERROR_NO_DATA && e != ERROR_HANDLE_EOF) result = 1;
            break;
        }
        if (!n) break;
        if (w->output) {
            if (n > KEEL_MAX_PROC_OUTPUT - w->output->len) { result = 1; break; }
            keel_sb_append_mem(w->output, chunk, n);
        } else {
            w->input += n;
            w->len -= n;
        }
    }
    CloseHandle(w->pipe);
    return result;
}

static const char *wait_process(Process *p, HANDLE process, HANDLE threads[3], int64_t start) {
    HANDLE pending[4] = {process};
    DWORD total = 1;
    for (int i = 0; i < 3; i++) if (threads[i]) pending[total++] = threads[i];
    for (DWORD count = total; count; count--) {
        DWORD timeout = INFINITE;
        if (p->timeout_ms > 0) {
            int64_t left = p->timeout_ms - (monotonic_ns() - start) / 1000000;
            if (left <= 0) return "timeout";
            timeout = left >= INFINITE ? INFINITE - 1 : (DWORD)left;
        }
        DWORD idx = WaitForMultipleObjects(count, pending, FALSE, timeout);
        if (idx == WAIT_TIMEOUT) return "timeout";
        if (idx >= count) return "io error";
        DWORD code;
        if (pending[idx] == process) {
            if (!GetExitCodeProcess(process, &code)) return "io error";
            p->code = code;
        } else if (!GetExitCodeThread(pending[idx], &code) || code) {
            return "io error";
        }
        pending[idx] = pending[count - 1];
    }
    return NULL;
}

static const char *run_process(Process *p) {
    wchar_t *app = NULL;
    const char *error = resolve_windows_program(p, &app);
    if (error) return error;
    error = "io error";
    wchar_t *cmd = command_line(p->argv);
    wchar_t *dir = p->cwd ? to_wide(p->cwd) : NULL;
    wchar_t *env = windows_env(&p->env);
    HANDLE job = CreateJobObjectW(NULL, NULL);
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
    SECURITY_ATTRIBUTES sa = {sizeof(sa), NULL, TRUE};
    STARTUPINFOEXW si = {0};
    PROCESS_INFORMATION pi = {0};
    SIZE_T size = 0;
    BOOL initialized = FALSE;
    HANDLE child[3] = {0}, parent[3] = {0}, threads[3] = {0};
    PipeWorker workers[3] = {0};
    int64_t start = monotonic_ns();
    if (!cmd || (p->cwd && !dir) || !env || !job) goto done;
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof(limits)))
        goto done;
    for (int i = 0; i < 3; i++) {
        if ((i == 0 && p->inherit_stdin) || p->inherit_stdio) {
            DWORD std_id = i == 0 ? STD_INPUT_HANDLE : (i == 1 ? STD_OUTPUT_HANDLE : STD_ERROR_HANDLE);
            HANDLE h = GetStdHandle(std_id);
            if (h && h != INVALID_HANDLE_VALUE &&
                DuplicateHandle(GetCurrentProcess(), h, GetCurrentProcess(), &child[i], 0, TRUE,
                                DUPLICATE_SAME_ACCESS)) continue;
            if (i == 0) {
                p->inherit_stdin = false;
                p->input = NULL;
                p->input_len = 0;
            }
        }
        if (!CreatePipe(i ? &parent[i] : &child[i], i ? &child[i] : &parent[i], &sa, 0) ||
            !SetHandleInformation(parent[i], HANDLE_FLAG_INHERIT, 0)) goto done;
    }
    if (p->inherit_stdio) { fflush(stdout); fflush(stderr); }
    si.StartupInfo.cb = sizeof(si);
    si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    si.StartupInfo.hStdInput = child[0];
    si.StartupInfo.hStdOutput = child[1];
    si.StartupInfo.hStdError = child[2];
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    si.lpAttributeList = malloc(size);
    if (!si.lpAttributeList) goto done;
    initialized = InitializeProcThreadAttributeList(si.lpAttributeList, 1, 0, &size);
    if (!initialized || !UpdateProcThreadAttribute(si.lpAttributeList, 0,
            PROC_THREAD_ATTRIBUTE_HANDLE_LIST, child, sizeof(child), NULL, NULL)) goto done;
    if (!CreateProcessW(app, cmd, NULL, NULL, TRUE,
                        CREATE_SUSPENDED | CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT,
                        env, dir, &si.StartupInfo, &pi)) {
        error = win_error(GetLastError());
        goto done;
    }
    if (!AssignProcessToJobObject(job, pi.hProcess) || ResumeThread(pi.hThread) == (DWORD)-1) {
        TerminateProcess(pi.hProcess, 1);
        goto done;
    }
    for (int i = 0; i < 3; i++) {
        CloseHandle(child[i]);
        child[i] = NULL;
        if ((i == 0 && p->inherit_stdin) || (p->inherit_stdio && !parent[i])) continue; /* child owns the handle */
        workers[i].pipe = parent[i];
        if (i) workers[i].output = &p->output[i - 1];
        else { workers[i].input = p->input; workers[i].len = p->input_len; }
        threads[i] = CreateThread(NULL, 0, pump_pipe, &workers[i], 0, NULL);
        if (!threads[i]) goto done;
        parent[i] = NULL; /* worker now owns this end */
    }
    error = wait_process(p, pi.hProcess, threads, start);
done:
    /* Close the job and every unowned pipe before joining blocked workers. */
    if (job) CloseHandle(job);
    for (int i = 0; i < 3; i++) {
        if (child[i]) CloseHandle(child[i]);
        if (parent[i]) CloseHandle(parent[i]);
    }
    for (int i = 0; i < 3; i++) {
        if (!threads[i]) continue;
        WaitForSingleObject(threads[i], INFINITE);
        CloseHandle(threads[i]);
    }
    if (pi.hThread) CloseHandle(pi.hThread);
    if (pi.hProcess) {
        WaitForSingleObject(pi.hProcess, INFINITE);
        CloseHandle(pi.hProcess);
    }
    if (initialized) DeleteProcThreadAttributeList(si.lpAttributeList);
    free(si.lpAttributeList);
    free(app);
    free(cmd);
    free(dir);
    free(env);
    return error;
}
#endif

#ifdef _WIN32
static const char *map_file_win_error(DWORD code, bool reading) {
    if (reading && (code == ERROR_FILE_NOT_FOUND || code == ERROR_PATH_NOT_FOUND || code == ERROR_INVALID_DRIVE)) {
        return "missing";
    }
    if (code == ERROR_ACCESS_DENIED || code == ERROR_SHARING_VIOLATION || code == ERROR_PRIVILEGE_NOT_HELD) {
        return "denied";
    }
    return "io error";
}
#else
static const char *map_file_errno(int code, bool reading) {
    if (reading && code == ENOENT) return "missing";
    if (code == EACCES || code == EPERM) return "denied";
    return "io error";
}
#endif

static int32_t read_file_bytes_direct(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                      KeelObjString *path) {
    if (path->len == 0 || has_nul_str(path)) {
        return finish_result_rooted(rt, frame, dst, "io error", 0);
    }
#ifdef _WIN32
    wchar_t *wide = to_wide(path->data);
    if (!wide) return finish_result_rooted(rt, frame, dst, "io error", 0);
    HANDLE h = CreateFileW(wide, GENERIC_READ,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING,
                           FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    DWORD open_err = GetLastError();
    free(wide);
    if (h == INVALID_HANDLE_VALUE) {
        return finish_result_rooted(rt, frame, dst, map_file_win_error(open_err, true), 0);
    }
    BY_HANDLE_FILE_INFORMATION fi;
    if (!GetFileInformationByHandle(h, &fi)) {
        DWORD e = GetLastError();
        CloseHandle(h);
        return finish_result_rooted(rt, frame, dst, map_file_win_error(e, true), 0);
    }
    if (fi.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
        CloseHandle(h);
        return finish_result_rooted(rt, frame, dst, "io error", 0);
    }
    uint64_t fsize64 = ((uint64_t)fi.nFileSizeHigh << 32) | (uint64_t)fi.nFileSizeLow;
#else
    int flags = O_RDONLY;
#ifdef O_CLOEXEC
    flags |= O_CLOEXEC;
#endif
    int fd = open(path->data, flags);
    if (fd < 0) {
        return finish_result_rooted(rt, frame, dst, map_file_errno(errno, true), 0);
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int e = errno;
        close(fd);
        return finish_result_rooted(rt, frame, dst, map_file_errno(e, true), 0);
    }
    if (S_ISDIR(st.st_mode)) {
        close(fd);
        return finish_result_rooted(rt, frame, dst, "io error", 0);
    }
    uint64_t fsize64 = (S_ISREG(st.st_mode) && st.st_size > 0) ? (uint64_t)st.st_size : 0u;
#endif
    if (fsize64 > (uint64_t)(SIZE_MAX - sizeof(KeelObjByteBuf))) {
#ifdef _WIN32
        CloseHandle(h);
#else
        close(fd);
#endif
        return finish_result_rooted(rt, frame, dst, "io error", 0);
    }

    size_t mark = rt->temp_root_count;
    size_t cap = (size_t)fsize64;
    size_t total = 0;
    size_t r_buf = 0;
    bool has_buf = false;
    const char *error = NULL;

    if (cap > 0) {
        KeelObjByteBuf *buf = keel_alloc_byte_buf(rt, cap);
        r_buf = keel_gc_root_push(rt, keel_val_obj(&buf->hdr));
        has_buf = true;
        while (total < cap) {
            size_t want = cap - total;
            if (want > 0x40000000u) want = 0x40000000u;
#ifdef _WIN32
            DWORD got = 0;
            if (!ReadFile(h, buf->data + total, (DWORD)want, &got, NULL)) {
                error = map_file_win_error(GetLastError(), true);
                break;
            }
            if (got == 0) break;
            total += (size_t)got;
#else
            ssize_t got = read(fd, buf->data + total, want);
            if (got < 0 && errno == EINTR) continue;
            if (got < 0) { error = map_file_errno(errno, true); break; }
            if (got == 0) break;
            total += (size_t)got;
#endif
        }
    }

    /* Handle files with 0 reported size (e.g. /proc, FIFO) or concurrent growth past fsize. */
    if (!error && total == cap) {
        uint8_t extra[8192];
        for (;;) {
#ifdef _WIN32
            DWORD got = 0;
            if (!ReadFile(h, extra, (DWORD)sizeof(extra), &got, NULL)) {
                error = map_file_win_error(GetLastError(), true);
                break;
            }
            if (got == 0) break;
            size_t n = (size_t)got;
#else
            ssize_t got = read(fd, extra, sizeof(extra));
            if (got < 0 && errno == EINTR) continue;
            if (got < 0) { error = map_file_errno(errno, true); break; }
            if (got == 0) break;
            size_t n = (size_t)got;
#endif
            if (!has_buf) {
                size_t ncap = n < 4096u ? 4096u : n;
                KeelObjByteBuf *nb = keel_alloc_byte_buf(rt, ncap);
                r_buf = keel_gc_root_push(rt, keel_val_obj(&nb->hdr));
                has_buf = true;
                cap = ncap;
            } else if (n > cap - total) {
                size_t need = total + n;
                if (need < total || need > SIZE_MAX - sizeof(KeelObjByteBuf)) {
                    error = "io error";
                    break;
                }
                size_t ncap = cap ? cap : 4096u;
                while (ncap < need) {
                    if (ncap > SIZE_MAX / 2) { ncap = need; break; }
                    ncap *= 2;
                }
                KeelObjByteBuf *nb = keel_alloc_byte_buf(rt, ncap);
                KeelObjByteBuf *old = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
                if (total > 0) memcpy(nb->data, old->data, total);
                rt->temp_roots[r_buf] = keel_val_obj(&nb->hdr);
                cap = ncap;
            }
            KeelObjByteBuf *cur = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[r_buf]);
            memcpy(cur->data + total, extra, n);
            total += n;
        }
    }

#ifdef _WIN32
    if (!CloseHandle(h) && !error) error = map_file_win_error(GetLastError(), true);
#else
    if (close(fd) != 0 && !error) error = map_file_errno(errno, true);
#endif

    size_t r_ok = 0;
    if (!error) {
        KeelObjBytes *bs = (total == 0)
            ? keel_alloc_bytes_copy(rt, NULL, 0)
            : keel_alloc_bytes_view(rt, r_buf, 0, total);
        r_ok = keel_gc_root_push(rt, keel_val_obj(&bs->hdr));
    }
    int32_t res_st = finish_result_rooted(rt, frame, dst, error, r_ok);
    keel_gc_root_pop(rt, mark);
    return res_st;
}

#ifdef _WIN32
static int32_t write_file_bytes_direct_win(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                           KeelObjString *path, KeelObjBytes *bs) {
    if (path->len == 0 || has_nul_str(path)) {
        return finish_result_rooted(rt, frame, dst, "io error", 0);
    }
    wchar_t *wide = to_wide(path->data);
    if (!wide) return finish_result_rooted(rt, frame, dst, "io error", 0);
    HANDLE h = CreateFileW(wide, GENERIC_WRITE,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, CREATE_ALWAYS,
                           FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    DWORD open_err = GetLastError();
    free(wide);
    const char *error = NULL;
    if (h == INVALID_HANDLE_VALUE) {
        error = map_file_win_error(open_err, false);
    } else {
        if (bs->len > 0 && !bs->buf) abort();
        const uint8_t *data = (bs->len > 0) ? (bs->buf->data + bs->start) : (const uint8_t *)"";
        size_t rem = bs->len;
        while (rem > 0) {
            size_t chunk = rem > 0x40000000u ? 0x40000000u : rem;
            DWORD written = 0;
            if (!WriteFile(h, data, (DWORD)chunk, &written, NULL)) {
                error = map_file_win_error(GetLastError(), false);
                break;
            }
            if (written == 0) { error = "io error"; break; }
            data += written;
            rem -= (size_t)written;
        }
        if (!CloseHandle(h) && !error) error = map_file_win_error(GetLastError(), false);
    }
    size_t mark = rt->temp_root_count;
    size_t r_u = keel_gc_root_push(rt, keel_val_unit());
    int32_t res_st = finish_result_rooted(rt, frame, dst, error, r_u);
    keel_gc_root_pop(rt, mark);
    return res_st;
}
#endif

int32_t keel_host_os_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                        const int32_t *args, int32_t argc, int32_t span_id, bool *handled) {
    *handled = true;

    if (strcmp(op, "platform") == 0 && argc == 0) {
#ifdef _WIN32
        const char *os = "windows";
#elif defined(__APPLE__)
        const char *os = "macos";
#else
        const char *os = "linux";
#endif
#if defined(__wasm32__)
        const char *arch = "wasm32";
#elif defined(__aarch64__) || defined(_M_ARM64)
        const char *arch = "arm64";
#else
        const char *arch = "x86_64";
#endif
        size_t mark = rt->temp_root_count, roots[2];
        roots[0] = root_text(rt, os, strlen(os));
        roots[1] = root_text(rt, arch, strlen(arch));
        frame->hdr.slots[dst] = keel_val_obj(&alloc_tuple_rooted(rt, roots, 2)->hdr);
        keel_gc_root_pop(rt, mark);
        return KEEL_OK;
    }

    if (strcmp(op, "pid") == 0 && argc == 0) {
#ifdef _WIN32
        frame->hdr.slots[dst] = keel_val_int(GetCurrentProcessId());
#elif defined(__wasi__)
        frame->hdr.slots[dst] = keel_val_int(1);
#else
        frame->hdr.slots[dst] = keel_val_int(getpid());
#endif
        return KEEL_OK;
    }

    if (strcmp(op, "monotonic_ns") == 0 && argc == 0) {
        frame->hdr.slots[dst] = keel_val_int(monotonic_ns());
        return KEEL_OK;
    }

    if (strcmp(op, "all_env") == 0 && argc == 0) return all_env(rt, frame, dst);

    if ((strcmp(op, "realpath") == 0 && argc == 1) ||
        (strcmp(op, "executable_path") == 0 && argc == 0) ||
        (strcmp(op, "create_file_excl") == 0 && argc == 2) ||
        (strcmp(op, "file_lock") == 0 && argc == 1) ||
        (strcmp(op, "file_unlock") == 0 && argc == 1)) {
        KeelObjString *path = NULL;
        bool unlock = strcmp(op, "file_unlock") == 0;
        if (argc && !unlock) {
            path = expect_string_slot(frame, args[0]);
            if (!path) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
            if (!path->len || has_nul_str(path)) return finish_result_rooted(rt, frame, dst, "io error", 0);
        }
        const char *error;
        KeelVal payload = keel_val_unit();
        if (unlock) {
            KeelVal token = frame->hdr.slots[args[0]];
            error = token.tag == KEEL_VAL_INT ? release_lock(rt, token.payload) : "io error";
        } else if (strcmp(op, "file_lock") == 0) {
            error = acquire_lock(rt, path->data);
            payload = keel_val_int(rt->next_lock_token);
        } else if (strcmp(op, "create_file_excl") == 0) {
            KeelObjBytes *b = (KeelObjBytes *)keel_val_as_obj(frame->hdr.slots[args[1]]);
            if (!b || b->hdr.kind != KEEL_OBJ_BYTES)
                return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
            error = create_exclusive(path->data, b->len ? b->buf->data + b->start : NULL, b->len);
        } else {
            char *resolved = NULL;
            error = canonical_path(path ? path->data : NULL, &resolved);
            if (!error) payload = keel_val_obj(&keel_alloc_string(rt, resolved, strlen(resolved))->hdr);
            free(resolved);
        }
        size_t root = keel_gc_root_push(rt, payload);
        int32_t st = finish_result_rooted(rt, frame, dst, error, root);
        keel_gc_root_pop(rt, root);
        return st;
    }

    if (strcmp(op, "get_env") == 0 && argc == 1) {
        KeelObjString *name = expect_string_slot(frame, args[0]);
        if (!name) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        size_t mark = rt->temp_root_count;
        if (name->len == 0 || has_nul_str(name) || memchr(name->data, '=', name->len) != NULL) {
            return finish_result_rooted(rt, frame, dst, "io error", 0);
        }
        if (is_reserved_env_name(name->data, name->len)) {
            KeelObjVariant *none = keel_alloc_variant0(rt, "Option", "None");
            size_t r = keel_gc_root_push(rt, keel_val_obj(&none->hdr));
            int32_t st = finish_result_rooted(rt, frame, dst, NULL, r);
            keel_gc_root_pop(rt, mark);
            return st;
        }
        const char *val = getenv(name->data);
        if (!val) {
            KeelObjVariant *none = keel_alloc_variant0(rt, "Option", "None");
            size_t r = keel_gc_root_push(rt, keel_val_obj(&none->hdr));
            int32_t st = finish_result_rooted(rt, frame, dst, NULL, r);
            keel_gc_root_pop(rt, mark);
            return st;
        }
        size_t vlen = strlen(val);
        if (!keel_utf8_is_valid((const uint8_t *)val, vlen)) {
            return finish_result_rooted(rt, frame, dst, "invalid UTF-8", 0);
        }
        KeelObjString *vs = keel_alloc_string(rt, val, vlen);
        size_t rv = keel_gc_root_push(rt, keel_val_obj(&vs->hdr));
        KeelObjVariant *some = keel_alloc_variant1(rt, "Option", "Some", rv);
        size_t rs = keel_gc_root_push(rt, keel_val_obj(&some->hdr));
        int32_t st = finish_result_rooted(rt, frame, dst, NULL, rs);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (strcmp(op, "current_dir") == 0 && argc == 0) {
        size_t cap = 1024;
        char *buf = (char *)malloc(cap);
        if (!buf) return finish_result_rooted(rt, frame, dst, "io error", 0);
        const char *err_tag = NULL;
        for (;;) {
#ifdef _WIN32
            if (_getcwd(buf, (int)cap) != NULL) break;
#else
            if (getcwd(buf, cap) != NULL) break;
#endif
            if (errno == ERANGE && cap < 1024u * 1024u) {
                cap *= 2;
                char *next = (char *)realloc(buf, cap);
                if (!next) { err_tag = "io error"; break; }
                buf = next;
                continue;
            }
            err_tag = map_os_errno(errno);
            break;
        }
        size_t len = err_tag ? 0 : strlen(buf);
        if (!err_tag && !keel_utf8_is_valid((const uint8_t *)buf, len)) err_tag = "invalid UTF-8";
        size_t mark = rt->temp_root_count;
        size_t r = 0;
        if (!err_tag) {
            KeelObjString *s = keel_alloc_string(rt, buf, len);
            r = keel_gc_root_push(rt, keel_val_obj(&s->hdr));
        }
        free(buf);
        int32_t st = finish_result_rooted(rt, frame, dst, err_tag, r);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (strcmp(op, "read_dir") == 0 && argc == 1) {
        KeelObjString *path = expect_string_slot(frame, args[0]);
        if (!path) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        if (path->len == 0 || has_nul_str(path))
            return finish_result_rooted(rt, frame, dst, "io error", 0);
        char **names = NULL;
        size_t count = 0, cap = 0;
        const char *err_tag = NULL;
#ifdef _WIN32
        KeelStrBuf pattern = {0};
        keel_sb_append_str(&pattern, path->data);
        keel_sb_append_str(&pattern, "\\*");
        wchar_t *wide = to_wide(pattern.data);
        keel_sb_free(&pattern);
        if (!wide) return finish_result_rooted(rt, frame, dst, "io error", 0);
        WIN32_FIND_DATAW entry;
        HANDLE dir = FindFirstFileW(wide, &entry);
        DWORD e = GetLastError();
        free(wide);
        if (dir == INVALID_HANDLE_VALUE && e != ERROR_FILE_NOT_FOUND)
            return finish_result_rooted(rt, frame, dst, win_error(e), 0);
        bool first = true;
        while (dir != INVALID_HANDLE_VALUE) {
            if (!first && !FindNextFileW(dir, &entry)) {
                if (GetLastError() != ERROR_NO_MORE_FILES) err_tag = win_error(GetLastError());
                break;
            }
            first = false;
            if (!wcscmp(entry.cFileName, L".") || !wcscmp(entry.cFileName, L"..")) continue;
            char *name = to_utf8(entry.cFileName);
            if (!name) { err_tag = win_error(GetLastError()); break; }
#else
        DIR *dir = opendir(path->data);
        if (!dir) return finish_result_rooted(rt, frame, dst, map_os_errno(errno), 0);
        for (;;) {
            errno = 0;
            struct dirent *ent = readdir(dir);
            if (!ent) {
                if (errno != 0) err_tag = map_os_errno(errno);
                break;
            }
            if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
            if (!keel_utf8_is_valid((const uint8_t *)ent->d_name, strlen(ent->d_name))) {
                err_tag = "invalid UTF-8";
                break;
            }
            char *name = strdup(ent->d_name);
            if (!name) { err_tag = "io error"; break; }
#endif
            if (count == cap) {
                size_t ncap = cap ? cap * 2 : 16;
                char **next = realloc(names, ncap * sizeof(char *));
                if (!next) { free(name); err_tag = "io error"; break; }
                names = next;
                cap = ncap;
            }
            names[count++] = name;
        }
#ifdef _WIN32
        if (dir != INVALID_HANDLE_VALUE) FindClose(dir);
#else
        closedir(dir);
#endif
        if (!err_tag && count > 1) qsort(names, count, sizeof(char *), cmp_cstr_ptr);
        size_t mark = rt->temp_root_count;
        size_t r_list = 0;
        if (!err_tag) {
            KeelObjList *lst = keel_alloc_list(rt, count);
            r_list = keel_gc_root_push(rt, keel_val_obj(&lst->hdr));
            for (size_t i = 0; i < count; i++) {
                KeelObjString *es = keel_alloc_string(rt, names[i], strlen(names[i]));
                size_t r_el = keel_gc_root_push(rt, keel_val_obj(&es->hdr));
                keel_list_push_rooted(rt, r_list, r_el);
                keel_gc_root_pop(rt, r_el);
            }
        }
        for (size_t i = 0; i < count; i++) free(names[i]);
        free(names);
        int32_t st = finish_result_rooted(rt, frame, dst, err_tag, r_list);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if ((strcmp(op, "create_dir") == 0 || strcmp(op, "remove_dir") == 0 ||
         strcmp(op, "remove_file") == 0) && argc == 1) {
        KeelObjString *path = expect_string_slot(frame, args[0]);
        if (!path) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        const char *err_tag = NULL;
        if (path->len == 0 || has_nul_str(path)) {
            err_tag = "io error";
        } else {
            int rc = 0;
            if (strcmp(op, "create_dir") == 0) {
#ifdef _WIN32
                rc = _mkdir(path->data);
#else
                rc = mkdir(path->data, 0777);
#endif
            } else if (strcmp(op, "remove_dir") == 0) {
#ifdef _WIN32
                rc = _rmdir(path->data);
#else
                rc = rmdir(path->data);
#endif
            } else {
#ifdef _WIN32
                rc = remove(path->data);
#else
                rc = unlink(path->data);
#endif
            }
            if (rc != 0) err_tag = map_os_errno(errno);
        }
        size_t mark = rt->temp_root_count;
        size_t r_u = keel_gc_root_push(rt, keel_val_unit());
        int32_t st = finish_result_rooted(rt, frame, dst, err_tag, r_u);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (strcmp(op, "rename") == 0 && argc == 2) {
        KeelObjString *src = expect_string_slot(frame, args[0]);
        KeelObjString *dst_p = expect_string_slot(frame, args[1]);
        if (!src || !dst_p) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        const char *err_tag = NULL;
        if (src->len == 0 || dst_p->len == 0 || has_nul_str(src) || has_nul_str(dst_p)) {
            err_tag = "io error";
        } else if (rename(src->data, dst_p->data) != 0) {
            err_tag = map_os_errno(errno);
        }
        size_t mark = rt->temp_root_count;
        size_t r_u = keel_gc_root_push(rt, keel_val_unit());
        int32_t st = finish_result_rooted(rt, frame, dst, err_tag, r_u);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (strcmp(op, "metadata") == 0 && argc == 1) {
        KeelObjString *path = expect_string_slot(frame, args[0]);
        if (!path) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        if (path->len == 0 || has_nul_str(path))
            return finish_result_rooted(rt, frame, dst, "io error", 0);
        const char *kind = "other";
#ifdef _WIN32
        wchar_t *wide = to_wide(path->data);
        if (!wide) return finish_result_rooted(rt, frame, dst, "io error", 0);
        WIN32_FILE_ATTRIBUTE_DATA attr;
        BOOL ok = GetFileAttributesExW(wide, GetFileExInfoStandard, &attr);
        DWORD e = GetLastError();
        free(wide);
        if (!ok) return finish_result_rooted(rt, frame, dst, win_error(e), 0);
        if (attr.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) kind = "symlink";
        else if (attr.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) kind = "dir";
        else kind = "file";
        int64_t size = (int64_t)(((uint64_t)attr.nFileSizeHigh << 32) | attr.nFileSizeLow);
#else
        struct stat stbuf;
        if (lstat(path->data, &stbuf) != 0)
            return finish_result_rooted(rt, frame, dst, map_os_errno(errno), 0);
        if (S_ISREG(stbuf.st_mode)) kind = "file";
        else if (S_ISDIR(stbuf.st_mode)) kind = "dir";
        else if (S_ISLNK(stbuf.st_mode)) kind = "symlink";
        int64_t size = (int64_t)stbuf.st_size;
#endif
        size_t mark = rt->temp_root_count;
        KeelObjString *ks = keel_alloc_string(rt, kind, strlen(kind));
        size_t rk = keel_gc_root_push(rt, keel_val_obj(&ks->hdr));
        size_t rs = keel_gc_root_push(rt, keel_val_int(size));
        size_t tup_roots[2] = { rk, rs };
        KeelObjTuple *tup = alloc_tuple_rooted(rt, tup_roots, 2);
        size_t rtup = keel_gc_root_push(rt, keel_val_obj(&tup->hdr));
        int32_t st = finish_result_rooted(rt, frame, dst, NULL, rtup);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if ((strcmp(op, "run") == 0 && argc == 2) || (strcmp(op, "run_with") == 0 && argc == 6)) {
        Process p = {0};
        const char *error = prepare_process(&p, frame, args, argc == 6);
        if (!error) error = run_process(&p);
        free(p.argv);
        free(p.cwd);
        free_env(&p.env);
        size_t mark = rt->temp_root_count, result = 0;
        if (!error) {
            size_t roots[3];
            roots[0] = keel_gc_root_push(rt, keel_val_int(p.code));
            for (size_t i = 0; i < 2; i++) {
                KeelObjBytes *b = keel_alloc_bytes_copy(rt, (const uint8_t *)p.output[i].data, p.output[i].len);
                roots[i + 1] = keel_gc_root_push(rt, keel_val_obj(&b->hdr));
            }
            KeelObjTuple *tup = alloc_tuple_rooted(rt, roots, 3);
            result = keel_gc_root_push(rt, keel_val_obj(&tup->hdr));
        }
        keel_sb_free(&p.output[0]);
        keel_sb_free(&p.output[1]);
        int32_t st = finish_result_rooted(rt, frame, dst, error, result);
        keel_gc_root_pop(rt, mark);
        return st;
    }

    if (strcmp(op, "read_file_bytes") == 0 && argc == 1) {
        KeelObjString *path = expect_string_slot(frame, args[0]);
        if (!path) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        return read_file_bytes_direct(rt, frame, dst, path);
    }
#ifdef _WIN32
    if (strcmp(op, "write_file_bytes") == 0 && argc == 2) {
        KeelObjString *path = expect_string_slot(frame, args[0]);
        KeelObjHdr *bh = keel_val_as_obj(frame->hdr.slots[args[1]]);
        if (!path || !bh || bh->kind != KEEL_OBJ_BYTES) {
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        }
        return write_file_bytes_direct_win(rt, frame, dst, path, (KeelObjBytes *)bh);
    }
#endif

    if (strncmp(op, "net_", 4) == 0) {
        return keel_reactor_sync_op(rt, frame, dst, op, args, argc, span_id, handled);
    }

    *handled = false;
    return KEEL_OK;
}
