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
#define KEEL_HOST_EXE_STAT "KEEL_HOST_EXE_STAT"
#define KEEL_HOST_EXE_BLAKE256 "KEEL_HOST_EXE_BLAKE256"
#define KEEL_HOST_BATCH_RSP "KEEL_HOST_BATCH_RSP"
#define KEEL_PAR_CLANG "KEEL_PAR_CLANG"
#define KEEL_PAR_DIR "KEEL_PAR_DIR"
#define KEEL_PAR_COUNT "KEEL_PAR_COUNT"
#define KEEL_PAR_JOBS "KEEL_PAR_JOBS"
#define KEEL_HOST_DAG_POOL "KEEL_HOST_DAG_POOL"
#define KEEL_DAG_POOL_EXE "KEEL_DAG_POOL_EXE"
#define KEEL_DAG_POOL_PLAN "KEEL_DAG_POOL_PLAN"
#define KEEL_DAG_POOL_CACHE "KEEL_DAG_POOL_CACHE"
#define KEEL_DAG_POOL_JOBS "KEEL_DAG_POOL_JOBS"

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
#ifdef _WIN32
    bool batch_rsp;
    char *par_clang;
    char *par_dir;
    char *par_count;
    char *par_jobs;
#endif
#ifndef __wasi__
    bool dag_pool;
    char *dag_exe;
    char *dag_plan;
    char *dag_cache;
    char *dag_jobs;
#endif
    KeelStrBuf output[2];
    int64_t code;
} Process;

static void free_process_fields(Process *p) {
    free(p->argv);
    free(p->cwd);
#ifdef _WIN32
    free(p->par_clang);
    free(p->par_dir);
    free(p->par_count);
    free(p->par_jobs);
#endif
#ifndef __wasi__
    free(p->dag_exe);
    free(p->dag_plan);
    free(p->dag_cache);
    free(p->dag_jobs);
#endif
    free_env(&p->env);
}

#ifndef __wasi__
static bool capture_override_str(char **slot, KeelObjString *val) {
    free(*slot);
    *slot = NULL;
    if (!val) return true;
    char *copy = (char *)malloc(val->len + 1);
    if (!copy) return false;
    memcpy(copy, val->data, val->len);
    copy[val->len] = '\0';
    *slot = copy;
    return true;
}

static bool parse_strict_nonneg_i32(const char *s, int32_t *out) {
    if (!s || !*s) return false;
    uint64_t acc = 0;
    for (const char *p = s; *p; p++) {
        if (*p < '0' || *p > '9') return false;
        acc = acc * 10u + (uint64_t)(*p - '0');
        if (acc > (uint64_t)INT32_MAX) return false;
    }
    *out = (int32_t)acc;
    return true;
}
#endif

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
            if (key->len == sizeof(KEEL_HOST_BATCH_RSP) - 1 &&
                !memcmp(key->data, KEEL_HOST_BATCH_RSP, key->len)) {
                if (!optional_string(pair->items[1], &val)) return "io error";
#ifdef _WIN32
                p->batch_rsp = val && val->len == 1 && val->data[0] == '1';
#endif
                continue;
            }
            if (key->len == sizeof(KEEL_HOST_DAG_POOL) - 1 &&
                !memcmp(key->data, KEEL_HOST_DAG_POOL, key->len)) {
                if (!optional_string(pair->items[1], &val)) return "io error";
#ifndef __wasi__
                p->dag_pool = val && val->len == 1 && val->data[0] == '1';
#endif
                continue;
            }
#ifndef __wasi__
            if (key->len == sizeof(KEEL_DAG_POOL_EXE) - 1 &&
                !memcmp(key->data, KEEL_DAG_POOL_EXE, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->dag_exe, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_DAG_POOL_PLAN) - 1 &&
                !memcmp(key->data, KEEL_DAG_POOL_PLAN, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->dag_plan, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_DAG_POOL_CACHE) - 1 &&
                !memcmp(key->data, KEEL_DAG_POOL_CACHE, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->dag_cache, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_DAG_POOL_JOBS) - 1 &&
                !memcmp(key->data, KEEL_DAG_POOL_JOBS, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->dag_jobs, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
#endif
#ifdef _WIN32
            if (key->len == sizeof(KEEL_PAR_CLANG) - 1 &&
                !memcmp(key->data, KEEL_PAR_CLANG, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->par_clang, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_PAR_DIR) - 1 &&
                !memcmp(key->data, KEEL_PAR_DIR, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->par_dir, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_PAR_COUNT) - 1 &&
                !memcmp(key->data, KEEL_PAR_COUNT, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->par_count, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
            if (key->len == sizeof(KEEL_PAR_JOBS) - 1 &&
                !memcmp(key->data, KEEL_PAR_JOBS, key->len)) {
                if (!optional_string(pair->items[1], &val) ||
                    !capture_override_str(&p->par_jobs, val)) return "io error";
                if (!set_env(&p->env, key->data, key->len, val ? val->data : NULL)) return "io error";
                continue;
            }
#endif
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
        DWORD tw = WaitForSingleObject(threads[i], INFINITE);
        if (tw != WAIT_OBJECT_0) abort();
        CloseHandle(threads[i]);
    }
    if (pi.hThread) CloseHandle(pi.hThread);
    if (pi.hProcess) {
        DWORD pw = WaitForSingleObject(pi.hProcess, INFINITE);
        if (pw != WAIT_OBJECT_0 && !error) error = "io error";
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

static bool is_batch_excluded_env_key(const char *entry) {
    return _strnicmp(entry, "KEEL_HOST_", 10) == 0 ||
           _strnicmp(entry, "KEEL_PAR_", 9) == 0;
}

static void strip_batch_env(Environment *env) {
    size_t i = 0;
    while (i < env->len) {
        if (is_batch_excluded_env_key(env->entries[i])) {
            free(env->entries[i]);
            env->entries[i] = env->entries[--env->len];
            env->entries[env->len] = NULL;
        } else {
            i++;
        }
    }
}

static char *normalize_batch_dir(const char *raw) {
    size_t len = strlen(raw);
    if (len == 0) return NULL;
    char *copy = (char *)malloc(len + 1);
    if (!copy) return NULL;
    for (size_t i = 0; i < len; i++) {
        copy[i] = raw[i] == '/' ? '\\' : raw[i];
    }
    copy[len] = '\0';
    while (len > 1 && copy[len - 1] == '\\' &&
           !(len == 3 && copy[1] == ':')) {
        copy[--len] = '\0';
    }
    return copy;
}

static char *format_job_path(const char *dir, int32_t idx, const char *ext) {
    size_t dlen = strlen(dir);
    bool need_sep = dlen > 0 && dir[dlen - 1] != '\\';
    int n = snprintf(NULL, 0, "%s%sjob_%d.%s", dir, need_sep ? "\\" : "", (int)idx, ext);
    if (n <= 0) return NULL;
    char *buf = (char *)malloc((size_t)n + 1);
    if (!buf) return NULL;
    snprintf(buf, (size_t)n + 1, "%s%sjob_%d.%s", dir, need_sep ? "\\" : "", (int)idx, ext);
    return buf;
}

static bool write_all_win_file(const wchar_t *path, const char *data, size_t len) {
    HANDLE h = CreateFileW(path, GENERIC_WRITE,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) return false;
    bool ok = true;
    size_t off = 0;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > 0x40000000u) chunk = 0x40000000u;
        DWORD written = 0;
        if (!WriteFile(h, data + off, (DWORD)chunk, &written, NULL) || written == 0) {
            ok = false;
            break;
        }
        off += (size_t)written;
    }
    if (!CloseHandle(h)) ok = false;
    return ok;
}

static bool write_job_rc_win(const char *dir, int32_t idx, DWORD rc) {
    char *rc_path = format_job_path(dir, idx, "rc");
    if (!rc_path) return false;
    wchar_t *rc_wide = to_wide(rc_path);
    free(rc_path);
    if (!rc_wide) return false;
    char buf[32];
    int n = snprintf(buf, sizeof(buf), "%lu\n", (unsigned long)rc);
    bool ok = n > 0 && write_all_win_file(rc_wide, buf, (size_t)n);
    free(rc_wide);
    return ok;
}

static void write_job_launch_failure_win(const char *dir, int32_t idx, const char *msg) {
    char *err_path = format_job_path(dir, idx, "err");
    if (err_path) {
        wchar_t *err_wide = to_wide(err_path);
        free(err_path);
        if (err_wide) {
            (void)write_all_win_file(err_wide, msg, strlen(msg));
            free(err_wide);
        }
    }
    (void)write_job_rc_win(dir, idx, 127u);
}

static void batch_fail_stderr(Process *p, int64_t code, const char *msg) {
    keel_sb_append_str(&p->output[1], msg);
    keel_sb_append_char(&p->output[1], '\n');
    p->code = code;
}

typedef struct {
    HANDLE proc;
    int32_t idx;
    bool in_job;
} BatchSlot;

static const char *run_batch_rsp_win(Process *p) {
    int32_t count = 0;
    int32_t jobs = 0;
    if (!p->par_clang || !*p->par_clang) {
        batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: missing or empty KEEL_PAR_CLANG");
        return NULL;
    }
    if (!p->par_dir || !*p->par_dir) {
        batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: missing or empty KEEL_PAR_DIR");
        return NULL;
    }
    if (!parse_strict_nonneg_i32(p->par_count, &count)) {
        batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: invalid KEEL_PAR_COUNT");
        return NULL;
    }
    if (!parse_strict_nonneg_i32(p->par_jobs, &jobs) || jobs < 1) {
        batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: invalid KEEL_PAR_JOBS");
        return NULL;
    }
    if (count == 0) {
        p->code = 0;
        return NULL;
    }
    if (jobs > 64) jobs = 64;
    if (jobs > count) jobs = count;

    char *norm_dir = normalize_batch_dir(p->par_dir);
    if (!norm_dir) return "io error";

    char *resolve_argv[2] = { p->par_clang, NULL };
    Process rp = *p;
    rp.argv = resolve_argv;
    wchar_t *app = NULL;
    const char *resolve_err = resolve_windows_program(&rp, &app);
    if (resolve_err) {
        keel_sb_append_str(&p->output[1], "KEEL_HOST_BATCH_RSP: could not resolve KEEL_PAR_CLANG: ");
        keel_sb_append_str(&p->output[1], resolve_err);
        keel_sb_append_char(&p->output[1], '\n');
        p->code = 127;
        free(norm_dir);
        return NULL;
    }

    strip_batch_env(&p->env);
    wchar_t *env = windows_env(&p->env);
    wchar_t *cwd_wide = p->cwd ? to_wide(p->cwd) : NULL;
    if (!env || (p->cwd && !cwd_wide)) {
        free(app);
        free(env);
        free(cwd_wide);
        free(norm_dir);
        return "io error";
    }

    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE h_nul = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                               &sa, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h_nul == INVALID_HANDLE_VALUE) {
        free(app);
        free(env);
        free(cwd_wide);
        free(norm_dir);
        return win_error(GetLastError());
    }

    HANDLE job = CreateJobObjectW(NULL, NULL);
    if (job) {
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
        limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof(limits))) {
            CloseHandle(job);
            job = NULL;
        }
    }

    SIZE_T attr_size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &attr_size);
    LPPROC_THREAD_ATTRIBUTE_LIST attr_buf = attr_size ? (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attr_size) : NULL;
    if (!attr_buf) {
        if (job) CloseHandle(job);
        CloseHandle(h_nul);
        free(app);
        free(env);
        free(cwd_wide);
        free(norm_dir);
        return "io error";
    }

    BatchSlot slots[64] = {0};
    HANDLE wait_handles[64] = {0};
    DWORD active = 0;
    int32_t next_idx = 0;
    int64_t start = monotonic_ns();
    const char *error = NULL;
    bool batch_failed = false;

    while (!error && (next_idx < count || active > 0)) {
        while (next_idx < count && (int32_t)active < jobs) {
            int32_t idx = next_idx++;
            char *rsp_path = format_job_path(norm_dir, idx, "rsp");
            char *out_path = format_job_path(norm_dir, idx, "out");
            char *err_path = format_job_path(norm_dir, idx, "err");
            if (!rsp_path || !out_path || !err_path) {
                free(rsp_path);
                free(out_path);
                free(err_path);
                error = "io error";
                break;
            }
            size_t rsp_len = strlen(rsp_path);
            char *rsp_arg = (char *)malloc(rsp_len + 2);
            wchar_t *out_wide = to_wide(out_path);
            wchar_t *err_wide = to_wide(err_path);
            free(out_path);
            free(err_path);
            if (!rsp_arg || !out_wide || !err_wide) {
                free(rsp_path);
                free(rsp_arg);
                free(out_wide);
                free(err_wide);
                error = "io error";
                break;
            }
            rsp_arg[0] = '@';
            memcpy(rsp_arg + 1, rsp_path, rsp_len + 1);
            free(rsp_path);

            char *child_argv[3] = { p->par_clang, rsp_arg, NULL };
            wchar_t *cmd = command_line(child_argv);
            free(rsp_arg);
            if (!cmd) {
                free(out_wide);
                free(err_wide);
                error = "io error";
                break;
            }

            HANDLE h_out = CreateFileW(out_wide, GENERIC_WRITE,
                                       FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                       &sa, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
            DWORD out_err = GetLastError();
            HANDLE h_err = CreateFileW(err_wide, GENERIC_WRITE,
                                       FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                       &sa, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
            DWORD err_err = GetLastError();
            free(out_wide);
            free(err_wide);
            if (h_out == INVALID_HANDLE_VALUE || h_err == INVALID_HANDLE_VALUE) {
                if (h_out != INVALID_HANDLE_VALUE) CloseHandle(h_out);
                if (h_err != INVALID_HANDLE_VALUE) CloseHandle(h_err);
                free(cmd);
                char msg[128];
                snprintf(msg, sizeof(msg), "failed to open output/error file (win32 error %lu)\n",
                         (unsigned long)(h_out == INVALID_HANDLE_VALUE ? out_err : err_err));
                write_job_launch_failure_win(norm_dir, idx, msg);
                continue;
            }

            HANDLE inherit_list[3] = { h_nul, h_out, h_err };
            SIZE_T cur_size = attr_size;
            BOOL attr_ok = InitializeProcThreadAttributeList(attr_buf, 1, 0, &cur_size);
            if (attr_ok && !UpdateProcThreadAttribute(attr_buf, 0,
                    PROC_THREAD_ATTRIBUTE_HANDLE_LIST, inherit_list, sizeof(inherit_list), NULL, NULL)) {
                DeleteProcThreadAttributeList(attr_buf);
                attr_ok = FALSE;
            }
            if (!attr_ok) {
                CloseHandle(h_out);
                CloseHandle(h_err);
                free(cmd);
                error = "io error";
                break;
            }

            STARTUPINFOEXW si = {0};
            PROCESS_INFORMATION pi = {0};
            si.StartupInfo.cb = sizeof(si);
            si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
            si.StartupInfo.hStdInput = h_nul;
            si.StartupInfo.hStdOutput = h_out;
            si.StartupInfo.hStdError = h_err;
            si.lpAttributeList = attr_buf;

            DWORD flags = CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT;
            if (job) flags |= CREATE_SUSPENDED;
            BOOL started = CreateProcessW(app, cmd, NULL, NULL, TRUE, flags,
                                          env, cwd_wide, &si.StartupInfo, &pi);
            DWORD spawn_err = GetLastError();
            DeleteProcThreadAttributeList(attr_buf);
            CloseHandle(h_out);
            CloseHandle(h_err);
            free(cmd);

            if (!started) {
                char msg[128];
                snprintf(msg, sizeof(msg), "CreateProcessW failed (win32 error %lu)\n",
                         (unsigned long)spawn_err);
                write_job_launch_failure_win(norm_dir, idx, msg);
                continue;
            }
            bool in_job = false;
            if (job) {
                in_job = AssignProcessToJobObject(job, pi.hProcess) != FALSE;
                if (ResumeThread(pi.hThread) == (DWORD)-1) {
                    DWORD resume_err = GetLastError();
                    TerminateProcess(pi.hProcess, 127);
                    DWORD pw = WaitForSingleObject(pi.hProcess, INFINITE);
                    if (pw != WAIT_OBJECT_0 && !error) error = "io error";
                    CloseHandle(pi.hThread);
                    CloseHandle(pi.hProcess);
                    char msg[128];
                    snprintf(msg, sizeof(msg), "ResumeThread failed (win32 error %lu)\n",
                             (unsigned long)resume_err);
                    write_job_launch_failure_win(norm_dir, idx, msg);
                    if (error) break;
                    continue;
                }
            }
            CloseHandle(pi.hThread);
            slots[active].proc = pi.hProcess;
            slots[active].idx = idx;
            slots[active].in_job = in_job;
            wait_handles[active] = pi.hProcess;
            active++;
        }

        if (error || active == 0) break;

        DWORD wait_ms = INFINITE;
        if (p->timeout_ms > 0) {
            int64_t left = p->timeout_ms - (monotonic_ns() - start) / 1000000;
            if (left <= 0) { error = "timeout"; break; }
            wait_ms = left >= INFINITE ? INFINITE - 1 : (DWORD)left;
        }
        DWORD w = WaitForMultipleObjects(active, wait_handles, FALSE, wait_ms);
        if (w == WAIT_TIMEOUT) { error = "timeout"; break; }
        if (w < WAIT_OBJECT_0 || w >= WAIT_OBJECT_0 + active) { error = "io error"; break; }

        DWORD k = w - WAIT_OBJECT_0;
        DWORD rc = 1;
        if (!GetExitCodeProcess(slots[k].proc, &rc)) rc = 1;
        CloseHandle(slots[k].proc);
        if (!write_job_rc_win(norm_dir, slots[k].idx, rc)) {
            batch_failed = true;
        }
        active--;
        slots[k] = slots[active];
        wait_handles[k] = wait_handles[active];
    }

    if (error && active > 0) {
        for (DWORD i = 0; i < active; i++) {
            if (!slots[i].in_job) TerminateProcess(slots[i].proc, 1);
        }
        if (job) {
            CloseHandle(job);
            job = NULL;
        }
    }
    for (DWORD i = 0; i < active; i++) {
        DWORD pw = WaitForSingleObject(slots[i].proc, INFINITE);
        if (pw != WAIT_OBJECT_0 && !error) error = "io error";
        CloseHandle(slots[i].proc);
    }
    if (job) CloseHandle(job);
    free(attr_buf);
    CloseHandle(h_nul);
    free(app);
    free(env);
    free(cwd_wide);
    free(norm_dir);

    if (!error) {
        if (batch_failed) {
            batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: failed writing job exit status file");
        } else {
            p->code = 0;
        }
    }
    return error;
}
#endif

#ifndef __wasi__
typedef struct {
    int32_t idx;
    int32_t state;      /* 0 = todo, 1 = done, 2 = skip (root) */
    int32_t priority;   /* dp_cp_priority */
    int32_t rem_in_deg;
    bool failed;
    char ksig[65];
    int32_t *deps;
    int32_t dep_count;
    int32_t *dependents;
    int32_t dependent_count;
} DagNode;

typedef struct {
    DagNode *nodes;
    int32_t n;
    int32_t todo_total;
    int32_t finished_count;
    int32_t *heap;
    int32_t heap_len;
    int32_t heap_cap;
} DagState;

static void dag_state_free(DagState *st) {
    if (st->nodes) {
        for (int32_t i = 0; i < st->n; i++) {
            free(st->nodes[i].deps);
            free(st->nodes[i].dependents);
        }
        free(st->nodes);
    }
    free(st->heap);
    memset(st, 0, sizeof(*st));
}

static bool dag_is_hex64(const char *s) {
    if (!s) return false;
    for (size_t i = 0; i < 64; i++) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return s[64] == '\0';
}

static bool dag_heap_higher(const DagState *st, int32_t a, int32_t b) {
    int32_t pa = st->nodes[a].priority;
    int32_t pb = st->nodes[b].priority;
    return pa > pb || (pa == pb && a < b);
}

static void dag_heap_push(DagState *st, int32_t idx) {
    if (st->heap_len >= st->heap_cap) return;
    int32_t pos = st->heap_len++;
    st->heap[pos] = idx;
    while (pos > 0) {
        int32_t par = (pos - 1) / 2;
        if (!dag_heap_higher(st, st->heap[pos], st->heap[par])) break;
        int32_t tmp = st->heap[par];
        st->heap[par] = st->heap[pos];
        st->heap[pos] = tmp;
        pos = par;
    }
}

static int32_t dag_heap_pop(DagState *st) {
    int32_t top = st->heap[0];
    st->heap_len--;
    if (st->heap_len > 0) {
        st->heap[0] = st->heap[st->heap_len];
        int32_t pos = 0;
        for (;;) {
            int32_t l = pos * 2 + 1;
            int32_t r = l + 1;
            int32_t best = pos;
            if (l < st->heap_len && dag_heap_higher(st, st->heap[l], st->heap[best])) best = l;
            if (r < st->heap_len && dag_heap_higher(st, st->heap[r], st->heap[best])) best = r;
            if (best == pos) break;
            int32_t tmp = st->heap[pos];
            st->heap[pos] = st->heap[best];
            st->heap[best] = tmp;
            pos = best;
        }
    }
    return top;
}

static bool dag_parse_int_csv(const char *tok, int32_t n, int32_t **out_arr, int32_t *out_cnt) {
    *out_arr = NULL;
    *out_cnt = 0;
    if (!tok || !*tok) return false;
    if (tok[0] == '-' && tok[1] == '\0') return true;
    int32_t cnt = 1;
    for (const char *p = tok; *p; p++) {
        if (*p == ',') cnt++;
    }
    int32_t *arr = (int32_t *)malloc((size_t)cnt * sizeof(int32_t));
    if (!arr) return false;
    int32_t filled = 0;
    const char *p = tok;
    while (*p) {
        const char *comma = strchr(p, ',');
        size_t len = comma ? (size_t)(comma - p) : strlen(p);
        if (len == 0 || len >= 24) { free(arr); return false; }
        char num[24];
        memcpy(num, p, len);
        num[len] = '\0';
        int32_t v = 0;
        if (!parse_strict_nonneg_i32(num, &v) || v >= n) { free(arr); return false; }
        arr[filled++] = v;
        if (!comma) break;
        if (!comma[1]) { free(arr); return false; }
        p = comma + 1;
    }
    *out_arr = arr;
    *out_cnt = filled;
    return true;
}

static char *dag_read_file_text(const char *path) {
    const size_t max_bytes = 64u * 1024u * 1024u;
#ifdef _WIN32
    wchar_t *wide = to_wide(path);
    if (!wide) return NULL;
    HANDLE h = CreateFileW(wide, GENERIC_READ,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING,
                           FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    free(wide);
    if (h == INVALID_HANDLE_VALUE) return NULL;
#else
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return NULL;
#endif
    KeelStrBuf sb = {0};
    bool ok = true;
    char chunk[16384];
    for (;;) {
#ifdef _WIN32
        DWORD got = 0;
        if (!ReadFile(h, chunk, (DWORD)sizeof(chunk), &got, NULL)) { ok = false; break; }
        if (got == 0) break;
        size_t n = (size_t)got;
#else
        ssize_t got = read(fd, chunk, sizeof(chunk));
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) { ok = false; break; }
        if (got == 0) break;
        size_t n = (size_t)got;
#endif
        if (n > max_bytes - sb.len) { ok = false; break; }
        keel_sb_append_mem(&sb, chunk, n);
    }
#ifdef _WIN32
    CloseHandle(h);
#else
    close(fd);
#endif
    if (!ok) {
        keel_sb_free(&sb);
        return NULL;
    }
    if (!sb.data) {
        char *empty = (char *)malloc(1);
        if (empty) empty[0] = '\0';
        return empty;
    }
    return sb.data;
}

static char *dag_next_line(char **cursor) {
    char *p = *cursor;
    if (!p || !*p) return NULL;
    char *nl = strchr(p, '\n');
    if (nl) {
        *nl = '\0';
        if (nl > p && nl[-1] == '\r') nl[-1] = '\0';
        *cursor = nl + 1;
    } else {
        size_t len = strlen(p);
        if (len > 0 && p[len - 1] == '\r') p[len - 1] = '\0';
        *cursor = p + len;
    }
    return p;
}

static bool dag_parse_plan(const char *plan_path, DagState *st) {
    memset(st, 0, sizeof(*st));
    char *text = dag_read_file_text(plan_path);
    if (!text) return false;
    char *cur = text;
    char *l1 = dag_next_line(&cur);
    char *l2 = dag_next_line(&cur);
    char *l3 = dag_next_line(&cur);
    char *l4 = dag_next_line(&cur);
    int32_t n = 0;
    if (!l1 || strcmp(l1, "KEEL_DAG_PLAN_V1") != 0 || !l2 || !l3 || !l4 ||
        !parse_strict_nonneg_i32(l4, &n) || n > 1000000) {
        free(text);
        return false;
    }
    if (n == 0) {
        free(text);
        return true;
    }
    st->nodes = (DagNode *)calloc((size_t)n, sizeof(DagNode));
    st->heap = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    if (!st->nodes || !st->heap) {
        dag_state_free(st);
        free(text);
        return false;
    }
    st->n = n;
    st->heap_cap = n;

    for (int32_t i = 0; i < n; i++) {
        char *ln = dag_next_line(&cur);
        if (!ln) { dag_state_free(st); free(text); return false; }
        char *toks[8];
        int nt = 0;
        char *p = ln;
        while (nt < 8) {
            if (!*p) break;
            toks[nt++] = p;
            char *sp = strchr(p, ' ');
            if (!sp) break;
            *sp = '\0';
            p = sp + 1;
        }
        int32_t idx = 0, state = 0, prio = 0, in_deg = 0;
        if (nt != 8 || strcmp(toks[0], "NODE") != 0 ||
            !parse_strict_nonneg_i32(toks[1], &idx) || idx != i ||
            !parse_strict_nonneg_i32(toks[2], &state) || state > 2 ||
            !parse_strict_nonneg_i32(toks[3], &prio) ||
            !parse_strict_nonneg_i32(toks[4], &in_deg)) {
            dag_state_free(st);
            free(text);
            return false;
        }
        DagNode *nd = &st->nodes[i];
        nd->idx = i;
        nd->state = state;
        nd->priority = prio;
        if (state == 1) {
            if (!dag_is_hex64(toks[5])) { dag_state_free(st); free(text); return false; }
            memcpy(nd->ksig, toks[5], 65);
        }
        if (!dag_parse_int_csv(toks[6], n, &nd->deps, &nd->dep_count) ||
            !dag_parse_int_csv(toks[7], n, &nd->dependents, &nd->dependent_count)) {
            dag_state_free(st);
            free(text);
            return false;
        }
    }
    free(text);

    for (int32_t i = 0; i < n; i++) {
        DagNode *nd = &st->nodes[i];
        if (nd->state != 0) continue;
        st->todo_total++;
        int32_t rem = 0;
        bool bad = false;
        for (int32_t k = 0; k < nd->dep_count; k++) {
            int32_t d = nd->deps[k];
            if (st->nodes[d].state == 0) rem++;
            else if (st->nodes[d].state != 1) bad = true;
        }
        if (bad) {
            nd->failed = true;
            st->finished_count++;
        } else {
            nd->rem_in_deg = rem;
            if (rem == 0) dag_heap_push(st, i);
        }
    }
    return true;
}

static bool dag_format_task(const DagState *st, int32_t idx, KeelStrBuf *sb) {
    sb->len = 0;
    const DagNode *nd = &st->nodes[idx];
    char hdr[32];
    int n = snprintf(hdr, sizeof(hdr), "%d\t", (int)idx);
    if (n <= 0) return false;
    keel_sb_append_mem(sb, hdr, (size_t)n);
    if (nd->dep_count == 0) {
        keel_sb_append_str(sb, "-\n");
        return true;
    }
    for (int32_t k = 0; k < nd->dep_count; k++) {
        int32_t d = nd->deps[k];
        if (st->nodes[d].state != 1) return false;
        if (k > 0) keel_sb_append_char(sb, ',');
        char dpre[24];
        int dn = snprintf(dpre, sizeof(dpre), "%d:", (int)d);
        if (dn <= 0) return false;
        keel_sb_append_mem(sb, dpre, (size_t)dn);
        keel_sb_append_mem(sb, st->nodes[d].ksig, 64);
    }
    keel_sb_append_char(sb, '\n');
    return true;
}

static void dag_on_fail(DagState *st, int32_t failed_idx) {
    if (failed_idx < 0 || failed_idx >= st->n) return;
    if (st->nodes[failed_idx].state != 0 || st->nodes[failed_idx].failed) return;
    st->nodes[failed_idx].failed = true;
    st->finished_count++;
    int32_t *q = (int32_t *)malloc((size_t)st->n * sizeof(int32_t));
    if (q) {
        int32_t head = 0, tail = 0;
        q[tail++] = failed_idx;
        while (head < tail) {
            int32_t u = q[head++];
            const DagNode *un = &st->nodes[u];
            for (int32_t k = 0; k < un->dependent_count; k++) {
                int32_t c = un->dependents[k];
                if (st->nodes[c].state == 0 && !st->nodes[c].failed) {
                    st->nodes[c].failed = true;
                    st->finished_count++;
                    q[tail++] = c;
                }
            }
        }
        free(q);
    } else {
        bool changed = true;
        while (changed) {
            changed = false;
            for (int32_t i = 0; i < st->n; i++) {
                if (st->nodes[i].state != 0 || st->nodes[i].failed) continue;
                for (int32_t k = 0; k < st->nodes[i].dep_count; k++) {
                    if (st->nodes[st->nodes[i].deps[k]].failed) {
                        st->nodes[i].failed = true;
                        st->finished_count++;
                        changed = true;
                        break;
                    }
                }
            }
        }
    }
}

static void dag_on_reply(DagState *st, int32_t expected_idx, const char *line) {
    if (!line || strncmp(line, "OK ", 3) != 0) {
        dag_on_fail(st, expected_idx);
        return;
    }
    const char *p = line + 3;
    const char *sp = strchr(p, ' ');
    if (!sp || sp == p || (size_t)(sp - p) >= 24) {
        dag_on_fail(st, expected_idx);
        return;
    }
    char num[24];
    memcpy(num, p, (size_t)(sp - p));
    num[sp - p] = '\0';
    int32_t got_idx = -1;
    const char *ksig = sp + 1;
    if (!parse_strict_nonneg_i32(num, &got_idx) || got_idx != expected_idx || !dag_is_hex64(ksig)) {
        dag_on_fail(st, expected_idx);
        return;
    }
    DagNode *nd = &st->nodes[expected_idx];
    if (nd->state != 0 || nd->failed) return;
    memcpy(nd->ksig, ksig, 65);
    nd->state = 1;
    st->finished_count++;
    for (int32_t k = 0; k < nd->dependent_count; k++) {
        int32_t c = nd->dependents[k];
        if (st->nodes[c].state == 0 && !st->nodes[c].failed) {
            st->nodes[c].rem_in_deg--;
            if (st->nodes[c].rem_in_deg == 0) {
                dag_heap_push(st, c);
            }
        }
    }
}

static bool is_dag_excluded_env_key(const char *entry) {
#ifdef _WIN32
    return _strnicmp(entry, "KEEL_HOST_", 10) == 0 ||
           _strnicmp(entry, "KEEL_DAG_POOL_", 14) == 0 ||
           _strnicmp(entry, "KEEL_PAR_", 9) == 0;
#else
    return strncmp(entry, "KEEL_HOST_", 10) == 0 ||
           strncmp(entry, "KEEL_DAG_POOL_", 14) == 0 ||
           strncmp(entry, "KEEL_PAR_", 9) == 0;
#endif
}

static bool prepare_dag_child_env(Environment *env) {
    size_t i = 0;
    while (i < env->len) {
        if (is_dag_excluded_env_key(env->entries[i])) {
            free(env->entries[i]);
            env->entries[i] = env->entries[--env->len];
            env->entries[env->len] = NULL;
        } else {
            i++;
        }
    }
    return set_env(env, "KEEL_IN_WAVE_WORKER", 19, "1");
}

static void dag_fail_stderr(Process *p, int64_t code, const char *msg) {
    keel_sb_append_str(&p->output[1], msg);
    keel_sb_append_char(&p->output[1], '\n');
    p->code = code;
}

#ifdef _WIN32
typedef struct {
    int worker_id;
    bool is_eof;
    char *line;
} DagWinEvent;

typedef struct {
    CRITICAL_SECTION cs;
    HANDLE ev;
    DagWinEvent *items;
    size_t count;
    size_t cap;
    bool oom;
} DagWinQueue;

typedef struct {
    int id;
    HANDLE proc;
    HANDLE h_in;
    HANDLE h_out;
    HANDLE thread;
    bool in_job;
    bool alive;
    bool write_dead;
    int32_t current_idx;
    DagWinQueue *q;
} DagWinWorker;

static void dag_win_queue_oom(DagWinQueue *q) {
    EnterCriticalSection(&q->cs);
    q->oom = true;
    SetEvent(q->ev);
    LeaveCriticalSection(&q->cs);
}

static void dag_win_queue_push(DagWinQueue *q, int worker_id, bool is_eof, char *line) {
    EnterCriticalSection(&q->cs);
    if (q->count == q->cap) {
        size_t ncap = q->cap ? q->cap * 2 : 64;
        DagWinEvent *next = (DagWinEvent *)realloc(q->items, ncap * sizeof(DagWinEvent));
        if (next) {
            q->items = next;
            q->cap = ncap;
        } else {
            free(line);
            q->oom = true;
            SetEvent(q->ev);
            LeaveCriticalSection(&q->cs);
            return;
        }
    }
    q->items[q->count].worker_id = worker_id;
    q->items[q->count].is_eof = is_eof;
    q->items[q->count].line = line;
    q->count++;
    SetEvent(q->ev);
    LeaveCriticalSection(&q->cs);
}

static DWORD WINAPI dag_win_reader_thread(void *arg) {
    DagWinWorker *w = (DagWinWorker *)arg;
    KeelStrBuf buf = {0};
    char chunk[4096];
    for (;;) {
        DWORD got = 0;
        if (!ReadFile(w->h_out, chunk, (DWORD)sizeof(chunk), &got, NULL) || got == 0) {
            break;
        }
        keel_sb_append_mem(&buf, chunk, (size_t)got);
        size_t start = 0;
        for (;;) {
            const char *nl = (const char *)memchr(buf.data + start, '\n', buf.len - start);
            if (!nl) break;
            size_t line_len = (size_t)(nl - (buf.data + start));
            size_t clean_len = (line_len > 0 && buf.data[start + line_len - 1] == '\r') ? line_len - 1 : line_len;
            char *copy = (char *)malloc(clean_len + 1);
            if (copy) {
                if (clean_len > 0) memcpy(copy, buf.data + start, clean_len);
                copy[clean_len] = '\0';
                dag_win_queue_push(w->q, w->id, false, copy);
            } else {
                dag_win_queue_oom(w->q);
                keel_sb_free(&buf);
                CloseHandle(w->h_out);
                w->h_out = NULL;
                return 0;
            }
            start = (size_t)(nl - buf.data) + 1;
        }
        if (start > 0) {
            size_t rem = buf.len - start;
            if (rem > 0) memmove(buf.data, buf.data + start, rem);
            buf.len = rem;
        }
    }
    keel_sb_free(&buf);
    CloseHandle(w->h_out);
    w->h_out = NULL;
    dag_win_queue_push(w->q, w->id, true, NULL);
    return 0;
}

static bool win_write_all_pipe(HANDLE h, const char *data, size_t len) {
    size_t off = 0;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > 0x40000000u) chunk = 0x40000000u;
        DWORD written = 0;
        if (!WriteFile(h, data + off, (DWORD)chunk, &written, NULL) || written == 0) return false;
        off += (size_t)written;
    }
    return true;
}

static const char *run_dag_pool(Process *p) {
    int32_t jobs = 0;
    if (!p->dag_exe || !*p->dag_exe || !p->dag_plan || !*p->dag_plan ||
        !p->dag_cache || !*p->dag_cache || !parse_strict_nonneg_i32(p->dag_jobs, &jobs) || jobs < 1) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: invalid pool arguments");
        return NULL;
    }
    if (p->timeout_ms > 0) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: timeout_ms > 0 unsupported on Windows");
        return NULL;
    }
    DagState st;
    if (!dag_parse_plan(p->dag_plan, &st)) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: failed parsing dag.plan");
        return NULL;
    }
    if (st.todo_total == 0 || st.heap_len == 0) {
        dag_state_free(&st);
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
        return NULL;
    }
    int32_t num_workers = jobs;
    if (num_workers > 64) num_workers = 64;
    if (num_workers > st.todo_total) num_workers = st.todo_total;

    char *resolve_argv[2] = { p->dag_exe, NULL };
    Process rp = *p;
    rp.argv = resolve_argv;
    wchar_t *app = NULL;
    const char *resolve_err = resolve_windows_program(&rp, &app);
    if (resolve_err) {
        dag_state_free(&st);
        dag_fail_stderr(p, 127, "KEEL_HOST_DAG_POOL: could not resolve worker executable");
        return NULL;
    }

    char *child_argv[6] = {
        p->dag_exe, "--internal-wave-check", "dag-worker", p->dag_plan, p->dag_cache, NULL
    };
    wchar_t *cmd = command_line(child_argv);
    if (!prepare_dag_child_env(&p->env)) {
        dag_state_free(&st);
        free(app);
        free(cmd);
        return "io error";
    }
    wchar_t *env = windows_env(&p->env);
    wchar_t *cwd_wide = p->cwd ? to_wide(p->cwd) : NULL;
    if (!cmd || !env || (p->cwd && !cwd_wide)) {
        dag_state_free(&st);
        free(app);
        free(cmd);
        free(env);
        free(cwd_wide);
        return "io error";
    }

    SECURITY_ATTRIBUTES sa = { sizeof(sa), NULL, TRUE };
    HANDLE h_nul = CreateFileW(L"NUL", GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE,
                               &sa, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    HANDLE job = CreateJobObjectW(NULL, NULL);
    if (job) {
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
        limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
        if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof(limits))) {
            CloseHandle(job);
            job = NULL;
        }
    }
    SIZE_T attr_size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &attr_size);
    LPPROC_THREAD_ATTRIBUTE_LIST attr_buf = attr_size ? (LPPROC_THREAD_ATTRIBUTE_LIST)malloc(attr_size) : NULL;
    DagWinQueue q = {0};
    InitializeCriticalSection(&q.cs);
    q.ev = CreateEventW(NULL, FALSE, FALSE, NULL);

    DagWinWorker workers[64] = {0};
    int32_t spawned = 0;
    const char *error = NULL;
    if (h_nul == INVALID_HANDLE_VALUE || !attr_buf || !q.ev) {
        error = "io error";
    }

    for (int32_t i = 0; !error && i < num_workers; i++) {
        HANDLE child_in = NULL, parent_in = NULL, child_out = NULL, parent_out = NULL;
        if (!CreatePipe(&child_in, &parent_in, &sa, 65536) ||
            !CreatePipe(&parent_out, &child_out, &sa, 65536) ||
            !SetHandleInformation(parent_in, HANDLE_FLAG_INHERIT, 0) ||
            !SetHandleInformation(parent_out, HANDLE_FLAG_INHERIT, 0)) {
            if (child_in) CloseHandle(child_in);
            if (parent_in) CloseHandle(parent_in);
            if (child_out) CloseHandle(child_out);
            if (parent_out) CloseHandle(parent_out);
            error = "io error";
            break;
        }
        HANDLE inherit_list[3] = { child_in, child_out, h_nul };
        SIZE_T cur_size = attr_size;
        BOOL attr_ok = InitializeProcThreadAttributeList(attr_buf, 1, 0, &cur_size);
        if (attr_ok && !UpdateProcThreadAttribute(attr_buf, 0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST, inherit_list, sizeof(inherit_list), NULL, NULL)) {
            DeleteProcThreadAttributeList(attr_buf);
            attr_ok = FALSE;
        }
        if (!attr_ok) {
            CloseHandle(child_in); CloseHandle(parent_in);
            CloseHandle(child_out); CloseHandle(parent_out);
            error = "io error";
            break;
        }
        STARTUPINFOEXW si = {0};
        PROCESS_INFORMATION pi = {0};
        si.StartupInfo.cb = sizeof(si);
        si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
        si.StartupInfo.hStdInput = child_in;
        si.StartupInfo.hStdOutput = child_out;
        si.StartupInfo.hStdError = h_nul;
        si.lpAttributeList = attr_buf;
        DWORD flags = CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT;
        if (job) flags |= CREATE_SUSPENDED;
        BOOL started = CreateProcessW(app, cmd, NULL, NULL, TRUE, flags, env, cwd_wide, &si.StartupInfo, &pi);
        DeleteProcThreadAttributeList(attr_buf);
        CloseHandle(child_in);
        CloseHandle(child_out);
        if (!started) {
            CloseHandle(parent_in);
            CloseHandle(parent_out);
            error = "io error";
            break;
        }
        bool in_job = false;
        if (job) {
            in_job = AssignProcessToJobObject(job, pi.hProcess) != FALSE;
            if (ResumeThread(pi.hThread) == (DWORD)-1) {
                TerminateProcess(pi.hProcess, 1);
                DWORD pw = WaitForSingleObject(pi.hProcess, INFINITE);
                if (pw != WAIT_OBJECT_0) error = "io error";
                CloseHandle(pi.hThread);
                CloseHandle(pi.hProcess);
                CloseHandle(parent_in);
                CloseHandle(parent_out);
                error = "io error";
                break;
            }
        }
        CloseHandle(pi.hThread);
        DagWinWorker *w = &workers[spawned];
        w->id = spawned;
        w->proc = pi.hProcess;
        w->h_in = parent_in;
        w->h_out = parent_out;
        w->in_job = in_job;
        w->alive = true;
        w->write_dead = false;
        w->current_idx = -1;
        w->q = &q;
        w->thread = CreateThread(NULL, 0, dag_win_reader_thread, w, 0, NULL);
        if (!w->thread) {
            CloseHandle(w->h_in); w->h_in = NULL;
            CloseHandle(w->h_out); w->h_out = NULL;
            if (!in_job) TerminateProcess(w->proc, 1);
            spawned++;
            error = "io error";
            break;
        }
        spawned++;
    }

    int32_t in_flight = 0;
    int32_t alive_workers = spawned;
    int64_t start_ns = monotonic_ns();
    KeelStrBuf task_buf = {0};

    while (!error && alive_workers > 0) {
        for (int32_t i = 0; i < spawned && st.heap_len > 0; i++) {
            DagWinWorker *w = &workers[i];
            if (!w->alive || w->write_dead || w->current_idx >= 0) continue;
            int32_t idx = dag_heap_pop(&st);
            if (!dag_format_task(&st, idx, &task_buf)) {
                dag_on_fail(&st, idx);
                continue;
            }
            if (!win_write_all_pipe(w->h_in, task_buf.data, task_buf.len)) {
                CloseHandle(w->h_in);
                w->h_in = NULL;
                w->write_dead = true;
                bool any_usable = false;
                for (int32_t u = 0; u < spawned; u++) {
                    if (workers[u].alive && !workers[u].write_dead) { any_usable = true; break; }
                }
                if (any_usable) dag_heap_push(&st, idx);
                else dag_on_fail(&st, idx);
                continue;
            }
            w->current_idx = idx;
            in_flight++;
        }

        int32_t usable = 0;
        for (int32_t i = 0; i < spawned; i++) {
            if (workers[i].alive && !workers[i].write_dead) usable++;
        }
        if (in_flight == 0 && (st.heap_len == 0 || usable == 0)) break;

        DagWinEvent *batch = NULL;
        size_t batch_cnt = 0;
        EnterCriticalSection(&q.cs);
        if (q.oom) {
            LeaveCriticalSection(&q.cs);
            error = "io error";
            break;
        }
        if (q.count == 0) {
            LeaveCriticalSection(&q.cs);
            DWORD wait_ms = INFINITE;
            if (p->timeout_ms > 0) {
                int64_t left = p->timeout_ms - (monotonic_ns() - start_ns) / 1000000;
                if (left <= 0) { error = "timeout"; break; }
                wait_ms = left >= INFINITE ? INFINITE - 1 : (DWORD)left;
            }
            DWORD wr = WaitForSingleObject(q.ev, wait_ms);
            if (wr == WAIT_TIMEOUT) { error = "timeout"; break; }
            if (wr != WAIT_OBJECT_0) { error = "io error"; break; }
            EnterCriticalSection(&q.cs);
            if (q.oom) {
                LeaveCriticalSection(&q.cs);
                error = "io error";
                break;
            }
        }
        if (q.count > 0) {
            batch = q.items;
            batch_cnt = q.count;
            q.items = NULL;
            q.count = 0;
            q.cap = 0;
        }
        LeaveCriticalSection(&q.cs);

        for (size_t bi = 0; bi < batch_cnt; bi++) {
            int wid = batch[bi].worker_id;
            DagWinWorker *w = &workers[wid];
            if (!batch[bi].is_eof) {
                if (w->current_idx >= 0) {
                    int32_t tid = w->current_idx;
                    w->current_idx = -1;
                    in_flight--;
                    dag_on_reply(&st, tid, batch[bi].line);
                }
                free(batch[bi].line);
            } else {
                if (w->current_idx >= 0) {
                    int32_t tid = w->current_idx;
                    w->current_idx = -1;
                    in_flight--;
                    dag_on_fail(&st, tid);
                }
                if (w->alive) {
                    w->alive = false;
                    alive_workers--;
                }
                if (w->h_in) {
                    CloseHandle(w->h_in);
                    w->h_in = NULL;
                }
            }
        }
        free(batch);
    }

    keel_sb_free(&task_buf);
    for (int32_t i = 0; i < spawned; i++) {
        if (workers[i].h_in) {
            CloseHandle(workers[i].h_in);
            workers[i].h_in = NULL;
        }
    }
    if (error) {
        for (int32_t i = 0; i < spawned; i++) {
            if (!workers[i].in_job && workers[i].proc) TerminateProcess(workers[i].proc, 1);
        }
        if (job) {
            CloseHandle(job);
            job = NULL;
        }
    }
    for (int32_t i = 0; i < spawned; i++) {
        if (workers[i].thread) {
            DWORD tw = WaitForSingleObject(workers[i].thread, INFINITE);
            if (tw != WAIT_OBJECT_0) abort();
            CloseHandle(workers[i].thread);
        }
        if (workers[i].proc) {
            DWORD pw = WaitForSingleObject(workers[i].proc, INFINITE);
            if (pw != WAIT_OBJECT_0 && !error) error = "io error";
            CloseHandle(workers[i].proc);
        }
    }
    if (job) CloseHandle(job);
    if (h_nul != INVALID_HANDLE_VALUE) CloseHandle(h_nul);
    free(attr_buf);
    for (size_t i = 0; i < q.count; i++) free(q.items[i].line);
    free(q.items);
    if (q.ev) CloseHandle(q.ev);
    DeleteCriticalSection(&q.cs);
    free(app);
    free(cmd);
    free(env);
    free(cwd_wide);
    dag_state_free(&st);

    if (!error) {
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
    }
    return error;
}
#else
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

static const char *run_dag_pool(Process *p) {
    int32_t jobs = 0;
    if (!p->dag_exe || !*p->dag_exe || !p->dag_plan || !*p->dag_plan ||
        !p->dag_cache || !*p->dag_cache || !parse_strict_nonneg_i32(p->dag_jobs, &jobs) || jobs < 1) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: invalid pool arguments");
        return NULL;
    }
    if (p->timeout_ms > 0) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: timeout_ms > 0 unsupported on Windows");
        return NULL;
    }
    DagState st;
    if (!dag_parse_plan(p->dag_plan, &st)) {
        dag_fail_stderr(p, 1, "KEEL_HOST_DAG_POOL: failed parsing dag.plan");
        return NULL;
    }
    if (st.todo_total == 0 || st.heap_len == 0) {
        dag_state_free(&st);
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
        dag_state_free(&st);
        return "io error";
    }
    if (!prepare_dag_child_env(&p->env)) {
        free_exec_candidates(candidates, cand_count);
        dag_state_free(&st);
        return "io error";
    }
    int devnull_fd = open("/dev/null", O_WRONLY | O_CLOEXEC);
    if (devnull_fd < 0 || !lift_fd_above_2(&devnull_fd)) {
        close_fd(&devnull_fd);
        free_exec_candidates(candidates, cand_count);
        dag_state_free(&st);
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
            error = (egot == sizeof(spawn_e)) ? map_spawn_errno(spawn_e) : "io error";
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
    int64_t start_ns = monotonic_ns();

    while (!error && alive_workers > 0) {
        for (int32_t i = 0; i < spawned && st.heap_len > 0; i++) {
            DagPosixWorker *w = &workers[i];
            if (!w->alive || w->current_idx >= 0 || w->out_off < w->out_buf.len) continue;
            int32_t idx = dag_heap_pop(&st);
            if (!dag_format_task(&st, idx, &w->out_buf)) {
                dag_on_fail(&st, idx);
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
            int64_t left = p->timeout_ms - (monotonic_ns() - start_ns) / 1000000;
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
                        dag_on_fail(&st, tid);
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
                        dag_on_reply(&st, tid, w->in_buf.data + start);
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
                        dag_on_fail(&st, tid);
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
    dag_state_free(&st);

    if (!error) {
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
    }
    return error;
}
#endif
#endif

#ifndef __wasi__
/* RFC 7693 unkeyed BLAKE2b with 32-byte digest (matches compiler/support/blake256.keel). */
static const uint64_t b2b_iv[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t b2b_sigma[10][16] = {
    { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
    {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3},
    {11, 8,12, 0, 5, 2,15,13,10,14, 3, 6, 7, 1, 9, 4},
    { 7, 9, 3, 1,13,12,11,14, 2, 6, 5,10, 4, 0,15, 8},
    { 9, 0, 5, 7, 2, 4,10,15,14, 1,11,12, 6, 8, 3,13},
    { 2,12, 6,10, 0,11, 8, 3, 4,13, 7, 5,15,14, 1, 9},
    {12, 5, 1,15,14,13, 4,10, 0, 7, 6, 3, 9, 2, 8,11},
    {13,11, 7,14,12, 1, 3, 9, 5, 0,15, 4, 8, 6, 2,10},
    { 6,15,14, 9,11, 3, 0, 8,12, 2,13, 7, 1, 4,10, 5},
    {10, 2, 8, 4, 7, 6, 1, 5,15,11, 9,14, 3,12,13, 0}
};

typedef struct {
    uint64_t h[8];
    uint64_t t0;
    uint64_t t1;
    uint8_t buf[128];
    size_t buflen;
} KeelBlake2b256;

static uint64_t b2b_rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static uint64_t b2b_load64_le(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static void b2b_g(uint64_t v[16], int a, int b, int c, int d, uint64_t x, uint64_t y) {
    v[a] = v[a] + v[b] + x;
    v[d] = b2b_rotr64(v[d] ^ v[a], 32u);
    v[c] = v[c] + v[d];
    v[b] = b2b_rotr64(v[b] ^ v[c], 24u);
    v[a] = v[a] + v[b] + y;
    v[d] = b2b_rotr64(v[d] ^ v[a], 16u);
    v[c] = v[c] + v[d];
    v[b] = b2b_rotr64(v[b] ^ v[c], 63u);
}

static void b2b_init(KeelBlake2b256 *st) {
    for (int i = 0; i < 8; i++) st->h[i] = b2b_iv[i];
    st->h[0] ^= 0x01010020ULL; /* fanout=1, depth=1, keylen=0, outlen=32 */
    st->t0 = 0;
    st->t1 = 0;
    st->buflen = 0;
}

static void b2b_add_counter(KeelBlake2b256 *st, uint64_t inc) {
    st->t0 += inc;
    if (st->t0 < inc) st->t1++;
}

static void b2b_compress(KeelBlake2b256 *st, const uint8_t block[128], uint64_t f0) {
    uint64_t m[16];
    uint64_t v[16];
    for (int i = 0; i < 16; i++) m[i] = b2b_load64_le(block + i * 8);
    for (int i = 0; i < 8; i++) v[i] = st->h[i];
    for (int i = 0; i < 8; i++) v[i + 8] = b2b_iv[i];
    v[12] ^= st->t0;
    v[13] ^= st->t1;
    v[14] ^= f0;
    for (int r = 0; r < 12; r++) {
        const uint8_t *s = b2b_sigma[r % 10];
        b2b_g(v, 0, 4,  8, 12, m[s[ 0]], m[s[ 1]]);
        b2b_g(v, 1, 5,  9, 13, m[s[ 2]], m[s[ 3]]);
        b2b_g(v, 2, 6, 10, 14, m[s[ 4]], m[s[ 5]]);
        b2b_g(v, 3, 7, 11, 15, m[s[ 6]], m[s[ 7]]);
        b2b_g(v, 0, 5, 10, 15, m[s[ 8]], m[s[ 9]]);
        b2b_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        b2b_g(v, 2, 7,  8, 13, m[s[12]], m[s[13]]);
        b2b_g(v, 3, 4,  9, 14, m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) st->h[i] ^= v[i] ^ v[i + 8];
}

static void b2b_update(KeelBlake2b256 *st, const uint8_t *data, size_t len) {
    while (len > 0) {
        if (st->buflen == 128) {
            b2b_add_counter(st, 128u);
            b2b_compress(st, st->buf, 0);
            st->buflen = 0;
        }
        size_t take = 128u - st->buflen;
        if (take > len) take = len;
        memcpy(st->buf + st->buflen, data, take);
        st->buflen += take;
        data += take;
        len -= take;
    }
}

static void b2b_final_hex(KeelBlake2b256 *st, char out_hex[65]) {
    static const char digits[17] = "0123456789abcdef";
    b2b_add_counter(st, (uint64_t)st->buflen);
    if (st->buflen < 128u) memset(st->buf + st->buflen, 0, 128u - st->buflen);
    b2b_compress(st, st->buf, UINT64_MAX);
    for (int i = 0; i < 32; i++) {
        uint8_t byte = (uint8_t)((st->h[i / 8] >> (8 * (i % 8))) & 0xffu);
        out_hex[i * 2] = digits[byte >> 4];
        out_hex[i * 2 + 1] = digits[byte & 0x0fu];
    }
    out_hex[64] = '\0';
}

#ifdef _WIN32
static int64_t filetime_to_unix_ns(FILETIME ft) {
    uint64_t ticks = ((uint64_t)ft.dwHighDateTime << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t EPOCH_DIFF = 116444736000000000ULL;
    if (ticks >= EPOCH_DIFF) {
        uint64_t rel = ticks - EPOCH_DIFF;
        if (rel > (uint64_t)INT64_MAX / 100ULL) return INT64_MAX;
        return (int64_t)(rel * 100ULL);
    }
    uint64_t rel = EPOCH_DIFF - ticks;
    if (rel > (uint64_t)INT64_MAX / 100ULL) return INT64_MIN;
    return -(int64_t)(rel * 100ULL);
}

static bool get_self_exe_path_win(wchar_t stack_buf[1024], wchar_t **out_path, bool *out_heap) {
    *out_heap = false;
    DWORD n = GetModuleFileNameW(NULL, stack_buf, 1024);
    if (n > 0 && n < 1024) {
        *out_path = stack_buf;
        return true;
    }
    if (n == 0) return false;
    wchar_t *heap = (wchar_t *)malloc(32768 * sizeof(wchar_t));
    if (!heap) return false;
    n = GetModuleFileNameW(NULL, heap, 32768);
    if (n == 0 || n >= 32768) {
        free(heap);
        return false;
    }
    *out_path = heap;
    *out_heap = true;
    return true;
}

static bool get_exe_stat_string(char **out) {
    *out = NULL;
    wchar_t stack_buf[1024];
    wchar_t *exe_w = NULL;
    bool is_heap = false;
    if (!get_self_exe_path_win(stack_buf, &exe_w, &is_heap)) return false;
    HANDLE h = CreateFileW(exe_w, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        if (is_heap) free(exe_w);
        return false;
    }
    BY_HANDLE_FILE_INFORMATION fi;
    BOOL ok = GetFileInformationByHandle(h, &fi);
    CloseHandle(h);
    char *exe_utf8 = ok ? to_utf8(exe_w) : NULL;
    if (is_heap) free(exe_w);
    if (!ok || !exe_utf8) {
        free(exe_utf8);
        return false;
    }
    unsigned long long pid = (unsigned long long)GetCurrentProcessId();
    unsigned long long vol = (unsigned long long)fi.dwVolumeSerialNumber;
    unsigned long long idx = ((unsigned long long)fi.nFileIndexHigh << 32) |
                             (unsigned long long)fi.nFileIndexLow;
    unsigned long long sz = ((unsigned long long)fi.nFileSizeHigh << 32) |
                            (unsigned long long)fi.nFileSizeLow;
    long long mtime_ns = (long long)filetime_to_unix_ns(fi.ftLastWriteTime);
    long long ctime_ns = (long long)filetime_to_unix_ns(fi.ftCreationTime);
    int n = snprintf(NULL, 0, "%llu:%s:%llu:%llu:%llu:%lld:%lld",
                     pid, exe_utf8, vol, idx, sz, mtime_ns, ctime_ns);
    if (n <= 0) { free(exe_utf8); return false; }
    char *buf = (char *)malloc((size_t)n + 1);
    if (!buf) { free(exe_utf8); return false; }
    snprintf(buf, (size_t)n + 1, "%llu:%s:%llu:%llu:%llu:%lld:%lld",
             pid, exe_utf8, vol, idx, sz, mtime_ns, ctime_ns);
    free(exe_utf8);
    *out = buf;
    return true;
}

static INIT_ONCE keel_exe_hash_once = INIT_ONCE_STATIC_INIT;
static char keel_exe_hash_buf[65];
static BOOL keel_exe_hash_ok = FALSE;

static BOOL CALLBACK compute_exe_blake256_cb(PINIT_ONCE once, PVOID param, PVOID *ctx) {
    (void)once;
    (void)param;
    (void)ctx;
    wchar_t stack_buf[1024];
    wchar_t *exe_w = NULL;
    bool is_heap = false;
    if (!get_self_exe_path_win(stack_buf, &exe_w, &is_heap)) return TRUE;
    HANDLE h = CreateFileW(exe_w, GENERIC_READ,
                           FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                           NULL, OPEN_EXISTING,
                           FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    if (is_heap) free(exe_w);
    if (h == INVALID_HANDLE_VALUE) return TRUE;
    uint8_t *io_buf = (uint8_t *)malloc(65536u);
    if (!io_buf) { CloseHandle(h); return TRUE; }
    KeelBlake2b256 st;
    b2b_init(&st);
    bool ok = true;
    for (;;) {
        DWORD got = 0;
        if (!ReadFile(h, io_buf, 65536u, &got, NULL)) { ok = false; break; }
        if (got == 0) break;
        b2b_update(&st, io_buf, (size_t)got);
    }
    free(io_buf);
    CloseHandle(h);
    if (ok) {
        b2b_final_hex(&st, keel_exe_hash_buf);
        keel_exe_hash_ok = TRUE;
    }
    return TRUE;
}

static const char *get_exe_blake256_hex(void) {
    InitOnceExecuteOnce(&keel_exe_hash_once, compute_exe_blake256_cb, NULL, NULL);
    return keel_exe_hash_ok ? keel_exe_hash_buf : NULL;
}
#else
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

static bool get_exe_stat_string(char **out) {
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
    b2b_init(&st);
    bool ok = true;
    for (;;) {
        ssize_t got = read(fd, io_buf, 65536u);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) { ok = false; break; }
        if (got == 0) break;
        b2b_update(&st, io_buf, (size_t)got);
    }
    free(io_buf);
    close(fd);
    if (ok) {
        b2b_final_hex(&st, keel_exe_hash_buf);
        keel_exe_hash_ok = true;
    }
}

static const char *get_exe_blake256_hex(void) {
    pthread_once(&keel_exe_hash_once, compute_exe_blake256_once);
    return keel_exe_hash_ok ? keel_exe_hash_buf : NULL;
}
#endif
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
        if (name->len == sizeof(KEEL_HOST_EXE_STAT) - 1 &&
            !memcmp(name->data, KEEL_HOST_EXE_STAT, name->len)) {
#ifdef __wasi__
            return finish_result_rooted(rt, frame, dst, "io error", 0);
#else
            char *stat_str = NULL;
            if (!get_exe_stat_string(&stat_str)) {
                return finish_result_rooted(rt, frame, dst, "io error", 0);
            }
            KeelObjString *vs = keel_alloc_string(rt, stat_str, strlen(stat_str));
            free(stat_str);
            size_t rv = keel_gc_root_push(rt, keel_val_obj(&vs->hdr));
            KeelObjVariant *some = keel_alloc_variant1(rt, "Option", "Some", rv);
            size_t rs = keel_gc_root_push(rt, keel_val_obj(&some->hdr));
            int32_t st = finish_result_rooted(rt, frame, dst, NULL, rs);
            keel_gc_root_pop(rt, mark);
            return st;
#endif
        }
        if (name->len == sizeof(KEEL_HOST_EXE_BLAKE256) - 1 &&
            !memcmp(name->data, KEEL_HOST_EXE_BLAKE256, name->len)) {
#ifdef __wasi__
            return finish_result_rooted(rt, frame, dst, "io error", 0);
#else
            const char *hex = get_exe_blake256_hex();
            if (!hex) {
                return finish_result_rooted(rt, frame, dst, "io error", 0);
            }
            KeelObjString *vs = keel_alloc_string(rt, hex, 64u);
            size_t rv = keel_gc_root_push(rt, keel_val_obj(&vs->hdr));
            KeelObjVariant *some = keel_alloc_variant1(rt, "Option", "Some", rv);
            size_t rs = keel_gc_root_push(rt, keel_val_obj(&some->hdr));
            int32_t st = finish_result_rooted(rt, frame, dst, NULL, rs);
            keel_gc_root_pop(rt, mark);
            return st;
#endif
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
        } else {
#ifdef _WIN32
            wchar_t *src_w = to_wide(src->data);
            wchar_t *dst_w = to_wide(dst_p->data);
            if (!src_w || !dst_w) {
                err_tag = "io error";
            } else if (!MoveFileExW(src_w, dst_w, MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)) {
                err_tag = win_error(GetLastError());
            }
            free(src_w);
            free(dst_w);
#else
            if (rename(src->data, dst_p->data) != 0) {
                err_tag = map_os_errno(errno);
            }
#endif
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
        if (!error) {
#ifndef __wasi__
            if (p.dag_pool) {
                error = run_dag_pool(&p);
            } else
#endif
#ifdef _WIN32
            if (p.batch_rsp) {
                error = run_batch_rsp_win(&p);
            } else
#endif
            {
                error = run_process(&p);
            }
        }
        free_process_fields(&p);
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
