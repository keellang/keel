#include "keel_rt_internal.h"
#include "keel_host_internal.h"

#ifdef _WIN32
#include <io.h>

const char *keel_host_win_error(DWORD code) {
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

wchar_t *keel_host_to_wide(const char *s) {
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (!n) return NULL;
    wchar_t *p = malloc((size_t)n * sizeof(*p));
    if (p) MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, p, n);
    return p;
}

char *keel_host_to_utf8(const wchar_t *s) {
    int n = WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, s, -1, NULL, 0, NULL, NULL);
    if (!n) return NULL;
    char *p = malloc((size_t)n);
    if (!p) { SetLastError(ERROR_NOT_ENOUGH_MEMORY); return NULL; }
    WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, s, -1, p, n, NULL, NULL);
    return p;
}

/* CreateProcessW searches the parent's PATH and directory even when passed
   an environment block. Resolve against the child's overrides ourselves. */
static const char *resolve_windows_program(const KeelHostProcess *p, wchar_t **app) {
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
        wchar_t *candidate = keel_host_to_wide(path.data);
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
    wchar_t *result = keel_host_to_wide(cmd.data);
    keel_sb_free(&cmd);
    return result;
}

static int cmp_windows_env(const void *a, const void *b) {
    return _stricmp(*(char *const *)a, *(char *const *)b);
}

static wchar_t *windows_env(KeelHostEnv *env) {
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

static const char *wait_process(KeelHostProcess *p, HANDLE process, HANDLE threads[3], int64_t start) {
    HANDLE pending[4] = {process};
    DWORD total = 1;
    for (int i = 0; i < 3; i++) if (threads[i]) pending[total++] = threads[i];
    for (DWORD count = total; count; count--) {
        DWORD timeout = INFINITE;
        if (p->timeout_ms > 0) {
            int64_t left = p->timeout_ms - (keel_host_monotonic_ns() - start) / 1000000;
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

const char *keel_host_run_process(KeelHostProcess *p) {
    wchar_t *app = NULL;
    const char *error = resolve_windows_program(p, &app);
    if (error) return error;
    error = "io error";
    wchar_t *cmd = command_line(p->argv);
    wchar_t *dir = p->cwd ? keel_host_to_wide(p->cwd) : NULL;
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
    int64_t start = keel_host_monotonic_ns();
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
        error = keel_host_win_error(GetLastError());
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

static void strip_batch_env(KeelHostEnv *env) {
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
    wchar_t *rc_wide = keel_host_to_wide(rc_path);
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
        wchar_t *err_wide = keel_host_to_wide(err_path);
        free(err_path);
        if (err_wide) {
            (void)write_all_win_file(err_wide, msg, strlen(msg));
            free(err_wide);
        }
    }
    (void)write_job_rc_win(dir, idx, 127u);
}

static void batch_fail_stderr(KeelHostProcess *p, int64_t code, const char *msg) {
    keel_sb_append_str(&p->output[1], msg);
    keel_sb_append_char(&p->output[1], '\n');
    p->code = code;
}

typedef struct {
    HANDLE proc;
    int32_t idx;
    bool in_job;
} BatchSlot;

const char *keel_host_run_batch_rsp_win(KeelHostProcess *p) {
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
    if (!keel_host_parse_strict_nonneg_i32(p->par_count, &count)) {
        batch_fail_stderr(p, 1, "KEEL_HOST_BATCH_RSP: invalid KEEL_PAR_COUNT");
        return NULL;
    }
    if (!keel_host_parse_strict_nonneg_i32(p->par_jobs, &jobs) || jobs < 1) {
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
    KeelHostProcess rp = *p;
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
    wchar_t *cwd_wide = p->cwd ? keel_host_to_wide(p->cwd) : NULL;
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
        return keel_host_win_error(GetLastError());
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
    int64_t start = keel_host_monotonic_ns();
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
            wchar_t *out_wide = keel_host_to_wide(out_path);
            wchar_t *err_wide = keel_host_to_wide(err_path);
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
            int64_t left = p->timeout_ms - (keel_host_monotonic_ns() - start) / 1000000;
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

    char *resolve_argv[2] = { p->dag_exe, NULL };
    KeelHostProcess rp = *p;
    rp.argv = resolve_argv;
    wchar_t *app = NULL;
    const char *resolve_err = resolve_windows_program(&rp, &app);
    if (resolve_err) {
        keel_dag_state_free(&st);
        keel_dag_fail_stderr(p, 127, "KEEL_HOST_DAG_POOL: could not resolve worker executable");
        return NULL;
    }

    char *child_argv[6] = {
        p->dag_exe, "--internal-wave-check", "dag-worker", p->dag_plan, p->dag_cache, NULL
    };
    wchar_t *cmd = command_line(child_argv);
    if (!keel_dag_prepare_child_env(&p->env)) {
        keel_dag_state_free(&st);
        free(app);
        free(cmd);
        return "io error";
    }
    wchar_t *env = windows_env(&p->env);
    wchar_t *cwd_wide = p->cwd ? keel_host_to_wide(p->cwd) : NULL;
    if (!cmd || !env || (p->cwd && !cwd_wide)) {
        keel_dag_state_free(&st);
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
    int64_t start_ns = keel_host_monotonic_ns();
    KeelStrBuf task_buf = {0};

    while (!error && alive_workers > 0) {
        for (int32_t i = 0; i < spawned && st.heap_len > 0; i++) {
            DagWinWorker *w = &workers[i];
            if (!w->alive || w->write_dead || w->current_idx >= 0) continue;
            int32_t idx = keel_dag_heap_pop(&st);
            if (!keel_dag_format_task(&st, idx, &task_buf)) {
                keel_dag_on_fail(&st, idx);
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
                if (any_usable) keel_dag_heap_push(&st, idx);
                else keel_dag_on_fail(&st, idx);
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
                int64_t left = p->timeout_ms - (keel_host_monotonic_ns() - start_ns) / 1000000;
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
                    keel_dag_on_reply(&st, tid, batch[bi].line);
                }
                free(batch[bi].line);
            } else {
                if (w->current_idx >= 0) {
                    int32_t tid = w->current_idx;
                    w->current_idx = -1;
                    in_flight--;
                    keel_dag_on_fail(&st, tid);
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
    keel_dag_state_free(&st);

    if (!error) {
        keel_sb_append_str(&p->output[0], "KEEL_DAG_POOL_OK\n");
        p->code = 0;
    }
    return error;
}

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

bool keel_host_get_exe_stat_string(char **out) {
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
    char *exe_utf8 = ok ? keel_host_to_utf8(exe_w) : NULL;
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
    keel_b2b_init(&st);
    bool ok = true;
    for (;;) {
        DWORD got = 0;
        if (!ReadFile(h, io_buf, 65536u, &got, NULL)) { ok = false; break; }
        if (got == 0) break;
        keel_b2b_update(&st, io_buf, (size_t)got);
    }
    free(io_buf);
    CloseHandle(h);
    if (ok) {
        keel_b2b_final_hex(&st, keel_exe_hash_buf);
        keel_exe_hash_ok = TRUE;
    }
    return TRUE;
}

const char *keel_host_get_exe_blake256_hex(void) {
    InitOnceExecuteOnce(&keel_exe_hash_once, compute_exe_blake256_cb, NULL, NULL);
    return keel_exe_hash_ok ? keel_exe_hash_buf : NULL;
}
#endif /* _WIN32 */
