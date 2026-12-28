#include "keel_rt_internal.h"
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <windows.h>

static bool win32_write_all_handle(HANDLE h, const uint8_t *data, size_t len) {
    if (h == NULL || h == INVALID_HANDLE_VALUE) return false;
    size_t off = 0;
    while (off < len) {
        size_t rem = len - off;
        DWORD chunk = rem > 0x40000000u ? (DWORD)0x40000000u : (DWORD)rem;
        DWORD written = 0;
        if (!WriteFile(h, data + off, chunk, &written, NULL) || written == 0) return false;
        off += (size_t)written;
    }
    return true;
}
#else
#include <unistd.h>
#endif

/* ============================================================================
 * Synchronous Host Stream & File I/O Runtime ABI Operations
 * ============================================================================ */

static FILE *io_open(const char *path, bool reading) {
#ifdef _WIN32
    /* The Windows narrow CRT interprets filenames in the active code page. */
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, NULL, 0);
    if (n == 0) { errno = EINVAL; return NULL; }
    wchar_t *wide = malloc((size_t)n * sizeof(*wide));
    if (!wide) { errno = ENOMEM; return NULL; }
    MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path, -1, wide, n);
    FILE *file = _wfopen(wide, reading ? L"rb" : L"wb");
    int saved = errno;
    free(wide);
    errno = saved;
    return file;
#else
    return fopen(path, reading ? "rb" : "wb");
#endif
}

static const char *io_error(int code, bool reading) {
    if (reading && code == ENOENT) return "missing";
    if (code == EACCES || code == EPERM) return "denied";
    return "io error";
}

static bool rt_record_output(KeelRt *rt, bool is_stderr, bool is_binary,
                             const char *data, size_t len, bool newline) {
    if (rt->exec && (rt->is_worker_shard || rt->exec->mt_active)) {
        return keel_exec_record_output(rt->exec, is_stderr, is_binary, data, len, newline);
    }
    /* A new invocation reuses the events array with output_count reset. */
    if (!rt->output_count) rt->output_bytes = 0;
    if (len == SIZE_MAX) return false;
    if (rt->output_count == rt->output_cap) {
        size_t new_cap = rt->output_cap ? rt->output_cap * 2 : 16;
        KeelOutputEvent *next = (KeelOutputEvent *)realloc(rt->outputs, new_cap * sizeof(KeelOutputEvent));
        if (!next) return false;
        rt->outputs = next;
        rt->output_cap = new_cap;
    }
    char *copy = (char *)malloc(len + 1);
    if (!copy) return false;
    if (len > 0) memcpy(copy, data, len);
    if (newline) copy[len++] = '\n';
    rt->outputs[rt->output_count++] = (KeelOutputEvent){is_stderr, is_binary, copy, len};
    rt->output_bytes += len;
    return true;
}

typedef enum { IO_UNIT, IO_STRING, IO_BYTES, IO_LINE, IO_EOF } IoPayload;

static int32_t finish_io_result(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *error,
                                IoPayload kind, const char *data, size_t len) {
    size_t mark = rt->temp_root_count;
    KeelVal value = keel_val_unit();
    if (error) {
        value = keel_val_obj(&keel_alloc_string(rt, error, strlen(error))->hdr);
    } else if (kind == IO_BYTES) {
        value = keel_val_obj(&keel_alloc_bytes_copy(rt, (const uint8_t *)data, len)->hdr);
    } else if (kind == IO_EOF) {
        value = keel_val_obj(&keel_alloc_variant0(rt, "Option", "None")->hdr);
    } else if (kind == IO_STRING || kind == IO_LINE) {
        value = keel_val_obj(&keel_alloc_string(rt, data, len)->hdr);
        if (kind == IO_LINE) {
            size_t text = keel_gc_root_push(rt, value);
            value = keel_val_obj(&keel_alloc_variant1(rt, "Option", "Some", text)->hdr);
        }
    }
    size_t root = keel_gc_root_push(rt, value);
    KeelObjVariant *result = keel_alloc_variant1(rt, "Result", error ? "Err" : "Ok", root);
    frame->hdr.slots[dst] = keel_val_obj(&result->hdr);
    keel_gc_root_pop(rt, mark);
    return KEEL_OK;
}

#ifdef _WIN32
static const char *file_read_error(DWORD code) {
    switch (code) {
    case ERROR_FILE_NOT_FOUND:
    case ERROR_PATH_NOT_FOUND:
    case ERROR_INVALID_DRIVE: return "missing";
    case ERROR_ACCESS_DENIED:
    case ERROR_SHARING_VIOLATION:
    case ERROR_PRIVILEGE_NOT_HELD: return "denied";
    default: return "io error";
    }
}

static int32_t read_file_bytes_win(KeelRt *rt, KeelFrame *frame, int32_t dst, KeelObjString *path) {
    if (!path->len || memchr(path->data, '\0', path->len))
        return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);

    wchar_t local[MAX_PATH];
    wchar_t *wide = local;
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, local, MAX_PATH)) {
        int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, NULL, 0);
        if (!n) return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);
        wide = malloc((size_t)n * sizeof(*wide));
        if (!wide || !MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, path->data, -1, wide, n)) {
            free(wide);
            return finish_io_result(rt, frame, dst, "io error", IO_UNIT, NULL, 0);
        }
    }
    HANDLE file = CreateFileW(wide, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                              NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN, NULL);
    DWORD open_error = GetLastError();
    if (wide != local) free(wide);
    if (file == INVALID_HANDLE_VALUE)
        return finish_io_result(rt, frame, dst, file_read_error(open_error), IO_UNIT, NULL, 0);

    const char *error = NULL;
    size_t mark = rt->temp_root_count;
    size_t root = keel_gc_root_push(rt, keel_val_unit());
    size_t len = 0, cap = 0;
    const size_t limit = SIZE_MAX - sizeof(KeelObjByteBuf) - 7;
    LARGE_INTEGER size;
    bool is_pipe = (GetFileType(file) == FILE_TYPE_PIPE);
    if (GetFileSizeEx(file, &size) && size.QuadPart > 0) {
        if ((uint64_t)size.QuadPart > limit) error = "io error";
        else cap = (size_t)size.QuadPart;
    }
    KeelObjByteBuf *buf = NULL;
    if (cap) {
        buf = keel_alloc_byte_buf(rt, cap);
        rt->temp_roots[root] = keel_val_obj(&buf->hdr);
    }
    /* A size is only a hint. Probe EOF before growing, including on pipes
     * and zero-size files. A short successful read need not be the last. */
    uint8_t extra[8192];
    while (!error) {
        size_t space = cap - len;
        uint8_t *out = space ? buf->data + len : extra;
        size_t want = space ? space : sizeof(extra);
        if (want > 0x40000000u) want = 0x40000000u;
        DWORD got = 0;
        if (!ReadFile(file, out, (DWORD)want, &got, NULL)) {
            DWORD code = GetLastError();
            if (code == ERROR_BROKEN_PIPE || code == ERROR_HANDLE_EOF) break;
            if (code != ERROR_MORE_DATA || !got) {
                error = file_read_error(code);
                break;
            }
        }
        if (!got) { if (is_pipe) continue; break; }
        if (!space) {
            if (got > limit - len) { error = "io error"; break; }
            cap = cap > limit / 2 ? limit : cap * 2;
            if (cap < len + got) cap = len + got;
            if (cap < sizeof(extra)) cap = sizeof(extra);
            buf = keel_alloc_byte_buf(rt, cap);
            KeelObjByteBuf *old = (KeelObjByteBuf *)keel_val_as_obj(rt->temp_roots[root]);
            if (len) memcpy(buf->data, old->data, len);
            memcpy(buf->data + len, extra, got);
            rt->temp_roots[root] = keel_val_obj(&buf->hdr);
        }
        len += got;
    }
    if (!CloseHandle(file) && !error) error = file_read_error(GetLastError());
    if (!error) {
        KeelObjBytes *bytes = len ? keel_alloc_bytes_view(rt, root, 0, len)
                                 : keel_alloc_bytes_copy(rt, NULL, 0);
        rt->temp_roots[root] = keel_val_obj(&bytes->hdr);
        frame->hdr.slots[dst] = keel_val_obj(&keel_alloc_variant1(rt, "Result", "Ok", root)->hdr);
    }
    keel_gc_root_pop(rt, mark);
    return error ? finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0) : KEEL_OK;
}
#endif

/* A single OS read can return a partial header, or several frames. fread with
   a full buffer size would wait for more bytes on a still-open pipe. */
static bool refill_stdin(KeelRt *rt) {
    enum { chunk = 8192 };
    if (rt->stdin_pos < rt->stdin_len || rt->stdin_eof) return true;
    if (!rt->stdin_buf) {
        rt->stdin_buf = malloc(chunk);
        if (!rt->stdin_buf) return false;
    }
#ifdef _WIN32
    HANDLE h = GetStdHandle(STD_INPUT_HANDLE);
    DWORD n = 0;
    if (!ReadFile(h, rt->stdin_buf, chunk, &n, NULL)) {
        DWORD e = GetLastError();
        if (e != ERROR_BROKEN_PIPE && e != ERROR_HANDLE_EOF) return false;
        n = 0;
    }
#else
    ssize_t n;
    do { n = read(STDIN_FILENO, rt->stdin_buf, chunk); } while (n < 0 && errno == EINTR);
    if (n < 0) return false;
#endif
    rt->stdin_pos = 0;
    rt->stdin_len = (size_t)n;
    rt->stdin_eof = n == 0;
    return true;
}

static int32_t read_stdin_result(KeelRt *rt, KeelFrame *frame, int32_t dst,
                                 IoPayload kind, int64_t remaining) {
    KeelStrBuf data;
    keel_sb_init(&data);
    const char *error = remaining < 0 ? "io error" : NULL;
    while (remaining > 0) {
        if (!refill_stdin(rt)) { error = "io error"; break; }
        if (rt->stdin_eof) {
            if (kind == IO_LINE && !data.len) kind = IO_EOF;
            break;
        }
        const char *start = rt->stdin_buf + rt->stdin_pos;
        size_t n = rt->stdin_len - rt->stdin_pos;
        if ((int64_t)n > remaining) n = (size_t)remaining;
        const char *lf = kind == IO_LINE ? memchr(start, '\n', n) : NULL;
        if (lf) n = (size_t)(lf - start);
        keel_sb_append_mem(&data, start, n);
        rt->stdin_pos += n;
        if (lf) {
            rt->stdin_pos++;
            if (data.len && data.data[data.len - 1] == '\r') data.len--;
            break;
        }
        remaining -= (int64_t)n;
    }
    if (!error && kind != IO_BYTES && !keel_utf8_is_valid((const uint8_t *)data.data, data.len))
        error = "invalid UTF-8";
    int32_t status = finish_io_result(rt, frame, dst, error, kind, data.data, data.len);
    keel_sb_free(&data);
    return status;
}

static const char *output_data(KeelObjHdr *obj, bool binary, size_t *len) {
    if (!obj) return NULL;
    if (binary && obj->kind == KEEL_OBJ_BYTES) {
        KeelObjBytes *b = (KeelObjBytes *)obj;
        *len = b->len;
        return b->len ? (const char *)b->buf->data + b->start : "";
    }
    if (!binary && obj->kind == KEEL_OBJ_STRING) {
        KeelObjString *s = (KeelObjString *)obj;
        *len = s->len;
        return s->data;
    }
    return NULL;
}

int32_t keel_rt_io_op(KeelRt *rt, KeelFrame *frame, int32_t dst, const char *op,
                      const int32_t *args, int32_t argc, int32_t span_id) {
    if (rt->ctfe_budget != NULL) {
        return keel_raise_fatal_span_id(rt, "IO operation is not allowed in constant evaluation", span_id);
    }

    bool binary = strcmp(op, "write_stdout_bytes") == 0;
    if ((binary || strcmp(op, "println") == 0 || strcmp(op, "eprintln") == 0) && argc == 1) {
        bool is_stderr = op[0] == 'e';
        size_t len;
        const char *data = output_data(keel_val_as_obj(frame->hdr.slots[args[0]]), binary, &len);
        if (!data) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        const char *error = NULL;
        if (rt->capture_output) {
            if (!rt_record_output(rt, is_stderr, binary, data, len, !binary)) error = "io error";
        } else {
            FILE *stream = is_stderr ? stderr : stdout;
#ifdef _WIN32
            if (rt->embedded_mode) {
                HANDLE h = GetStdHandle(is_stderr ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
                if (fflush(stream) || !win32_write_all_handle(h, (const uint8_t *)data, len) ||
                    (!binary && !win32_write_all_handle(h, (const uint8_t *)"\n", 1)))
                    error = "io error";
                return finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0);
            }
            _setmode(_fileno(stream), _O_BINARY);
#endif
            if (fwrite(data, 1, len, stream) != len ||
                (!binary && fputc('\n', stream) == EOF) || fflush(stream) != 0)
                error = "io error";
        }
        return finish_io_result(rt, frame, dst, error, IO_UNIT, NULL, 0);
    }

    if (strcmp(op, "read_stdin") == 0 && argc == 0)
        return read_stdin_result(rt, frame, dst, IO_STRING, INT64_MAX);
    if (strcmp(op, "read_stdin_line") == 0 && argc == 0)
        return read_stdin_result(rt, frame, dst, IO_LINE, INT64_MAX);
    if (strcmp(op, "read_stdin_bytes") == 0 && argc == 1) {
        KeelVal count = frame->hdr.slots[args[0]];
        if (count.tag != KEEL_VAL_INT)
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        return read_stdin_result(rt, frame, dst, IO_BYTES, count.payload);
    }

#ifdef _WIN32
    if (argc == 1 && strcmp(op, "read_file_bytes") == 0) {
        KeelObjHdr *o = keel_val_as_obj(frame->hdr.slots[args[0]]);
        if (!o || o->kind != KEEL_OBJ_STRING)
            return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
        return read_file_bytes_win(rt, frame, dst, (KeelObjString *)o);
    }
#endif
    /* POSIX host dispatch already reads open/fstat/read into a rooted byte buffer. */
    bool os_handled = false;
    int32_t os_status = keel_host_os_op(rt, frame, dst, op, args, argc, span_id, &os_handled);
    if (os_handled) return os_status;

    bool reading = strcmp(op, "read_file") == 0 || strcmp(op, "read_file_bytes") == 0;
    binary = strcmp(op, "read_file_bytes") == 0 || strcmp(op, "write_file_bytes") == 0;
    if (!(reading ? argc == 1 : (binary || strcmp(op, "write_file") == 0) && argc == 2))
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);

    KeelObjHdr *ph = keel_val_as_obj(frame->hdr.slots[args[0]]);
    if (!ph || ph->kind != KEEL_OBJ_STRING)
        return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
    KeelObjString *path = (KeelObjString *)ph;
    const char *data = NULL;
    size_t len = 0;
    if (!reading) {
        data = output_data(keel_val_as_obj(frame->hdr.slots[args[1]]), binary, &len);
        if (!data) return keel_raise_fatal_span_id(rt, "invalid verified IR: Io_op", span_id);
    }
    KeelStrBuf contents;
    keel_sb_init(&contents);
    const char *error = NULL;
    if ((binary && !path->len) || memchr(path->data, '\0', path->len)) {
        error = "io error";
    } else {
        FILE *file = io_open(path->data, reading);
        if (!file) {
            error = io_error(errno, reading);
        } else {
            if (reading) {
                char chunk[8192];
                size_t n;
                do {
                    n = fread(chunk, 1, sizeof(chunk), file);
                    if (ferror(file)) { error = io_error(errno, true); break; }
                    keel_sb_append_mem(&contents, chunk, n);
                } while (n == sizeof(chunk));
            } else {
                if (fwrite(data, 1, len, file) != len)
                    error = io_error(errno, false);
            }
            if (fclose(file) != 0 && !error) error = io_error(errno, reading);
        }
    }
    if (!error && reading && !binary && !keel_utf8_is_valid((const uint8_t *)contents.data, contents.len))
        error = "invalid UTF-8";

    IoPayload kind = !reading ? IO_UNIT : binary ? IO_BYTES : IO_STRING;
    int32_t status = finish_io_result(rt, frame, dst, error, kind, contents.data, contents.len);
    keel_sb_free(&contents);
    return status;
}
