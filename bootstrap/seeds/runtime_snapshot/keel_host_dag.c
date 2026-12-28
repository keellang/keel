#if !defined(_WIN32) && !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#define _XOPEN_SOURCE 700
#define _DEFAULT_SOURCE 1
#endif

#include "keel_rt_internal.h"
#include "keel_host_internal.h"

#ifndef __wasi__
#if !defined(_WIN32)
#include <fcntl.h>
#include <unistd.h>
#endif
void keel_dag_state_free(KeelDagState *st) {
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

static bool dag_heap_higher(const KeelDagState *st, int32_t a, int32_t b) {
    int32_t pa = st->nodes[a].priority;
    int32_t pb = st->nodes[b].priority;
    return pa > pb || (pa == pb && a < b);
}

void keel_dag_heap_push(KeelDagState *st, int32_t idx) {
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

int32_t keel_dag_heap_pop(KeelDagState *st) {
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
        if (!keel_host_parse_strict_nonneg_i32(num, &v) || v >= n) { free(arr); return false; }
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
    wchar_t *wide = keel_host_to_wide(path);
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

bool keel_dag_parse_plan(const char *plan_path, KeelDagState *st) {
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
        !keel_host_parse_strict_nonneg_i32(l4, &n) || n > 1000000) {
        free(text);
        return false;
    }
    if (n == 0) {
        free(text);
        return true;
    }
    st->nodes = (KeelDagNode *)calloc((size_t)n, sizeof(KeelDagNode));
    st->heap = (int32_t *)malloc((size_t)n * sizeof(int32_t));
    if (!st->nodes || !st->heap) {
        keel_dag_state_free(st);
        free(text);
        return false;
    }
    st->n = n;
    st->heap_cap = n;

    for (int32_t i = 0; i < n; i++) {
        char *ln = dag_next_line(&cur);
        if (!ln) { keel_dag_state_free(st); free(text); return false; }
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
            !keel_host_parse_strict_nonneg_i32(toks[1], &idx) || idx != i ||
            !keel_host_parse_strict_nonneg_i32(toks[2], &state) || state > 2 ||
            !keel_host_parse_strict_nonneg_i32(toks[3], &prio) ||
            !keel_host_parse_strict_nonneg_i32(toks[4], &in_deg)) {
            keel_dag_state_free(st);
            free(text);
            return false;
        }
        KeelDagNode *nd = &st->nodes[i];
        nd->idx = i;
        nd->state = state;
        nd->priority = prio;
        if (state == 1) {
            if (!dag_is_hex64(toks[5])) { keel_dag_state_free(st); free(text); return false; }
            memcpy(nd->ksig, toks[5], 65);
        }
        if (!dag_parse_int_csv(toks[6], n, &nd->deps, &nd->dep_count) ||
            !dag_parse_int_csv(toks[7], n, &nd->dependents, &nd->dependent_count)) {
            keel_dag_state_free(st);
            free(text);
            return false;
        }
    }
    free(text);

    for (int32_t i = 0; i < n; i++) {
        KeelDagNode *nd = &st->nodes[i];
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
            if (rem == 0) keel_dag_heap_push(st, i);
        }
    }
    return true;
}

bool keel_dag_format_task(const KeelDagState *st, int32_t idx, KeelStrBuf *sb) {
    sb->len = 0;
    const KeelDagNode *nd = &st->nodes[idx];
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

void keel_dag_on_fail(KeelDagState *st, int32_t failed_idx) {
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
            const KeelDagNode *un = &st->nodes[u];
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

void keel_dag_on_reply(KeelDagState *st, int32_t expected_idx, const char *line) {
    if (!line || strncmp(line, "OK ", 3) != 0) {
        keel_dag_on_fail(st, expected_idx);
        return;
    }
    const char *p = line + 3;
    const char *sp = strchr(p, ' ');
    if (!sp || sp == p || (size_t)(sp - p) >= 24) {
        keel_dag_on_fail(st, expected_idx);
        return;
    }
    char num[24];
    memcpy(num, p, (size_t)(sp - p));
    num[sp - p] = '\0';
    int32_t got_idx = -1;
    const char *ksig = sp + 1;
    if (!keel_host_parse_strict_nonneg_i32(num, &got_idx) || got_idx != expected_idx || !dag_is_hex64(ksig)) {
        keel_dag_on_fail(st, expected_idx);
        return;
    }
    KeelDagNode *nd = &st->nodes[expected_idx];
    if (nd->state != 0 || nd->failed) return;
    memcpy(nd->ksig, ksig, 65);
    nd->state = 1;
    st->finished_count++;
    for (int32_t k = 0; k < nd->dependent_count; k++) {
        int32_t c = nd->dependents[k];
        if (st->nodes[c].state == 0 && !st->nodes[c].failed) {
            st->nodes[c].rem_in_deg--;
            if (st->nodes[c].rem_in_deg == 0) {
                keel_dag_heap_push(st, c);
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

bool keel_dag_prepare_child_env(KeelHostEnv *env) {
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
    return keel_host_set_env(env, "KEEL_IN_WAVE_WORKER", 19, "1");
}

void keel_dag_fail_stderr(KeelHostProcess *p, int64_t code, const char *msg) {
    keel_sb_append_str(&p->output[1], msg);
    keel_sb_append_char(&p->output[1], '\n');
    p->code = code;
}
#endif /* !__wasi__ */
