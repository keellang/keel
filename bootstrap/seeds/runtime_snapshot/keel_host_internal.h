#ifndef KEEL_HOST_INTERNAL_H
#define KEEL_HOST_INTERNAL_H

#include "keel_rt_internal.h"

#ifdef _WIN32
#include <windows.h>
#include <wchar.h>
#endif

#define KEEL_MAX_PROC_OUTPUT (16u * 1024u * 1024u)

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

typedef struct KeelHostEnv {
    char **entries;
    size_t len, cap;
} KeelHostEnv;

typedef struct KeelHostProcess {
    char **argv;
    KeelHostEnv env;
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
} KeelHostProcess;

#ifndef __wasi__
typedef struct KeelDagNode {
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
} KeelDagNode;

typedef struct KeelDagState {
    KeelDagNode *nodes;
    int32_t n;
    int32_t todo_total;
    int32_t finished_count;
    int32_t *heap;
    int32_t heap_len;
    int32_t heap_cap;
} KeelDagState;

typedef struct KeelBlake2b256 {
    uint64_t h[8];
    uint64_t t0;
    uint64_t t1;
    uint8_t buf[128];
    size_t buflen;
} KeelBlake2b256;
#endif

/* Shared portable helpers (keel_host_os.c) */
const char *keel_host_map_os_errno(int code);
#ifndef _WIN32
const char *keel_host_map_spawn_errno(int code);
#endif
int64_t keel_host_monotonic_ns(void);
bool keel_host_set_env(KeelHostEnv *env, const char *key, size_t len, const char *value);
#ifndef __wasi__
bool keel_host_parse_strict_nonneg_i32(const char *s, int32_t *out);
#endif

/* Portable RFC 7693 BLAKE2b-256 (keel_host_fingerprint.c) */
#ifndef __wasi__
void keel_b2b_init(KeelBlake2b256 *st);
void keel_b2b_update(KeelBlake2b256 *st, const uint8_t *data, size_t len);
void keel_b2b_final_hex(KeelBlake2b256 *st, char out_hex[65]);
#endif

/* Portable DAG scheduler state machine (keel_host_dag.c) */
#ifndef __wasi__
void keel_dag_state_free(KeelDagState *st);
void keel_dag_heap_push(KeelDagState *st, int32_t idx);
int32_t keel_dag_heap_pop(KeelDagState *st);
bool keel_dag_parse_plan(const char *plan_path, KeelDagState *st);
bool keel_dag_format_task(const KeelDagState *st, int32_t idx, KeelStrBuf *sb);
void keel_dag_on_fail(KeelDagState *st, int32_t failed_idx);
void keel_dag_on_reply(KeelDagState *st, int32_t expected_idx, const char *line);
bool keel_dag_prepare_child_env(KeelHostEnv *env);
void keel_dag_fail_stderr(KeelHostProcess *p, int64_t code, const char *msg);
#endif

/* OS-specific process, DAG pool, batch RSP & self-exe hooks (keel_host_win.c / keel_host_posix.c) */
#ifdef _WIN32
const char *keel_host_win_error(DWORD code);
wchar_t *keel_host_to_wide(const char *s);
char *keel_host_to_utf8(const wchar_t *s);
const char *keel_host_run_batch_rsp_win(KeelHostProcess *p);
#endif
const char *keel_host_run_process(KeelHostProcess *p);
#ifndef __wasi__
const char *keel_host_run_dag_pool(KeelHostProcess *p);
bool keel_host_get_exe_stat_string(char **out);
const char *keel_host_get_exe_blake256_hex(void);
#endif

#endif /* KEEL_HOST_INTERNAL_H */
