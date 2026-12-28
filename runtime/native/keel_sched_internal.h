#ifndef KEEL_SCHED_INTERNAL_H
#define KEEL_SCHED_INTERNAL_H

#include "keel_rt_internal.h"

/* Private cross-TU interface shared only by keel_sched.c, keel_sched_shared.c,
 * and keel_send_codec.c. All exported symbols use keel_* (never keel_rt_*). */

typedef struct KeelSharedReleaseWl {
    KeelSharedHdr *inline_buf[16];
    KeelSharedHdr **items;
    size_t len;
    size_t cap;
} KeelSharedReleaseWl;

/* Waiter list & worker lifecycle helpers (keel_sched.c) */
KeelWaitNode *keel_waiter_list_detach_all_locked(KeelWaitNode **head, KeelWaitNode **tail);
void keel_exec_shutdown_workers(KeelExecState *exec);

/* Shared scope helpers (keel_sched_shared.c) */
KeelSharedScope *keel_shared_scope_new(void);
KeelSharedScope *keel_shared_scope_retain(KeelSharedScope *ss);
void keel_shared_scope_release(KeelSharedScope *ss);
void keel_shared_scope_add_task(KeelSharedScope *ss, KeelSharedTask *st);
KeelSharedTask **keel_shared_scope_take_all(KeelSharedScope *ss, size_t *out_len);

/* Shared-handle memory accounting & env helpers (keel_sched_shared.c) */
uint64_t keel_parse_async_env_u64(const char *name);
uint32_t keel_async_configured_threads(void);
uint64_t keel_shared_hdr_est_bytes(KeelSharedKind kind);
bool keel_exec_shared_budget_reserve(KeelExecState *exec, uint64_t add_bytes);
void keel_exec_shared_account_add(KeelExecState *exec, uint64_t bytes);
void keel_exec_shared_account_sub(KeelExecState *exec, uint64_t bytes);

/* Shared handle release worklist & registry helpers (keel_sched_shared.c) */
void keel_release_wl_init(KeelSharedReleaseWl *wl);
void keel_release_wl_fini(KeelSharedReleaseWl *wl);
void keel_release_wl_push(KeelSharedReleaseWl *wl, KeelSharedHdr *sh);
void keel_shared_list_unlink_locked(KeelExecState *exec, KeelSharedHdr *sh);
void keel_shared_release_into_wl(KeelSharedHdr *sh, KeelSharedReleaseWl *wl);
void keel_shared_destroy_payloads_wl(KeelSharedHdr *sh, KeelSharedReleaseWl *wl);
void keel_shared_free_mem(KeelSharedHdr *sh);

/* Per-shard MPSC inbox helpers (keel_sched_shared.c) */
void keel_mpsc_msg_dispose(KeelMpscMsg *m);
KeelMpscMsg *keel_mpsc_take_all(KeelMpscInbox *inbox);

/* Sendable codec worklist-aware free & task outcome export (keel_send_codec.c) */
void keel_send_blob_free_wl(KeelSendBlob *blob, KeelSharedReleaseWl *wl);
void keel_send_export_task_outcome(KeelRt *rt, KeelObjTask *t, KeelSharedTask *st);

#endif /* KEEL_SCHED_INTERNAL_H */
