#ifndef KEEL_TEST_SMOKE_H
#define KEEL_TEST_SMOKE_H

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "keel_rt_internal.h"
#include "keel_cabi.h"
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#elif !defined(_WIN32) && !defined(__wasi__)
#include <pthread.h>
#endif

extern uint32_t g_checks;
extern const KeelSpan k_sched_spans[];
extern const int32_t k_p1[];
extern const int32_t k_p2[];

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
        exit(1); \
    } \
    (void)keel_atomic_fetch_add_u32(&g_checks, 1u); \
} while (0)

void test_fip_reuse_gc_torture(void);
void test_disentangled_par_multicore(void);
void test_scoped_stack_arena(void);
void test_abi_v2_inline_nursery_and_unboxed_arrays(void);
void test_w10_arena_policy_and_scoped_closures(void);
void test_concurrency_bugfixes(void);
void test_gamma_phase2(void);
void test_gamma_phase3(void);

#endif /* KEEL_TEST_SMOKE_H */
