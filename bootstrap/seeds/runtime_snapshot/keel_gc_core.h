#ifndef KEEL_GC_CORE_H
#define KEEL_GC_CORE_H

#include <stddef.h>
#include <stdint.h>

/* Sequential GC primitives. The caller owns all buffers and list nodes. */
enum {
    KEEL_GC_CORE_OLD        = 1u,
    KEEL_GC_CORE_MARKED     = 2u,
    KEEL_GC_CORE_REMEMBERED = 4u,
    KEEL_GC_CORE_FORWARDED  = 8u
};

typedef struct KeelGcCoreHdr {
    uint8_t kind;
    uint8_t flags;
    uint16_t reserved;
    uint32_t reserved2;
    size_t obj_size;
    struct KeelGcCoreHdr *gc_next;
} KeelGcCoreHdr;

typedef struct KeelGcCoreFatHandle {
    KeelGcCoreHdr *base_obj;
    size_t offset;
    size_t len;
} KeelGcCoreFatHandle;

typedef struct KeelGcCoreArena {
    uint8_t *base;
    size_t cap;
    size_t used;
} KeelGcCoreArena;

typedef struct KeelGcCoreRemset {
    KeelGcCoreHdr **entries;
    size_t count;
    size_t cap;
} KeelGcCoreRemset;

typedef struct KeelGcCoreOldList {
    KeelGcCoreHdr *head;
    size_t count;
    size_t bytes;
} KeelGcCoreOldList;

typedef struct KeelGcCoreWorklist {
    KeelGcCoreHdr **items;
    size_t scan;
    size_t free_idx;
    size_t cap;
} KeelGcCoreWorklist;

int keel_gc_core_checked_align8(size_t size, size_t *out);
KeelGcCoreHdr *keel_gc_core_nursery_alloc(KeelGcCoreArena *arena, uint8_t kind, size_t aligned_size);

/* Barrier, forwarding and mark return 1 for an insertion, 0 for an existing
 * edge or a no-op, and -1 to request storage without changing any state.
 * A fresh destination must be disjoint and hold the entire source object. */
int keel_gc_core_write_barrier(KeelGcCoreRemset *remset, KeelGcCoreHdr *owner,
                               const KeelGcCoreHdr *child);
int keel_gc_core_forward_slot(KeelGcCoreHdr **slot, KeelGcCoreHdr *dst_copy,
                              KeelGcCoreOldList *old_list, KeelGcCoreWorklist *wl);
int keel_gc_core_rewrite_fat_handle(KeelGcCoreFatHandle *handle, KeelGcCoreHdr *dst_copy,
                                    KeelGcCoreOldList *old_list, KeelGcCoreWorklist *wl);
KeelGcCoreHdr *keel_gc_core_cheney_next(KeelGcCoreWorklist *wl);
int keel_gc_core_mark_slot(KeelGcCoreHdr *obj, KeelGcCoreWorklist *wl);

/* Advance to the next link only for a retained node. The caller reclaims
 * the returned detached node and continues at the same link. */
KeelGcCoreHdr *keel_gc_core_sweep_step(KeelGcCoreHdr **cursor, KeelGcCoreOldList *old_list,
                                       int *out_advance);
void keel_gc_core_poison_nursery(KeelGcCoreArena *arena, uint8_t poison_byte);

#endif /* KEEL_GC_CORE_H */
