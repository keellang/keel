#include "keel_gc_core.h"
#include <string.h>

int keel_gc_core_checked_align8(size_t size, size_t *out) {
    if (size < sizeof(KeelGcCoreHdr)) size = sizeof(KeelGcCoreHdr);
    if (size > SIZE_MAX - 7u) return 0;
    *out = (size + 7u) & ~(size_t)7u;
    return 1;
}

KeelGcCoreHdr *keel_gc_core_nursery_alloc(KeelGcCoreArena *arena, uint8_t kind, size_t aligned_size) {
    if (aligned_size < sizeof(KeelGcCoreHdr) || (aligned_size & 7u) != 0 ||
        arena->used > arena->cap || aligned_size > arena->cap - arena->used) {
        return NULL;
    }
    uint8_t *bytes = arena->base + arena->used;
    for (size_t i = 0; i < aligned_size; i++) bytes[i] = 0;
    KeelGcCoreHdr *obj = (KeelGcCoreHdr *)bytes;
    obj->kind = kind;
    obj->flags = 0;
    obj->obj_size = aligned_size;
    obj->gc_next = NULL;
    arena->used += aligned_size;
    return obj;
}

int keel_gc_core_write_barrier(KeelGcCoreRemset *remset, KeelGcCoreHdr *owner,
                               const KeelGcCoreHdr *child) {
    if (owner == NULL || child == NULL || !(owner->flags & KEEL_GC_CORE_OLD) ||
        (child->flags & KEEL_GC_CORE_OLD) || (owner->flags & KEEL_GC_CORE_REMEMBERED)) {
        return 0;
    }
    if (remset->count >= remset->cap) return -1;
    owner->flags |= KEEL_GC_CORE_REMEMBERED;
    remset->entries[remset->count++] = owner;
    return 1;
}

int keel_gc_core_forward_slot(KeelGcCoreHdr **slot, KeelGcCoreHdr *dst_copy,
                              KeelGcCoreOldList *old_list, KeelGcCoreWorklist *wl) {
    KeelGcCoreHdr *src = *slot;
    if (src == NULL || (src->flags & KEEL_GC_CORE_OLD)) return 0;
    if (src->flags & KEEL_GC_CORE_FORWARDED) {
        *slot = src->gc_next;
        return 0;
    }
    if (dst_copy == NULL || wl->free_idx >= wl->cap) return -1;

    size_t size = src->obj_size;
    if (size < sizeof(KeelGcCoreHdr)) return -1;
    dst_copy->kind = src->kind;
    dst_copy->flags = KEEL_GC_CORE_OLD;
    dst_copy->reserved = src->reserved;
    dst_copy->reserved2 = src->reserved2;
    dst_copy->obj_size = size;
    dst_copy->gc_next = old_list->head;
    if (size > sizeof(KeelGcCoreHdr)) {
        const unsigned char *from = (const unsigned char *)src + sizeof(KeelGcCoreHdr);
        unsigned char *to = (unsigned char *)dst_copy + sizeof(KeelGcCoreHdr);
        memcpy(to, from, size - sizeof(KeelGcCoreHdr));
    }
    old_list->head = dst_copy;
    old_list->count++;
    old_list->bytes += size;
    src->flags |= KEEL_GC_CORE_FORWARDED;
    src->gc_next = dst_copy;
    wl->items[wl->free_idx++] = dst_copy;
    *slot = dst_copy;
    return 1;
}

int keel_gc_core_rewrite_fat_handle(KeelGcCoreFatHandle *handle, KeelGcCoreHdr *dst_copy,
                                    KeelGcCoreOldList *old_list, KeelGcCoreWorklist *wl) {
    return keel_gc_core_forward_slot(&handle->base_obj, dst_copy, old_list, wl);
}

KeelGcCoreHdr *keel_gc_core_cheney_next(KeelGcCoreWorklist *wl) {
    if (wl->scan < wl->free_idx) return wl->items[wl->scan++];
    return NULL;
}

int keel_gc_core_mark_slot(KeelGcCoreHdr *obj, KeelGcCoreWorklist *wl) {
    if (obj == NULL || (obj->flags & KEEL_GC_CORE_MARKED)) return 0;
    if (wl->free_idx >= wl->cap) return -1;
    obj->flags |= KEEL_GC_CORE_MARKED;
    wl->items[wl->free_idx++] = obj;
    return 1;
}

KeelGcCoreHdr *keel_gc_core_sweep_step(KeelGcCoreHdr **cursor, KeelGcCoreOldList *old_list,
                                       int *out_advance) {
    KeelGcCoreHdr *cur = *cursor;
    *out_advance = 0;
    if (cur == NULL) return NULL;
    if (cur->flags & KEEL_GC_CORE_MARKED) {
        cur->flags &= (uint8_t)~KEEL_GC_CORE_MARKED;
        *out_advance = 1;
        return NULL;
    }
    *cursor = cur->gc_next;
    old_list->count--;
    old_list->bytes -= cur->obj_size;
    cur->gc_next = NULL;
    return cur;
}

void keel_gc_core_poison_nursery(KeelGcCoreArena *arena, uint8_t poison_byte) {
    for (size_t i = 0; i < arena->cap; i++) arena->base[i] = poison_byte;
    arena->used = 0;
}
