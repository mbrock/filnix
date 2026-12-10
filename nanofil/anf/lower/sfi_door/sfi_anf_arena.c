/* GIMSO-hardened native SFI arena and runtime helpers for the Fil-C
 * SFI entry door (Stage 4).
 *
 * Compiled with native clang against libyolocimpl.so (never touching
 * Fil-C's FUGC heap). Hardened against adversarial/buggy SFI code:
 *   1. Full 8 GiB + 8 KiB virtual reservation (PROT_NONE) with only
 *      [0, slab_bytes) made RW; verified < 2^48 to satisfy AnfSfi.cfg_wf.
 *   2. anf_oom() executes __builtin_trap() (SIGILL), never alloca.
 *   3. All pointer range checks use uintptr_t and check 4-byte alignment
 *      (avoiding C relational-pointer UB).
 *   4. evacuate_word / anf_minor_gc reject arity == 0, arity > ANF_MAX_ARITY,
 *      out-of-nursery indices, and forged ANF_FWD_HDR targets.
 *   5. anf_native_enter and anf_lower_pool validate their pointer arguments
 *      against the admitted module's verified .bss / .rodata bounds. */
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <sys/mman.h>
#include "../../anf_arena.h"

#define SFI_ARENA_RESERVE_BYTES ((1ULL << 33) + 8192ULL)
#define SFI_MAX_ADDR_48         (1ULL << 48)
#define SFI_MAX_ROOT_BYTES      (1ULL << 20)

/* Compile-time ABI checks matching SfiEmit.v hardcoded offsets. */
_Static_assert(sizeof(struct anf_state) == 64, "anf_state size must be 64");
_Static_assert(offsetof(struct anf_state, young_idx) == 0, "young_idx offset must be 0");
_Static_assert(offsetof(struct anf_state, nursery_end) == 12, "nursery_end offset must be 12");
_Static_assert(offsetof(struct anf_state, root_sp) == 20, "root_sp offset must be 20");

static _Thread_local uint32_t *sfi_cur_arena = NULL;
static _Thread_local struct anf_state *sfi_cur_st = NULL;
static _Thread_local uintptr_t sfi_cur_stack_limit = 0;
static _Thread_local uintptr_t sfi_cur_bss_stack_slot = 0;
static _Thread_local uintptr_t sfi_cur_bss_roots_slot = 0;
static _Thread_local const uint32_t *sfi_cur_pool_ptr = NULL;
static _Thread_local uint32_t sfi_cur_pool_words = 0;

__attribute__((noinline, noreturn)) void anf_oom(void)
{
    __builtin_trap();
}

void sfi_rt_set_thread_context(uint32_t *arena, struct anf_state *st, uintptr_t stack_limit,
                               uintptr_t bss_stack_slot, uintptr_t bss_roots_slot,
                               const uint32_t *pool_ptr, uint32_t pool_words)
{
    sfi_cur_arena = arena;
    sfi_cur_st = st;
    sfi_cur_stack_limit = stack_limit;
    sfi_cur_bss_stack_slot = bss_stack_slot;
    sfi_cur_bss_roots_slot = bss_roots_slot;
    sfi_cur_pool_ptr = pool_ptr;
    sfi_cur_pool_words = pool_words;
}

const struct anf_state *sfi_rt_cur_state_for_arena(const uint32_t *arena)
{
    if (!sfi_cur_st || arena != sfi_cur_arena)
        anf_oom();
    return sfi_cur_st;
}

uint32_t sfi_rt_cur_slab_words(void)
{
    if (!sfi_cur_st)
        anf_oom();
    return sfi_cur_st->nursery_end;
}

struct anf_state *sfi_rt_state_of(const uint32_t *arena, const uint32_t *rp)
{
    struct anf_state *st = sfi_cur_st;
    if (!st || arena != sfi_cur_arena)
        anf_oom();
    uintptr_t base = (uintptr_t)anf_roots(st);
    uintptr_t end = base + (uintptr_t)st->root_cap * sizeof(uint32_t);
    uintptr_t addr = (uintptr_t)rp;
    if (addr < base || addr > end || ((addr - base) & 3U) != 0U)
        anf_oom();
    return st;
}

void sfi_rt_check_arena_span(const struct anf_state *st, uint32_t idx, uint32_t words)
{
    if (!st || idx >= st->nursery_end || words > st->nursery_end - idx)
        anf_oom();
}

void sfi_rt_check_rp_collect(const struct anf_state *st, const uint32_t *rp)
{
    if (!st || st->root_cap == 0U)
        anf_oom();
    uintptr_t base = (uintptr_t)anf_roots((struct anf_state *)st);
    uintptr_t end = base + (uintptr_t)st->root_cap * sizeof(uint32_t);
    uintptr_t addr = (uintptr_t)rp;
    if (addr < base || addr >= end || ((addr - base) & 3U) != 0U)
        anf_oom();
    uint32_t y = rp[0];
    if (y < st->nursery_base || y > st->nursery_end)
        anf_oom();
}

int sfi_arena_init(uint32_t **arena_out, struct anf_state **st_out,
                   uint32_t slab_words, uint32_t nursery_words, uint32_t root_cap)
{
    if (!arena_out || !st_out || nursery_words < 16U || root_cap < 16U ||
        slab_words <= nursery_words + 1U || slab_words > ANF_MAX_SLAB_WORDS)
        return -1;
    uint64_t slab_bytes = ((uint64_t)slab_words * 4ULL) + ((uint64_t)ANF_GUARD_WORDS * 4ULL);
    slab_bytes = (slab_bytes + 4095ULL) & ~4095ULL;
    if (slab_bytes > (1ULL << 33) + 4096ULL)
        return -1;
    uint64_t state_bytes = sizeof(struct anf_state) + ((uint64_t)root_cap * 4ULL);
    state_bytes = (state_bytes + 4095ULL) & ~4095ULL;

    /* Reserve the entire 8 GiB + 8 KiB virtual span as PROT_NONE so no
     * Fil-C heap mapping can ever fall inside the SFI arena window. */
    void *ap = mmap(NULL, (size_t)SFI_ARENA_RESERVE_BYTES, PROT_NONE,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (ap == MAP_FAILED)
        return -1;
    if ((uintptr_t)ap == 0 || (uintptr_t)ap + SFI_ARENA_RESERVE_BYTES >= SFI_MAX_ADDR_48) {
        munmap(ap, (size_t)SFI_ARENA_RESERVE_BYTES);
        return -1;
    }
    if (mprotect(ap, (size_t)slab_bytes, PROT_READ | PROT_WRITE) != 0) {
        munmap(ap, (size_t)SFI_ARENA_RESERVE_BYTES);
        return -1;
    }

    /* Map state + shadow roots with a trailing PROT_NONE guard page. */
    void *sp = mmap(NULL, (size_t)(state_bytes + 4096ULL), PROT_NONE,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (sp == MAP_FAILED) {
        munmap(ap, (size_t)SFI_ARENA_RESERVE_BYTES);
        return -1;
    }
    if ((uintptr_t)sp == 0 ||
        (uintptr_t)sp + state_bytes + SFI_MAX_ROOT_BYTES >= SFI_MAX_ADDR_48) {
        munmap(sp, (size_t)(state_bytes + 4096ULL));
        munmap(ap, (size_t)SFI_ARENA_RESERVE_BYTES);
        return -1;
    }
    if (mprotect(sp, (size_t)state_bytes, PROT_READ | PROT_WRITE) != 0) {
        munmap(sp, (size_t)(state_bytes + 4096ULL));
        munmap(ap, (size_t)SFI_ARENA_RESERVE_BYTES);
        return -1;
    }

    struct anf_state *st = (struct anf_state *)sp;
    uint32_t nb = slab_words - nursery_words;
    st->young_idx = nb;
    st->major_idx = 1U;
    st->nursery_base = nb;
    st->nursery_end = slab_words;
    st->major_limit = nb;
    st->root_sp = 0U;
    st->root_cap = root_cap;
    st->major_hwm = 1U;
    st->slab_bytes = slab_bytes;
    st->state_bytes = state_bytes;
    st->gc_count = 0ULL;
    st->promoted_words = 0ULL;
    *arena_out = (uint32_t *)ap;
    *st_out = st;
    return 0;
}

int sfi_arena_rewind(uint32_t *arena, struct anf_state *st, uint32_t mark,
                     uint32_t madvise_threshold_words)
{
    if (mark < 1U || mark > st->major_idx)
        return -1;
    st->young_idx = st->nursery_base;
    st->major_idx = mark;
    st->root_sp = 0U;
    if (st->major_hwm > mark && st->major_hwm - mark > madvise_threshold_words) {
        size_t lo = ((size_t)mark * 4ULL + 4095ULL) & ~(size_t)4095U;
        size_t hi = ((size_t)st->major_hwm * 4ULL + 4095ULL) & ~(size_t)4095U;
        size_t major_page_limit = ((size_t)st->nursery_base * 4ULL) & ~(size_t)4095U;
        if (hi > major_page_limit)
            hi = major_page_limit;
        if (hi > lo && madvise((uint8_t *)arena + lo, hi - lo, MADV_DONTNEED) != 0)
            return -1;
        st->major_hwm = mark;
    }
    return 0;
}

int sfi_arena_destroy(uint32_t *arena, struct anf_state *st)
{
    int r1 = arena ? munmap(arena, (size_t)SFI_ARENA_RESERVE_BYTES) : 0;
    int r2 = st ? munmap(st, (size_t)(st->state_bytes + 4096ULL)) : 0;
    return (r1 != 0 || r2 != 0) ? -1 : 0;
}

static uint32_t evacuate_word(uint32_t *arena, struct anf_state *st, uint32_t w)
{
    if (w & 1U)
        return w;
    uint32_t idx = w >> 1;
    if (idx < st->nursery_base)
        return w;
    if (idx >= st->nursery_end)
        anf_oom();
    uint32_t hdr = arena[idx];
    if (hdr == ANF_FWD_HDR) {
        if (idx + 1U >= st->nursery_end)
            anf_oom();
        uint32_t fwd = arena[idx + 1U];
        if (fwd < 1U || fwd >= st->major_idx)
            anf_oom();
        return fwd << 1;
    }
    uint32_t arity = hdr >> 10;
    if (arity == 0U || arity > ANF_MAX_ARITY)
        anf_oom();
    uint32_t len = arity + 1U;
    if (len > st->nursery_end - idx)
        anf_oom();
    if (len > st->major_limit - st->major_idx)
        anf_oom();
    uint32_t dst = st->major_idx;
    st->major_idx = dst + len;
    arena[dst] = hdr;
    for (uint32_t i = 1U; i <= arity; i++)
        arena[dst + i] = arena[idx + i];
    arena[idx] = ANF_FWD_HDR;
    arena[idx + 1U] = dst;
    return dst << 1;
}

void anf_minor_gc(uint32_t *arena, uint32_t *roots, struct anf_state *st)
{
    if (st->root_sp > st->root_cap)
        anf_oom();
    uint32_t start = st->major_idx;
    uint32_t scan = start;
    for (uint32_t r = 0U; r < st->root_sp; r++)
        roots[r] = evacuate_word(arena, st, roots[r]);
    while (scan < st->major_idx) {
        uint32_t hdr = arena[scan];
        uint32_t arity = hdr >> 10;
        if (arity == 0U || arity > ANF_MAX_ARITY || arity + 1U > st->major_idx - scan)
            anf_oom();
        if (ANF_HDR_ST(hdr) == ANF_ST_SCAN) {
            for (uint32_t i = 1U; i <= arity; i++)
                arena[scan + i] = evacuate_word(arena, st, arena[scan + i]);
        }
        scan += arity + 1U;
    }
    if (st->major_idx > st->major_hwm)
        st->major_hwm = st->major_idx;
    st->promoted_words += (uint64_t)(st->major_idx - start);
    st->gc_count += 1ULL;
    st->young_idx = st->nursery_base;
}

static uint32_t reserve_scratch(uint32_t *arena, struct anf_state *st,
                                uint32_t words, int *in_major)
{
    if (words < 2U || words > ANF_MAX_ARITY + 2U)
        anf_oom();
    if (words <= st->nursery_end - st->young_idx) {
        *in_major = 0;
        return st->young_idx;
    }
    anf_minor_gc(arena, anf_roots(st), st);
    if (words <= st->nursery_end - st->nursery_base) {
        *in_major = 0;
        return st->young_idx;
    }
    if (words > st->major_limit - st->major_idx)
        anf_oom();
    *in_major = 1;
    return st->major_idx;
}

static void commit_scratch(struct anf_state *st, int in_major, uint32_t used)
{
    if (in_major) {
        st->major_idx += used;
        if (st->major_idx > st->major_hwm)
            st->major_hwm = st->major_idx;
    } else {
        st->young_idx += used;
    }
}

uint32_t anf_alloc_words(uint32_t *arena, struct anf_state *st, uint32_t words)
{
    if (words < 2U || words - 1U > ANF_MAX_ARITY)
        anf_oom();
    int in_major = 0;
    uint32_t dst = reserve_scratch(arena, st, words, &in_major);
    commit_scratch(st, in_major, words);
    return dst;
}

void anf_root_push(struct anf_state *st, uint32_t w)
{
    if (st->root_sp >= st->root_cap)
        anf_oom();
    anf_roots(st)[st->root_sp++] = w;
}

uint32_t anf_root_pop(struct anf_state *st)
{
    if (st->root_sp == 0U)
        anf_oom();
    return anf_roots(st)[--st->root_sp];
}

uint32_t anf_bytes_from_buf(uint32_t *arena, struct anf_state *st,
                            const uint8_t *buf, uint32_t len)
{
    if (len > (ANF_MAX_ARITY - 1U) * 4U)
        anf_oom();
    uint32_t data_words = (len + 3U) >> 2;
    uint32_t arity = 1U + data_words;
    uint32_t idx = anf_alloc_words(arena, st, 1U + arity);
    arena[idx] = ANF_HDR(arity, ANF_ST_BYTES, 0U);
    arena[idx + 1U] = len;
    if (data_words > 0U)
        arena[idx + 1U + data_words] = 0U;
    uint8_t *dst = (uint8_t *)(arena + idx + 2U);
    for (uint32_t i = 0U; i < len; i++)
        dst[i] = buf[i];
    return ANF_BOX(idx);
}

/* Entry hook called by SFI C entry stubs (anf_main, anf_applyN).
 * Validates that both limit pointers match the module's verified .bss
 * slots (when registered) and are non-null and 8-byte aligned. */
void anf_native_enter(uint32_t *arena, struct anf_state *st,
                      uintptr_t *stack_lim_out, uintptr_t *roots_lim_out)
{
    if (!st || arena != sfi_cur_arena || st != sfi_cur_st || !sfi_cur_stack_limit)
        anf_oom();
    if (!stack_lim_out || !roots_lim_out ||
        ((uintptr_t)stack_lim_out & 7U) != 0U || ((uintptr_t)roots_lim_out & 7U) != 0U)
        anf_oom();
    if (sfi_cur_bss_stack_slot && (uintptr_t)stack_lim_out != sfi_cur_bss_stack_slot)
        anf_oom();
    if (sfi_cur_bss_roots_slot && (uintptr_t)roots_lim_out != sfi_cur_bss_roots_slot)
        anf_oom();
    *stack_lim_out = sfi_cur_stack_limit;
    *roots_lim_out = (uintptr_t)(anf_roots(st) + st->root_cap);
}

/* Allowlisted nursery slow-path helper callable from inside SFI code. */
void anf_lower_reserve(uint32_t *arena, uint32_t *rp, uint32_t words)
{
    struct anf_state *st = sfi_rt_state_of(arena, rp);
    sfi_rt_check_rp_collect(st, rp);
    st->root_sp = (uint32_t)(rp - anf_roots(st));
    st->young_idx = rp[0];
    anf_minor_gc(arena, anf_roots(st), st);
    if (words > st->nursery_end - st->young_idx)
        anf_oom();
    rp[0] = st->young_idx;
}

/* Constant-pool initializer called only by anf_main. Validates that
 * pool points to the admitted module's verified .rodata anf_pool and
 * that pool[0] does not exceed the verified .rodata pool word count. */
void anf_lower_pool(uint32_t *arena, struct anf_state *st, const uint32_t *pool)
{
    if (!st || arena != sfi_cur_arena || st != sfi_cur_st || !pool)
        anf_oom();
    if (sfi_cur_pool_ptr && pool != sfi_cur_pool_ptr)
        anf_oom();
    uint32_t n = pool[0];
    if (sfi_cur_pool_ptr && n > sfi_cur_pool_words)
        anf_oom();
    if (st->major_idx != 1U || n > st->major_limit - 1U)
        anf_oom();
    for (uint32_t i = 0U; i < n; i++)
        arena[1U + i] = pool[1U + i];
    st->major_idx = 1U + n;
    if (st->major_idx > st->major_hwm)
        st->major_hwm = st->major_idx;
}
