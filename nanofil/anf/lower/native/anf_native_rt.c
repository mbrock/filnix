/* Native Linux x86-64 runtime shim for benchmarking AnfNative.v's SFI
 * assembly without modifying anf_arena.c, anf_lower_rt.c, anf_prims.c,
 * or driver.c. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stddef.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include "../../anf_arena.h"

struct anf_state *anf_cur_state = NULL;

void anf_native_enter(uint32_t *arena, struct anf_state *st,
                      void **stack_lim_out, void **roots_lim_out)
{
    (void)arena;
    anf_cur_state = st;
    if (roots_lim_out)
        *roots_lim_out = (void *)(anf_roots(st) + st->root_cap);
    if (stack_lim_out && !*stack_lim_out) {
        volatile char anchor = 0;
        uintptr_t sp = (uintptr_t)&anchor;
        struct rlimit rl;
        uint64_t lim = 8ULL * 1024ULL * 1024ULL;
        if (getrlimit(RLIMIT_STACK, &rl) == 0) {
            if (rl.rlim_cur == RLIM_INFINITY || rl.rlim_cur > (1ULL << 30))
                lim = 1ULL << 30;
            else
                lim = (uint64_t)rl.rlim_cur;
        }
        uint64_t margin = 64ULL * 1024ULL;
        uint64_t budget = lim > margin ? lim - margin : 0ULL;
        *stack_lim_out = (void *)(sp > budget ? sp - budget : 0ULL);
    }
}

void *zgetlower(const void *p)
{
    (void)p;
    return anf_cur_state;
}

void *zsys_mmap(void *addr, size_t len, int prot, int flags, int fd, long off)
{
    return mmap(addr, len, prot, flags, fd, (off_t)off);
}

int zsys_munmap(void *addr, size_t len)
{
    return munmap(addr, len);
}

int zsys_madvise(void *addr, size_t len, int advice)
{
    return madvise(addr, len, advice);
}
