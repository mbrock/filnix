/* Run the five cases from Amd64ProcedureRoundTrip on Linux AMD64.
   The stubs model the helper calls, including their register clobbers. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t roots[3]; };
struct thread { uintptr_t stack_limit, unused; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct result { uintptr_t status, value; };

extern struct result pizlonatedFIP141514_round_trip(
    struct thread *, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t target[] = {0, 0, 37, 28680};
static _Alignas(16) uintptr_t source[] = {0, 0, 0, 95};
static _Alignas(16) uintptr_t aux[2];
static const uintptr_t dst = (uintptr_t)&target[2], src = (uintptr_t)&source[2];
uint32_t filc_current_marking_state;

enum trial { REUSE, BOTH, PAST_END, UNALIGNED, NO_LOWER };
static const char *names[] = {"reuse", "both", "past-end", "unaligned", "no-lower"};
static enum trial test;
static unsigned calls;

/* Write all the scratch registers as clobber_scratch does. The allocator
   then returns its result in rax. */
static void clobber_scratch(void) {
    __asm__ volatile(
        "movl $3, %%eax; movl $3, %%ecx; movl $3, %%edx; movl $3, %%esi; movl $3, %%edi;"
        "movl $3, %%r8d; movl $3, %%r9d; movl $3, %%r10d; movl $3, %%r11d"
        ::: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11");
}

static void check_frame(void) {
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin);
}

static void check_inputs(struct thread *t) {
    assert(t == &thread && (test == BOTH || test == UNALIGNED));
    check_frame();
    const uintptr_t *roots = t->frame->roots;
    assert(roots[0] == dst && roots[1] == src && roots[2] == dst);
    assert(target[3] == 28680 && !aux[1]);
}

uintptr_t filc_object_ensure_aux_ptr_outline(struct thread *t, uintptr_t header) {
    check_inputs(t);
    assert(calls == 0 && header == (uintptr_t)target && !target[1]);
    calls++;
    target[1] = (uintptr_t)aux;
    clobber_scratch();
    return (uintptr_t)aux;
}

void filc_store_barrier_for_lower_slow(struct thread *t, uintptr_t lower) {
    check_inputs(t);
    assert(calls == 1 && lower == src && target[1] == (uintptr_t)aux);
    calls++;
    clobber_scratch();
}

static void check_store(void) {
    assert(calls == (test == BOTH || test == UNALIGNED ? 2 : 0));
    assert(target[2] == 37 && !aux[0]);
    if (test == PAST_END) {
        assert(!target[1] && target[3] == 28680 && !aux[1]);
    } else {
        assert(target[1] == (uintptr_t)aux && target[3] == src + 8);
        assert(aux[1] == (test == NO_LOWER ? 0 : src));
    }
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(test == PAST_END || test == UNALIGNED || test == NO_LOWER);
    assert(address == (test == PAST_END ? dst + 16 : test == UNALIGNED ? dst + 1 : src + 8));
    assert(lower == (test == NO_LOWER ? 0 : dst));
    assert(check->size == 8 && check->align == (test == NO_LOWER ? 1 : 8));
    assert(!check->offset && check->write == (test == PAST_END));
    check_frame();
    check_store();
    printf("%s trapped on %s after %u helper calls\n", names[test],
           test == PAST_END ? "store" : test == UNALIGNED ? "reload" : "dereference", calls);
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 2);
    for (test = REUSE; test <= NO_LOWER && strcmp(names[test], argv[1]); ++test) {}
    assert(test <= NO_LOWER && (uintptr_t)aux < (UINT64_C(1) << 48));
    target[0] = dst + 16;
    source[0] = src + 16;
    if (test == REUSE || test == NO_LOWER) {
        target[1] = (uintptr_t)aux;
        aux[1] = 28672;
    }
    filc_current_marking_state = test != REUSE;
    struct result r = pizlonatedFIP141514_round_trip(
        &thread, 0, dst + (test == PAST_END ? 16 : 8), dst,
        src + 8, test == NO_LOWER ? 0 : src, dst + (test == UNALIGNED ? 1 : 8), dst);
    assert((test == REUSE || test == BOTH) && !r.status && r.value == 95);
    assert(thread.frame == &parent);
    check_store();
    printf("%s returned 95 after %u helper calls\n", names[test], calls);
}
