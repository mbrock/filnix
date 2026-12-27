/* Run the three cases from Amd64PointerCasExamples on Linux AMD64.
   The helper models one stable, already boxed pointer. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t roots[4]; };
struct thread { uintptr_t stack_limit, unused; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct pointer { uintptr_t address, lower; };

extern struct pointer exchange(struct thread *, uintptr_t, uintptr_t, uintptr_t,
                               uintptr_t, uintptr_t, struct pointer);

/* Both bridges forward the two incoming stack arguments while keeping
   the stack aligned. The compiled function returns status in rax and
   the old pair in rdx and rcx. C expects the pair in rax and rdx. */
__asm__(
    ".text\n"
    "exchange:\n"
    "subq $8, %rsp\n"
    "pushq 24(%rsp)\n"
    "pushq 24(%rsp)\n"
    "call pizlonatedFIP141521_exchange\n"
    "addq $24, %rsp\n"
    "testb %al, %al\n"
    "jnz 1f\n"
    "movq %rdx, %rax\n"
    "movq %rcx, %rdx\n"
    "ret\n"
    "1: ud2\n"
    ".globl filc_strong_cas_ptr_with_manual_tracking\n"
    "filc_strong_cas_ptr_with_manual_tracking:\n"
    "subq $8, %rsp\n"
    "testq $15, %rsp\n"
    "jnz 1b\n"
    "pushq 24(%rsp)\n"
    "pushq 24(%rsp)\n"
    "call boxed_exchange\n"
    "addq $24, %rsp\n"
    "movl $3, %ecx; movl $3, %esi; movl $3, %edi\n"
    "movl $3, %r8d; movl $3, %r9d; movl $3, %r10d; movl $3, %r11d\n"
    "ret\n");

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t target[] = {0, 0, 37, 28680};
static _Alignas(16) uintptr_t source[] = {0, 0, 0, 95};
static _Alignas(16) uintptr_t aux[2];
static _Alignas(16) struct pointer box = {28680, 28672};
static const uintptr_t dst = (uintptr_t)&target[2], src = (uintptr_t)&source[2];
static uintptr_t expected;
static unsigned calls;
static int unaligned;

static void check_frame(void) {
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin);
    const uintptr_t *roots = thread.frame->roots;
    assert(roots[0] == dst && !roots[1] && roots[2] == src && !roots[3]);
}

static void check_slot(int replaced) {
    assert(target[2] == 37 && !aux[0]);
    assert(target[1] == (uintptr_t)aux && aux[1] == (uintptr_t)&box + 1);
    assert(target[3] == box.address && box.address == (replaced ? src + 8 : 28680));
    assert(box.lower == (replaced ? src : 28672));
}

struct pointer boxed_exchange(struct thread *t, uintptr_t address, uintptr_t lower,
                              uintptr_t flags, uintptr_t want, uintptr_t want_lower,
                              struct pointer replacement) {
    assert(t == &thread && !unaligned && !calls);
    assert(address == dst + 8 && lower == dst && !flags);
    assert(want == expected && !want_lower);
    assert(replacement.address == src + 8 && replacement.lower == src);
    check_frame();
    check_slot(0);
    calls++;
    struct pointer old = box;
    if (old.address == want) {
        box = replacement;
        target[3] = replacement.address;
    }
    return old;
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(unaligned && !calls && address == dst + 1 && lower == dst);
    assert(check->size == 8 && check->align == 8 && !check->offset && check->write == 1);
    check_frame();
    check_slot(0);
    puts("unaligned trapped before exchange");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 2 && (uintptr_t)aux < (UINT64_C(1) << 48));
    int mismatch = !strcmp(argv[1], "mismatch");
    unaligned = !strcmp(argv[1], "unaligned");
    assert(mismatch || unaligned || !strcmp(argv[1], "match"));
    expected = mismatch ? 28672 : 28680;
    target[0] = dst + 16;
    target[1] = (uintptr_t)aux;
    aux[1] = (uintptr_t)&box + 1;
    source[0] = src + 16;
    struct pointer result = exchange(&thread, 0, dst + (unaligned ? 1 : 8), dst,
                                     expected, 0, (struct pointer){src + 8, src});
    assert(!unaligned && calls == 1 && thread.frame == &parent);
    assert(result.address == 28680 && result.lower == 28672);
    check_slot(!mismatch);
    printf("%s returned the old pair and %s the slot\n",
           argv[1], mismatch ? "preserved" : "replaced");
}
