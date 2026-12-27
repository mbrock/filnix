/* Call the audited C functions at their typed Fil-C entries. Put the
   pointer in the second slot so that an incorrect shadow index would
   select a different capability. A valid primary address alone must
   never be enough to read through that pointer. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t roots[2]; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct result { uintptr_t status, value; };
extern struct result pizlonatedFIP1066_follow(
    struct thread *, uintptr_t, uintptr_t, uintptr_t);
extern struct result pizlonatedFIP2529_lookup(
    struct thread *, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t target[] = {0, 0, 37, 95};
static _Alignas(16) uintptr_t source[4], shadow[2], box[2];
static const uintptr_t src = (uintptr_t)&source[2], dst = (uintptr_t)&target[2];
static uintptr_t expected, lower, argument;
static int alignment;

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t cap,
                                               const struct check *check) {
    assert(alignment && address == expected && cap == lower);
    assert(check->size == 8 && check->align == alignment && !check->offset && !check->write);
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin && thread.frame->roots[0] == argument);
    assert(target[2] == 37 && target[3] == 95);
    puts("The reporter received the rejected address and its lower bound.");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

static void indexed(uintptr_t i, uintptr_t value) {
    struct result r = pizlonatedFIP2529_lookup(&thread, 0, dst, dst, i);
    assert(!alignment && !r.status && r.value == value && thread.frame == &parent);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    const char *test = argv[1];
    target[0] = dst + 16;
    if (!strcmp(test, "lookup")) {
        indexed(0, 37);
        indexed(1, 95);
        indexed(UINT64_C(1) << 61, 37);
        indexed((UINT64_C(1) << 61) + 1, 95);
        return 0;
    }
    if (!strcmp(test, "past") || !strcmp(test, "before")) {
        uintptr_t i = !strcmp(test, "past") ? 2 : UINTPTR_MAX;
        alignment = 1;
        argument = lower = dst;
        expected = dst + 8 * i;
        indexed(i, 0);
        abort();
    }
    argument = src;
    uintptr_t slot = src + 8;
    source[0] = src + 16;
    source[1] = (uintptr_t)shadow | (UINT64_C(2) << 48);
    source[2] = dst;
    source[3] = dst + 8;
    shadow[0] = src;
    shadow[1] = dst;
    box[1] = dst;
    alignment = 1;
    lower = dst;
    if (!strcmp(test, "direct")) {
        alignment = 0;
    } else if (!strcmp(test, "boxed")) {
        shadow[1] = (uintptr_t)box | 1;
        alignment = 0;
    } else if (!strcmp(test, "missing")) {
        source[1] = 0;
        lower = 0;
    } else if (!strcmp(test, "empty")) {
        shadow[1] = lower = 0;
    } else if (!strcmp(test, "other")) {
        source[3] = src;
    } else if (!strcmp(test, "short")) {
        source[0]--;
        alignment = 8;
        lower = src;
    } else if (!strcmp(test, "unaligned")) {
        slot = src + 1;
        alignment = 8;
        lower = src;
    } else if (!strcmp(test, "freed")) {
        target[0] = dst;
        target[1] = UINT64_C(4) << 48;
    } else {
        assert(!strcmp(test, "wrap"));
        source[3] = UINTPTR_MAX;
    }
    expected = alignment == 8 ? slot : source[3];
    struct result r = pizlonatedFIP1066_follow(&thread, 0, slot, src);
    assert(!alignment && !r.status && r.value == 95 && thread.frame == &parent);
    puts("The second pointer slot led to the second word of the target.");
}
