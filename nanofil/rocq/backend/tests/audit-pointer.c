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

extern uintptr_t pizlonatedFIP1065_clear(
    struct thread *, uintptr_t, uintptr_t, uintptr_t);
extern uintptr_t pizlonatedFIP12769_put(
    struct thread *, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t target[] = {0, 0, 37, 95};
static _Alignas(16) uintptr_t source[4], shadow[2], box[2];
static const uintptr_t src = (uintptr_t)&source[2], dst = (uintptr_t)&target[2];
static uintptr_t expected, lower, argument;
static int alignment, writing, barriers;
static _Alignas(16) uintptr_t target_shadow[2];
int filc_current_marking_state;

/* The caller has supplied both arrays. An allocator call would contradict
   the branch proof. A returning barrier must see the old slot contents. */
_Noreturn void filc_object_ensure_aux_ptr_outline(void) { abort(); }
void filc_store_barrier_for_lower_slow(struct thread *t, uintptr_t root) {
    assert(t == &thread && root == dst && filc_current_marking_state && !barriers);
    assert(t->frame != &parent && t->frame->parent == &parent);
    assert(t->frame->roots[0] == src && t->frame->roots[1] == dst);
    assert(source[3] == src && shadow[1] == src);
    ++barriers;
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t cap,
                                               const struct check *check) {
    assert(alignment && address == expected && cap == lower);
    assert(check->size == 8 && check->align == alignment && !check->offset && check->write == writing);
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin && thread.frame->roots[0] == argument);
    assert(target[2] == 37 && target[3] == 95);
    if (writing)
        assert(!barriers && source[3] == src && shadow[1] == src);
    puts("The reporter received the rejected address and its lower bound.");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

static void indexed(uintptr_t i, uintptr_t value) {
    struct result r = pizlonatedFIP2529_lookup(&thread, 0, dst, dst, i);
    assert(!alignment && !r.status && r.value == value && thread.frame == &parent);
}

static void store(const char *test) {
    writing = 1;
    source[0] = src + 16;
    source[1] = (uintptr_t)shadow;
    source[2] = shadow[0] = 0;
    source[3] = shadow[1] = src;
    target[1] = (uintptr_t)target_shadow;
    lower = argument = src;
    expected = src + 8;
    filc_current_marking_state = strcmp(test, "store") != 0;
    if (!strcmp(test, "store-short")) {
        source[0]--;
        alignment = 8;
    } else if (!strcmp(test, "store-unaligned")) {
        expected = src + 1;
        alignment = 8;
    } else if (!strcmp(test, "store-readonly")) {
        source[1] |= UINT64_C(2) << 48;
        alignment = 8;
    } else if (!strcmp(test, "store-freed")) {
        source[0] = src;
        source[1] |= UINT64_C(4) << 48;
        alignment = 8;
    }
    if (!strcmp(test, "clear")) {
        assert(!pizlonatedFIP1065_clear(&thread, 0, expected, src));
        assert(!barriers && !shadow[1] && !source[3]);
    } else {
        assert(!pizlonatedFIP12769_put(&thread, 0, expected, src, dst + 8, dst));
        assert(!alignment && barriers == filc_current_marking_state);
        assert(shadow[1] == dst && source[3] == dst + 8);
        struct result r = pizlonatedFIP1066_follow(&thread, 0, expected, src);
        assert(!r.status && r.value == 95);
    }
    assert(!source[2] && !shadow[0] && thread.frame == &parent);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    const char *test = argv[1];
    target[0] = dst + 16;
    if (!strncmp(test, "store", 5) || !strcmp(test, "mark") || !strcmp(test, "clear")) {
        store(test);
        return 0;
    }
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
