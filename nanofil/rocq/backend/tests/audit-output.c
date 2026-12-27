/* The typed entry of mk takes a hidden pointer for its struct result.
   A short output object must trap before the first field that does
   not fit. The caller can still see the earlier complete stores. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t lower; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
extern uintptr_t pizlonatedFIP2528_mk(struct thread *, uintptr_t, uintptr_t,
                                       uintptr_t, long);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t object[] = {0, 0, 101, 102, 103, 104};
static const uintptr_t base = (uintptr_t)&object[2];
static uintptr_t expected[sizeof object / sizeof *object];
static unsigned writes;

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(writes < 3 && lower == base && address == base + 8 * writes);
    assert(check->size == 8 && check->align == 1 && !check->offset && check->write == 1);
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin && thread.frame->lower == base);
    assert(!memcmp(object, expected, sizeof object));
    printf("mk trapped before field %u\n", writes + 1);
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 2);
    int readonly = !strcmp(argv[1], "readonly");
    unsigned extent = readonly ? 24 : strtoul(argv[1], NULL, 10);
    assert(extent == 7 || extent == 15 || extent == 23 || extent == 24);
    object[0] = base + extent;
    object[1] = readonly ? UINT64_C(2) << 48 : 0;
    writes = readonly ? 0 : extent / 8;
    memcpy(expected, object, sizeof expected);
    for (unsigned i = 0; i < writes; i++) expected[2 + i] = 37 + i;
    uintptr_t status = pizlonatedFIP2528_mk(&thread, 0, base, base, 37);
    assert(writes == 3 && status == 0 && thread.frame == &parent);
    assert(!memcmp(object, expected, sizeof object));
    puts("mk stored 37, 38 and 39 in the caller's result object");
}
