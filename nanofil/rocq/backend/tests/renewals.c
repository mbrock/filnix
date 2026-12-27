/* Each write needs a fresh permission check, even though earlier reads
   proved that its address lies inside the object. A bad renewal can
   also write to the source of the proof instead of the current pointer. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t lower; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct result { uintptr_t status, value; };

extern struct result pizlonatedFIP1066_write_field(struct thread *, uintptr_t, uintptr_t, uintptr_t);
extern struct result pizlonatedFIP1066_write_middle(struct thread *, uintptr_t, uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {2048, 0, &parent};
static _Alignas(16) uintptr_t object[] = {0, 0, UINT64_C(0x706050403020100), 37, 95, 0xabcdef};
static const uintptr_t base = (uintptr_t)&object[2];
static uintptr_t expected[sizeof object / sizeof *object];
static int middle, readonly, short_read;

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(readonly || short_read);
    assert(lower == base && check->align == 1 && !check->offset);
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin && thread.frame->lower == base);
    if (short_read) {
        assert(address == base + (middle ? 16 : 0));
        assert(!check->write && check->size == 8);
    } else {
        assert(address == base + (middle ? 8 : 3));
        assert(check->write && check->size == (middle ? 8 : 1));
    }
    assert(!memcmp(object, expected, sizeof object));
    printf("denied %s %s at offset %lu\n", middle ? "middle" : "field",
           check->write ? "write" : "read", (unsigned long)(address - base));
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 3);
    middle = !strcmp(argv[1], "middle");
    readonly = !strcmp(argv[2], "readonly");
    short_read = !strcmp(argv[2], "short");
    assert(middle || !strcmp(argv[1], "field"));
    assert(readonly || short_read || !strcmp(argv[2], "live"));
    object[0] = base + (middle ? 24 : 8) - short_read;
    object[1] = readonly ? UINT64_C(2) << 48 : 0;
    memcpy(expected, object, sizeof expected);
    struct result r = (middle ? pizlonatedFIP1066_write_middle : pizlonatedFIP1066_write_field)
        (&thread, 0, base, base);
    assert(!readonly && !short_read && !r.status && thread.frame == &parent);
    assert(r.value == expected[middle ? 4 : 2]);
    if (middle) expected[3] = expected[2];
    else ((unsigned char *)&expected[2])[3] = 98;
    assert(!memcmp(object, expected, sizeof object));
    printf("updated %s and preserved adjacent bytes\n", argv[1]);
}
