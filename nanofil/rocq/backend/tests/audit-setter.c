/* Call the typed entry in CAuditCallExamples. A failed store publishes
   both frames, with the original capability in each frame's first slot. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct origin { const struct function { const char *name; } *function; };
struct check {
    uint32_t size;
    uint8_t align, pad, write, unused;
    const struct origin *first, *second;
};
struct frame { struct frame *parent; const struct origin *origin; uintptr_t lower; };
struct thread { uintptr_t stack_limit, unused; struct frame *frame; };
struct result { uintptr_t status, value; };

extern struct result pizlonatedFIP1066_read_after(struct thread *, uintptr_t,
                                                  uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t object[] = {0, 0, 37, 95};
static const uintptr_t base = (uintptr_t)&object[2];
static uintptr_t address, lower;
static int denied;

_Noreturn void filc_optimized_access_check_fail(uintptr_t p, uintptr_t cap,
                                               const struct check *check) {
    assert(denied && p == address && cap == lower);
    assert(object[2] == 37 && object[3] == 95);
    assert(check->size == 8 && check->align == 1 && check->write == 1);
    assert(check->first == check->second);
    assert(!strcmp(check->first->function->name, "set_value"));
    struct frame *setter = thread.frame;
    assert(setter != &parent && setter->lower == lower);
    assert(!strcmp(setter->origin->function->name, "set_value"));
    struct frame *caller = setter->parent;
    assert(caller != &parent && caller->lower == lower);
    assert(!strcmp(caller->origin->function->name, "read_after"));
    assert(caller->parent == &parent);
    puts("A denied store left both words intact and published both frames.");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 2);
    address = lower = base;
    object[0] = base + 16;
    denied = 1;
    if (!strcmp(argv[1], "first")) denied = 0;
    else if (!strcmp(argv[1], "last")) { address += 8; denied = 0; }
    else if (!strcmp(argv[1], "below")) address--;
    else if (!strcmp(argv[1], "across")) address += 9;
    else if (!strcmp(argv[1], "missing")) lower = 0;
    else if (!strcmp(argv[1], "readonly")) object[1] = UINT64_C(2) << 48;
    else abort();
    struct result r = pizlonatedFIP1066_read_after(&thread, 0, address, lower);
    assert(!denied && !r.status && r.value == 1234);
    assert(object[2] == (address == base ? 1234 : 37));
    assert(object[3] == (address == base ? 95 : 1234));
    assert(thread.frame == &parent);
    puts("The caller read 1234 and restored its parent frame.");
}
