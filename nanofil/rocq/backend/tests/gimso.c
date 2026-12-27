/* Run the memory cases from Amd64ProcedureExamples with a real object.
   The printed addresses use the proof's base of 8192. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The stubs need only the fields read or written by read_back. */
struct function {
    const char *name;
    uintptr_t reserved;
    uint32_t roots;
    uint8_t pad[13], can_catch;
};
struct origin { const struct function *function; };
struct check {
    uint32_t size;
    uint8_t align, pad, write, unused;
    const struct origin *first, *second;
    uintptr_t reserved;
};
struct frame { struct frame *parent; const struct origin *origin; uintptr_t lower; };
struct thread { uintptr_t stack_limit, unused; struct frame *frame; };
struct result { uintptr_t status, value; };

extern struct result pizlonatedFIP1066_read_back(struct thread *, uintptr_t,
                                                 uintptr_t, uintptr_t);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static _Alignas(16) uintptr_t object[] = {0, 0, 37, 95};
static const uintptr_t base = (uintptr_t)&object[2];
static unsigned input, expected;

static void check_origin(const struct origin *o, int can_catch) {
    assert(!strcmp(o->function->name, "read_back"));
    assert(o->function->roots == 2 && o->function->can_catch == can_catch);
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(expected && address == base + expected - 8192 && lower == base);
    assert(check->size == 8 && check->align == 1 && !check->write);
    assert(check->first == check->second && !check->reserved);
    check_origin(check->first, 0);
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->lower == base);
    check_origin(thread.frame->origin, 1);
    printf("p=%u failed at %u, lower=8192, read 8, align 1, frame published\n",
           input, expected);
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    assert(argc == 2);
    input = strtoul(argv[1], NULL, 10);
    assert(input == 8192 || input == 8184 || input == 8200);
    expected = input == 8184 ? 8184 : input == 8200 ? 8208 : 0;
    object[0] = base + 16;  /* The header holds the exclusive upper bound. */
    struct result r = pizlonatedFIP1066_read_back(&thread, 0, base + input - 8192, base);
    assert(!expected && !r.status && r.value == 37);
    assert(thread.frame == &parent);
    puts("p=8192 returned 37, caller frame unchanged");
}
