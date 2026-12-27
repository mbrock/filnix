/* The overflow tests use an array inside the function's frame.
   The ordinary return must restore the thread's frame link. The
   failure path must install the new frame before reporting it. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct result { uintptr_t status, value; };
extern struct result pizlonatedFIP2_bounds(struct thread *, uintptr_t);
extern struct result pizlonatedFIP2_mixed(struct thread *, uintptr_t);
extern struct result pizlonatedFIP2_products(struct thread *, uintptr_t);
extern struct result pizlonatedFIP2_fixed(struct thread *, uintptr_t);
extern struct result pizlonatedFIP2_effects(struct thread *, uintptr_t);
extern struct result pizlonatedFIP135_reachable(struct thread *, uintptr_t, int);

static struct frame parent;
static struct thread thread = {0, 0, &parent};
static int expect_error;

_Noreturn void filc_error(const char *message, const void *origin) {
    assert(expect_error && !strcmp(message, "llvm unreachable instruction"));
    assert(origin && thread.frame != &parent && thread.frame->origin);
    assert(thread.frame->parent == &parent);
    puts("The error handler received the active frame and origin.");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }
_Noreturn void filc_optimized_access_check_fail(void) { abort(); }
_Noreturn void filc_optimized_stack_access_check_fail(void) { abort(); }

static void check(struct result r, uintptr_t expected) {
    assert(r.status == 0 && r.value == expected && thread.frame == &parent);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    if (!strcmp(argv[1], "error")) {
        expect_error = 1;
        pizlonatedFIP135_reachable(&thread, 0, 0);
        abort();
    }
    assert(!strcmp(argv[1], "return"));
    check(pizlonatedFIP2_bounds(&thread, 0), 1);
    check(pizlonatedFIP2_mixed(&thread, 0), 1);
    check(pizlonatedFIP2_products(&thread, 0), 1);
    check(pizlonatedFIP2_fixed(&thread, 0), 1);
    check(pizlonatedFIP2_effects(&thread, 0), 1);
    check(pizlonatedFIP135_reachable(&thread, 0, 1), 42);
    puts("All six typed entries restored the original frame.");
}
