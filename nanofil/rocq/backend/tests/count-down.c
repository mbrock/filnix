/* The first cases use the live two-word object and clear poll byte
   from Amd64ProcedureLoopCount. A separate case requests a poll on
   each back edge so the helper can observe every intermediate write. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct frame { struct frame *parent; const void *origin; uintptr_t lower; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct result { uintptr_t status, value; };

extern struct result pizlonatedFIP2529_count_down(struct thread *, uintptr_t,
                                                  uintptr_t, uintptr_t, uintptr_t);

/* The loop tests for zero after subtracting one. Only the proof covers
   the zero-input case, which would take 2^64 visits on the CPU. */
static const struct sample {
    const char *name;
    unsigned count;
    int offset;
    enum { CLEAR, OBSERVE, READ_ONLY, PROTECT, FREE } mode;
} samples[] = {
    {"once", 1, 0, CLEAR}, {"three", 3, 0, CLEAR}, {"many", 4097, 0, CLEAR},
    {"poll", 7, 0, OBSERVE}, {"unaligned", 3, 1, CLEAR}, {"edge", 3, 8, CLEAR},
    {"below", 3, -1, CLEAR}, {"above", 3, 9, CLEAR}, {"readonly", 3, 0, READ_ONLY},
    {"protect", 3, 0, PROTECT}, {"free", 3, 0, FREE}
};

static struct frame parent;
static struct thread thread = {2048, 0, &parent};
static _Alignas(16) uintptr_t object[] = {0, 0, 37, 95, 0xabcdef};
static const uintptr_t base = (uintptr_t)&object[2];
static const uintptr_t readonly_flag = UINT64_C(2) << 48;
static const uintptr_t free_flag = UINT64_C(4) << 48;
static unsigned char snapshot[sizeof object];
static const struct sample *sample;
static unsigned polls;
static int denied;

static void check_frame(void) {
    assert(thread.frame != &parent && thread.frame->parent == &parent);
    assert(thread.frame->origin && thread.frame->lower == base);
}

static void check_word(uintptr_t word) {
    unsigned char expected[sizeof object];
    memcpy(expected, snapshot, sizeof expected);
    memcpy(expected + 16 + sample->offset, &word, sizeof word);
    assert(!memcmp(object, expected, sizeof object));
}

void filc_pollcheck_slow(struct thread *t, const void *origin) {
    assert(t == &thread && origin && thread.poll && !denied);
    assert(polls < sample->count - 1);
    check_frame();
    check_word(sample->count - polls);
    polls++;
    if (sample->mode == PROTECT || sample->mode == FREE) {
        /* The next visit must recheck the header before writing. */
        if (sample->mode == FREE) {
            object[0] = base;
            object[1] = free_flag;
        } else {
            object[1] = readonly_flag;
        }
        denied = 1;
        memcpy(snapshot, object, sizeof snapshot);
    }
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(denied && polls == (sample->mode == PROTECT || sample->mode == FREE));
    assert(address == base + sample->offset && lower == base);
    assert(check->size == 8 && check->align == 1 && !check->offset && check->write == 1);
    check_frame();
    assert(!memcmp(object, snapshot, sizeof object));
    printf("%s trapped before write %u\n", sample->name, polls + 1);
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    for (size_t i = 0; i < sizeof samples / sizeof samples[0]; i++)
        if (!strcmp(argv[1], samples[i].name)) sample = &samples[i];
    if (!sample || !sample->count) return 2;
    denied = sample->offset < 0 || sample->offset > 8 || sample->mode == READ_ONLY;
    object[0] = base + 16;
    object[1] = sample->mode == READ_ONLY ? readonly_flag : 0;
    memcpy(snapshot, object, sizeof object);
    thread.poll = sample->mode == OBSERVE || sample->mode == PROTECT || sample->mode == FREE ? 2 : 0;
    struct result r = pizlonatedFIP2529_count_down(&thread, 0, base + sample->offset,
                                                   base, sample->count);
    assert(!denied && !r.status && r.value == 1);
    assert(polls == (sample->mode == OBSERVE ? sample->count - 1 : 0));
    assert(thread.frame == &parent && thread.stack_limit == 2048);
    check_word(1);
    printf("%s returned 1 and stored 1 after %u polls\n", sample->name, polls);
}
