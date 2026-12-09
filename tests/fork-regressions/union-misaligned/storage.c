/* A record that places a pointer-bearing union at a misaligned offset (the
 * shape of struct v4l2_ext_control) stores that union's words as bytes. Its
 * integer members still round-trip through copies and zero initializers, an
 * aligned union word in the same record keeps its capability, and an instance
 * whose union happens to be word-aligned at run time behaves like any packed
 * pointer. */
#include <stdfil.h>
#include <stdlib.h>
#include <string.h>
#include "utils.h"

struct control {
    unsigned id;
    unsigned size;
    unsigned reserved[1];
    union {
        int value;
        long long value64;
        char *string;
        void *ptr;
    } __attribute__((packed));
} __attribute__((packed));

struct both {
    long tag;
    union { void *pointer; long bits; } aligned;
    int pad;
    union { void *pointer; long bits; } misaligned;
    int tail;
} __attribute__((packed));

static struct control zero_global;

__attribute__((noinline)) static void copy_control(struct control *to, const struct control *from)
{
    *to = *from;
}

__attribute__((noinline)) static void copy_both(struct both *to, const struct both *from)
{
    *to = *from;
}

/* Passing a record by value copies it by its LLVM type (byval), and so would
 * any transform that splits a local copy by type. The words at byte 12 must be
 * bytes: a pointer-typed word there would fail an alignment check although the
 * union holds an integer. local_round_trip inlines into main at -O2 and copies
 * through non-escaping locals, including a by-value call that is inlined. */
union __attribute__((packed)) weak { void *pointer; long bits; };
struct holder { char prefix; union weak weak; };

__attribute__((noinline)) static long long take_control(struct control control)
{
    return control.value64;
}

__attribute__((noinline)) static long take_holder(struct holder holder)
{
    return holder.weak.bits;
}

static inline struct control with_value64(struct control control, long long value)
{
    control.value64 = value;
    return control;
}

static long long local_round_trip(const struct control *from, struct control *to)
{
    struct control local = *from;
    local.id++;
    struct control changed = with_value64(local, local.value64 + 1);
    *to = changed;
    return changed.value64;
}

int main(void)
{
    _Static_assert(sizeof(struct control) == 20, "v4l2_ext_control layout");
    _Static_assert(sizeof(struct both) == 32, "aligned and misaligned words");

    struct control *control = opaque(malloc(sizeof(struct control)));
    control->id = 1;
    control->value64 = 0x123456789abcdefLL;
    struct control copy;
    copy_control(&copy, control);
    ZASSERT(copy.id == 1 && copy.value64 == 0x123456789abcdefLL);
    copy.value = -5;
    ZASSERT(copy.value == -5);

    struct control *split = opaque(malloc(sizeof(struct control)));
    ZASSERT(local_round_trip(control, split) == 0x123456789abcdf0LL);
    ZASSERT(split->id == 2 && split->value64 == 0x123456789abcdf0LL);
    ZASSERT(take_control(*split) == 0x123456789abcdf0LL);
    struct holder *holder = opaque(malloc(sizeof(struct holder)));
    holder->weak.bits = 77;
    ZASSERT(take_holder(*holder) == 77);

    struct control zero = { 0 };
    ZASSERT(!zero.id && !zero.value64 && !zero_global.value64);

    int target = 42;
    struct both *both = opaque(malloc(sizeof(struct both)));
    both->tag = 3;
    both->aligned.pointer = &target;
    both->misaligned.bits = 7;
    struct both *other = opaque(malloc(sizeof(struct both)));
    copy_both(other, both);
    ZASSERT(other->tag == 3 && other->misaligned.bits == 7);
    ZASSERT(*(int *)other->aligned.pointer == 42);

    /* Four bytes into a 16-byte-aligned buffer, the union starts at a word. */
    char *buffer = opaque(malloc(32));
    struct control *shifted = (struct control *)(buffer + 4);
    shifted->string = (char *)&target;
    ZASSERT(*(int *)shifted->string == 42);
    return 0;
}
