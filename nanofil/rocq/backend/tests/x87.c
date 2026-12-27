/* Run the emitted fldt and fstpt on Linux AMD64. We compare all ten
   bytes of each value without converting them through a C float. */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

struct frame { struct frame *parent; const void *origin; uintptr_t lower[2]; };
struct thread { uintptr_t stack_limit, poll; struct frame *frame; };
struct check { uint32_t size; uint8_t align, offset, write; };
struct result { uintptr_t status, value; };
struct object { uintptr_t end, flags; unsigned char data[32]; };
_Static_assert(sizeof(struct object) == 48, "The payload must end at the page boundary.");

extern struct result pizlonatedFIP12770_copy_extended(
    struct thread *, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);
extern struct result pizlonatedFIP1066_set_extended(
    struct thread *, uintptr_t, uintptr_t, uintptr_t);
extern struct result pizlonatedFIP12770_reuse_extended(
    struct thread *, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

/* The source and constant are finite, normal extended-precision values.
   The constant in x87.ir is 0xc123f1e2d3c4b5a69788. */
static const unsigned char value[10] =
    {0x35, 0x4a, 0x89, 0xab, 0xcd, 0xef, 0x12, 0x9a, 0xfe, 0x3f};
static const unsigned char literal[10] =
    {0x88, 0x97, 0xa6, 0xb5, 0xc4, 0xd3, 0xe2, 0xf1, 0x23, 0xc1};

enum mode { LIVE, READ_ONLY, FREED, NO_LOWER, WRAP, TINY_END };
struct view { int offset; unsigned extent; enum mode mode; };
enum operation { COPY, OVERLAP, SET, REUSE };
enum expected { OK, READ_SOURCE, WRITE_SOURCE, WRITE_TARGET };

#define EXACT {0, 10, LIVE}
#define EDGE {8, 18, LIVE}
#define SHORT {8, 17, LIVE}
#define GUARD {24, 32, LIVE}

static const struct sample {
    const char *name;
    enum operation op;
    struct view src, dst;
    enum expected fail;
} samples[] = {
    {"copy", COPY, EXACT, EXACT, OK},
    {"edge", COPY, EDGE, EDGE, OK},
    {"overlap", OVERLAP, {0, 18, LIVE}, EDGE, OK},
    {"read-only", COPY, {0, 10, READ_ONLY}, EXACT, OK},
    {"read-short", COPY, SHORT, EXACT, READ_SOURCE},
    {"read-page", COPY, GUARD, EXACT, READ_SOURCE},
    {"read-below", COPY, {-8, 10, LIVE}, EXACT, READ_SOURCE},
    {"read-unaligned", COPY, {4, 14, LIVE}, EXACT, READ_SOURCE},
    {"read-null", COPY, {0, 10, NO_LOWER}, EXACT, READ_SOURCE},
    {"read-freed", COPY, {0, 0, FREED}, EXACT, READ_SOURCE},
    {"read-wrap", COPY, {0, 0, WRAP}, EXACT, READ_SOURCE},
    {"read-underflow", COPY, {0, 0, TINY_END}, EXACT, READ_SOURCE},
    {"write-short", COPY, EXACT, SHORT, WRITE_TARGET},
    {"write-page", COPY, EXACT, GUARD, WRITE_TARGET},
    {"write-below", COPY, EXACT, {-8, 10, LIVE}, WRITE_TARGET},
    {"write-unaligned", COPY, EXACT, {4, 14, LIVE}, WRITE_TARGET},
    {"write-null", COPY, EXACT, {0, 10, NO_LOWER}, WRITE_TARGET},
    {"write-readonly", COPY, EXACT, {0, 10, READ_ONLY}, WRITE_TARGET},
    {"write-freed", COPY, EXACT, {0, 0, FREED}, WRITE_TARGET},
    /* Keep a positive extent to test the flag independently of the bound. */
    {"write-free-bit", COPY, EXACT, {0, 10, FREED}, WRITE_TARGET},
    {"write-wrap", COPY, EXACT, {0, 0, WRAP}, WRITE_TARGET},
    {"write-underflow", COPY, EXACT, {0, 0, TINY_END}, WRITE_TARGET},
    {"constant", SET, EXACT, EDGE, OK},
    {"constant-short", SET, EXACT, SHORT, WRITE_TARGET},
    {"reuse", REUSE, EDGE, EXACT, OK},
    {"reuse-readonly", REUSE, {0, 10, READ_ONLY}, EXACT, WRITE_SOURCE},
    {"reuse-short", REUSE, EDGE, SHORT, WRITE_TARGET}
};

static struct frame parent;
static struct thread thread = {2048, 0, &parent};
static const struct sample *sample;
static struct object *src, *dst, expected_src, expected_dst;
struct pointer { uintptr_t address, lower; };
static struct pointer from, to;

/* Only eight bytes remain at GUARD. An early fldt or fstpt there
   would fault on the protected page before the reporter could run. */
static struct object *make_object(struct view v, int fill) {
    long page = sysconf(_SC_PAGESIZE);
    assert(page > (long)sizeof(struct object));
    unsigned char *p = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    if (mprotect(p + page, page, PROT_NONE)) {
        perror("mprotect");
        exit(2);
    }
    struct object *o = (struct object *)(p + page - sizeof(*o));
    o->end = (uintptr_t)o->data + v.extent;
    /* The address plus ten can wrap, or a malformed upper bound
       can underflow when the check subtracts the access width. */
    if (v.mode == WRAP) o->end = UINTPTR_MAX;
    if (v.mode == TINY_END) o->end = 9;
    o->flags = v.mode == READ_ONLY ? UINT64_C(2) << 48 :
               v.mode == FREED ? UINT64_C(4) << 48 : 0;
    memset(o->data, fill, sizeof(o->data));
    return o;
}

static struct pointer argument(struct object *o, struct view v) {
    uintptr_t base = (uintptr_t)o->data;
    uintptr_t address = v.mode == WRAP ? UINTPTR_MAX - 7 : base + v.offset;
    return (struct pointer){address, v.mode == NO_LOWER ? 0 : base};
}

static void check_effects(void) {
    /* The x87 TOP field must return to zero without a stack fault. */
    unsigned short status;
    __asm__ volatile ("fnstsw %0" : "=a"(status));
    assert(!(status & 0x3841));
    if (src != dst) assert(!memcmp(src, &expected_src, sizeof(*src)));
    assert(!memcmp(dst, &expected_dst, sizeof(*dst)));
}

_Noreturn void filc_optimized_access_check_fail(uintptr_t address, uintptr_t lower,
                                               const struct check *check) {
    assert(sample->fail != OK);
    struct pointer bad = sample->fail == WRITE_TARGET ? to : from;
    assert(address == bad.address && lower == bad.lower);
    assert(check->size == 10 && check->align == 8 && !check->offset);
    assert(check->write == (sample->fail != READ_SOURCE));
    assert(thread.frame != &parent && thread.frame->parent == &parent && thread.frame->origin);
    assert(thread.frame->lower[0] == (sample->op == SET ? to.lower : from.lower));
    if (sample->op != SET) assert(thread.frame->lower[1] == to.lower);
    check_effects();
    printf("%s trapped before %s\n", sample->name, check->write ? "write" : "read");
    exit(0);
}

_Noreturn void filc_cc_args_check_failure(void) { abort(); }
_Noreturn void filc_stack_overflow_failure(void) { abort(); }

static struct result run(void) {
    if (sample->op == SET)
        return pizlonatedFIP1066_set_extended(&thread, 0, to.address, to.lower);
    if (sample->op == REUSE)
        return pizlonatedFIP12770_reuse_extended(&thread, 0, from.address, from.lower,
                                                 to.address, to.lower);
    return pizlonatedFIP12770_copy_extended(&thread, 0, from.address, from.lower,
                                            to.address, to.lower);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    for (size_t i = 0; i < sizeof samples / sizeof samples[0]; i++) {
        if (!strcmp(argv[1], "--list")) puts(samples[i].name);
        if (!strcmp(argv[1], samples[i].name)) sample = &samples[i];
    }
    if (!sample) return strcmp(argv[1], "--list") ? 2 : 0;
    src = make_object(sample->src, 0x5a);
    dst = sample->op == OVERLAP ? src : make_object(sample->dst, 0xa5);
    from = argument(src, sample->src);
    to = argument(dst, sample->dst);
    int offset = sample->src.offset;
    if (offset >= 0 && (size_t)offset + sizeof value <= sizeof src->data)
        memcpy(src->data + offset, value, sizeof value);
    expected_src = *src;
    expected_dst = *dst;
    /* In reuse-short the first write must survive the second denial. */
    if (sample->op == REUSE && sample->fail != WRITE_SOURCE)
        memcpy(expected_src.data + offset, literal, sizeof literal);
    if (sample->fail == OK)
        memcpy(expected_dst.data + sample->dst.offset,
               sample->op == COPY || sample->op == OVERLAP ? value : literal, sizeof value);

    __asm__ volatile ("fninit");
    struct result r = run();
    assert(sample->fail == OK && !r.status);
    assert(r.value == (sample->op == SET ? 59 : sample->op == REUSE ? 71 : 37));
    assert(thread.frame == &parent && thread.stack_limit == 2048);
    check_effects();
    printf("%s transferred ten bytes\n", sample->name);
}
