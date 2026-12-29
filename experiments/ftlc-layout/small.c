// This single-threaded test runtime implements only the part of the staging
// Fil-C ABI emitted by direct.cpp for list.c. It cannot run arbitrary C.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uintptr_t word;
struct pair { word first, second; };
struct function { word name, file; unsigned roots; };
struct origin { struct function *function; word index; };
struct frame { struct frame *caller; struct origin *site; word roots[]; };
struct thread {
    word limit, state;
    struct frame *top;
    word padding[13], data[32], shadow[32];
};
_Static_assert(offsetof(struct thread, data) == 128, "argument packet");
_Static_assert(offsetof(struct thread, shadow) == 384, "shadow packet");

// The generated code sees only these two words immediately below the lower.
struct header { word upper, aux; };
#define ADDRESS 0xffffffffffffUL
#define FREED (4UL << 48)
static struct header dead;

// The list and mark worklist are private to the collector. A marked block
// points to itself once scanned, so it cannot enter the worklist twice.
struct block {
    struct block *next, *pending;
    struct header header;
    unsigned char bytes[];
};
static struct block *blocks, *work;
static size_t budget = 65536;
static unsigned cycles, swept, redirected;

static void visit(word *slot) {
    if (!*slot) return;
    struct header *h = (struct header *)*slot - 1;
    if (h->aux & FREED) {
        if (h != &dead) ++redirected;
        *slot = (word)(&dead + 1);
        return;
    }
    struct block *b = (struct block *)(*slot - offsetof(struct block, bytes));
    if (b->pending) return;
    b->pending = work ? work : b;
    work = b;
}

static void collect(struct thread *t) {
    ++cycles;
    for (struct frame *f = t->top; f; f = f->caller)
        for (unsigned i = 0; i < f->site->function->roots; ++i)
            visit(&f->roots[i]);
    while (work) {
        struct block *b = work;
        work = b->pending == b ? NULL : b->pending;
        b->pending = b;
        word *shadow = (word *)(b->header.aux & ADDRESS);
        if (shadow) {
            size_t size = b->header.upper - (word)b->bytes;
            for (size_t i = 0; i < size / sizeof(word); ++i) visit(&shadow[i]);
        }
    }
    budget = 65536;
    struct block **link = &blocks;
    while (*link) {
        struct block *b = *link;
        if (b->pending) {
            b->pending = NULL;
            size_t size = b->header.upper - (word)b->bytes;
            budget += sizeof *b + size * (b->header.aux ? 2 : 1);
            link = &b->next;
        } else {
            *link = b->next;
            free((void *)(b->header.aux & ADDRESS));
            free(b);
            ++swept;
        }
    }
}

struct header *filc_allocate(struct thread *t, size_t size) {
    if (size > ADDRESS - sizeof(struct block)) abort();
    size_t cost = sizeof(struct block) + size;
    if (cost > budget) collect(t);
    budget = cost < budget ? budget - cost : 0;
    struct block *b = calloc(1, cost);
    if (!b) abort();
    b->header.upper = (word)b->bytes + size;
    b->next = blocks;
    blocks = b;
    return &b->header;
}

word filc_object_ensure_aux_ptr_outline(struct thread *t, struct header *h) {
    (void)t;
    size_t size = h->upper - (word)(h + 1);
    word aux = (word)calloc(1, size);
    if (!aux || aux > ADDRESS || h->aux) abort();
    budget = size < budget ? budget - size : 0;
    return h->aux = aux;
}

// The direct emitter calls libc through a function object. Its generic
// entry returns an exception flag and the byte count of the result packet.
static struct pair allocate(struct thread *t, void *self, word count) {
    (void)self;
    if (count != 8) abort();
    struct header *h = filc_allocate(t, t->data[0]);
    t->data[0] = t->shadow[0] = (word)(h + 1);
    return (struct pair){0, 8};
}

static struct pair release(struct thread *t, void *self, word count) {
    (void)self;
    if (count != 8 || !t->shadow[0] || t->data[0] != t->shadow[0]) abort();
    struct header *h = (struct header *)t->shadow[0] - 1;
    if (h->aux & FREED) abort();
    h->upper = t->shadow[0];
    h->aux |= FREED;
    return (struct pair){0, 0};
}

static struct pair getter(word *object, word entry) {
    word lower = (word)(object + 2);
    object[0] = lower;
    object[1] = lower | (0x83UL << 48);
    object[3] = entry;
    return (struct pair){lower, lower};
}

struct pair pizlonated_malloc(void) {
    static word object[5];
    return getter(object, (word)allocate);
}

struct pair pizlonated_free(void) {
    static word object[5];
    return getter(object, (word)release);
}

static struct pair request(struct thread *t, void *self, word count) {
    (void)self;
    if (count) abort();
    collect(t);
    return (struct pair){0, 0};
}

struct pair pizlonated_zgc_request_and_wait(void) {
    static word object[5];
    return getter(object, (word)request);
}

// No concurrent marker or pending handshake can request these slow paths.
int filc_current_marking_state;
void filc_pollcheck_slow(void) { abort(); }
void filc_store_barrier_for_lower_slow(void) { abort(); }
void filc_cc_args_check_failure(void) { abort(); }
void filc_cc_rets_check_failure(void) { abort(); }
void filc_stack_overflow_failure(void) { abort(); }
void filc_check_function_call_fail(void) { abort(); }
void filc_optimized_access_check_fail(word address, word lower) {
    (void)address;
    if (lower == (word)(&dead + 1)) {
        fputs("access through redirected lower\n", stderr);
        exit(70);
    }
    abort();
}

extern struct pair pizlonatedFI11839_main(struct thread *, void *, int, char **, word);

int main(int argc, char **argv) {
    struct thread thread = {0};
    dead = (struct header){(word)(&dead + 1), FREED};
    struct pair result = pizlonatedFI11839_main(&thread, NULL, argc, argv, 0);
    if (result.first || thread.top) abort();
    if (getenv("REPORT_GC"))
        fprintf(stderr, "cycles=%u swept=%u redirected=%u\n", cycles, swept, redirected);
    return result.second;
}
