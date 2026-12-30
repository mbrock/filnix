// Link-time small synchronous collector for ftlc --pizlo-object outputs.
// Implements the collector hooks against the Fil-C/FUGC inline object and
// root-frame layout, using the host C library for backing storage.
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct __pz_header {
    void *upper;
    unsigned long aux;
};

#define PZ_ADDR_MASK     0xffffffffffffUL
#define PZ_FLAG_GLOBAL   (1UL << 48)
#define PZ_FLAG_READONLY (2UL << 48)
#define PZ_FLAG_FREE     (4UL << 48)

struct __pz_origin_node {
    const char *function;
    const char *filename;
    unsigned num_lowers;
};

struct __pz_function_origin {
    struct __pz_origin_node base;
    void *personality_getter;
    unsigned char can_throw;
    unsigned char can_catch;
    unsigned num_setjmps;
    unsigned num_stack_auxes;
};

struct __pz_origin {
    const struct __pz_origin_node *origin_node;
    unsigned line;
    unsigned column;
};

struct __pz_frame {
    struct __pz_frame *parent;
    const struct __pz_origin *origin;
    void *lowers[];
};

struct __pz_stack_aux {
    unsigned long num_lowers;
    void *lowers[];
};

struct __pz_thread {
    unsigned long stack_limit;
    unsigned char state;
    unsigned tid;
    struct __pz_frame *top_frame;
    unsigned long padding[13];
    unsigned long data[32];
    unsigned long shadow[32];
};

struct __pz_block {
    struct __pz_block *next, *pending;
    void *allocation;
    _Alignas(16) struct __pz_header header;
    unsigned char bytes[];
};
_Static_assert(offsetof(struct __pz_block, bytes) == sizeof(struct __pz_block), "bytes must trail block");
_Static_assert(sizeof(struct __pz_block) % 16 == 0, "block size must keep alignment");

static struct __pz_header __pz_dead;
static struct __pz_block *__pz_blocks;
static struct __pz_block *__pz_work;
static struct __pz_header **__pz_globals;
static unsigned long __pz_global_count;
static unsigned long __pz_global_cap;
static unsigned long __pz_budget = 65536;
static const int __pz_zero_marking = 0;
static struct __pz_thread __pz_main_thread;

struct __pz_thread *__pz_thread_get(void) {
    return &__pz_main_thread;
}

const int *__pz_gc_marking_ptr(void) {
    return &__pz_zero_marking;
}

static void __pz_visit(void **slot) {
    void *lower = *slot;
    if (!lower) return;
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    if (h->aux & PZ_FLAG_FREE) {
        *slot = &__pz_dead + 1;
        return;
    }
    if (h->aux & PZ_FLAG_GLOBAL) return;
    struct __pz_block *b = (struct __pz_block *)((char *)lower - offsetof(struct __pz_block, bytes));
    if (b->pending) return;
    b->pending = __pz_work ? __pz_work : b;
    __pz_work = b;
}

static void __pz_scan_header(struct __pz_header *h) {
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    if (!shadow) return;
    unsigned long size = (unsigned long)h->upper - (unsigned long)(h + 1);
    for (unsigned long i = 0; i < size / sizeof(void *); ++i) __pz_visit(&shadow[i]);
}

unsigned long __pz_gc_collect(struct __pz_thread *t) {
    if (!__pz_dead.upper) {
        __pz_dead.upper = &__pz_dead + 1;
        __pz_dead.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY | PZ_FLAG_FREE;
    }
    for (unsigned long i = 0; i < __pz_global_count; ++i) __pz_scan_header(__pz_globals[i]);
    for (struct __pz_frame *f = t->top_frame; f; f = f->parent) {
        const struct __pz_function_origin *fo = (const struct __pz_function_origin *)f->origin->origin_node;
        unsigned total = fo->base.num_lowers;
        unsigned aux_end = total - fo->num_setjmps;
        unsigned aux_begin = aux_end - fo->num_stack_auxes;
        for (unsigned i = 0; i < aux_begin; ++i) __pz_visit(&f->lowers[i]);
        for (unsigned i = aux_begin; i < aux_end; ++i) {
            struct __pz_stack_aux *sa = (struct __pz_stack_aux *)f->lowers[i];
            if (!sa) continue;
            for (unsigned long j = 0; j < sa->num_lowers; ++j) __pz_visit(&sa->lowers[j]);
        }
        for (unsigned i = aux_end; i < total; ++i) __pz_visit(&f->lowers[i]);
    }
    while (__pz_work) {
        struct __pz_block *b = __pz_work;
        __pz_work = b->pending == b ? 0 : b->pending;
        b->pending = b;
        __pz_scan_header(&b->header);
    }
    unsigned long reclaimed = 0;
    __pz_budget = 65536;
    struct __pz_block **link = &__pz_blocks;
    while (*link) {
        struct __pz_block *b = *link;
        unsigned long size = (unsigned long)b->header.upper - (unsigned long)b->bytes;
        if (b->pending) {
            b->pending = 0;
            __pz_budget += sizeof *b + size * ((b->header.aux & PZ_ADDR_MASK) ? 2 : 1);
            link = &b->next;
        } else {
            *link = b->next;
            reclaimed += size;
            free((void *)(b->header.aux & PZ_ADDR_MASK));
            free(b->allocation);
        }
    }
    return reclaimed;
}

struct __pz_header *__pz_gc_alloc_aligned(struct __pz_thread *t, unsigned long size,
                                          unsigned long align) {
    if (align < 16) align = 16;
    if (align & (align - 1)) __builtin_trap();
    unsigned long extra = align > 16 ? align - 1 : 0;
    unsigned long payload = size ? size : 1;
    if (extra > ~0UL - sizeof(struct __pz_block) ||
        payload > ~0UL - sizeof(struct __pz_block) - extra)
        return 0;
    unsigned long cost = sizeof(struct __pz_block) + extra + payload;
    if (cost > __pz_budget) __pz_gc_collect(t);
    __pz_budget = cost < __pz_budget ? __pz_budget - cost : 0;
    void *raw = calloc(1, cost);
    if (!raw) return 0;
    unsigned long base = (unsigned long)raw + sizeof(struct __pz_block);
    unsigned long aligned = (base + align - 1) & ~(align - 1);
    struct __pz_block *b = (struct __pz_block *)(aligned - sizeof(struct __pz_block));
    b->allocation = raw;
    b->header.upper = b->bytes + size;
    b->next = __pz_blocks;
    __pz_blocks = b;
    return &b->header;
}

struct __pz_header *__pz_gc_alloc(struct __pz_thread *t, unsigned long size) {
    return __pz_gc_alloc_aligned(t, size, 16);
}

unsigned long __pz_gc_ensure_aux(struct __pz_thread *t, struct __pz_header *h) {
    (void)t;
    unsigned long cur = h->aux & PZ_ADDR_MASK;
    if (cur) return cur;
    if (h->aux & PZ_FLAG_GLOBAL) __builtin_trap();
    unsigned long size = (unsigned long)h->upper - (unsigned long)(h + 1);
    unsigned long words = (size + 7) / 8;
    void *aux = calloc(words ? words : 1, 8);
    if (!aux || ((unsigned long)aux & ~PZ_ADDR_MASK)) __builtin_trap();
    __pz_budget = words * 8 < __pz_budget ? __pz_budget - words * 8 : 0;
    h->aux |= (unsigned long)aux;
    return (unsigned long)aux;
}

// No other mutator can observe a split update in the small collector.
void *__pz_gc_atomic_load(void *lower, void *addr, void **out) {
    unsigned long aux = ((struct __pz_header *)lower)[-1].aux & PZ_ADDR_MASK;
    *out = aux ? *(void **)(aux + ((char *)addr - (char *)lower)) : NULL;
    return *(void **)addr;
}

void __pz_gc_atomic_store(struct __pz_thread *t, void *lower, void *addr,
                          void *value, void *val_lower) {
    (void)t;
    unsigned long aux = ((struct __pz_header *)lower)[-1].aux & PZ_ADDR_MASK;
    *(void **)(aux + ((char *)addr - (char *)lower)) = val_lower;
    *(void **)addr = value;
}

void *__pz_gc_atomic_rmw(struct __pz_thread *t, void *lower, void *addr,
                         void *value, void *val_lower, unsigned long *rmw) {
    void *old_lower;
    void *old = __pz_gc_atomic_load(lower, addr, &old_lower);
    if (!rmw[1] || old == (void *)rmw[0]) __pz_gc_atomic_store(t, lower, addr, value, val_lower);
    rmw[0] = (unsigned long)old_lower;
    return old;
}

void __pz_gc_free(struct __pz_header *h) {
    h->upper = h + 1;
    h->aux |= PZ_FLAG_FREE;
}

struct __pz_header *__pz_gc_realloc(struct __pz_thread *t, struct __pz_header *old, unsigned long n) {
    struct __pz_header *fresh = __pz_gc_alloc(t, n);
    if (!fresh) return 0;
    unsigned long old_size = (unsigned long)old->upper - (unsigned long)(old + 1);
    unsigned long kept = n < old_size ? n : old_size;
    memcpy(fresh + 1, old + 1, kept);
    unsigned long old_aux = old->aux & PZ_ADDR_MASK;
    if (old_aux && kept >= 8) {
        unsigned long new_aux = __pz_gc_ensure_aux(t, fresh);
        memcpy((void *)new_aux, (void *)old_aux, kept & ~7UL);
    }
    __pz_gc_free(old);
    return fresh;
}

void __pz_gc_store_barrier(struct __pz_thread *t, void *lower) {
    (void)t;
    (void)lower;
}

void __pz_gc_poll(struct __pz_thread *t, const struct __pz_origin *origin) {
    (void)t;
    (void)origin;
}

void __pz_gc_register_global(struct __pz_thread *t, struct __pz_header *h) {
    (void)t;
    if (__pz_global_count == __pz_global_cap) {
        unsigned long cap = __pz_global_cap ? __pz_global_cap * 2 : 64;
        struct __pz_header **next = realloc(__pz_globals, cap * sizeof *next);
        if (!next) __builtin_trap();
        __pz_globals = next;
        __pz_global_cap = cap;
    }
    __pz_globals[__pz_global_count++] = h;
}

int __pz_gc_fork(void) {
    return fork();
}

extern int __pz_program_main(int argc, char **argv, char **envp);

int main(int argc, char **argv, char **envp) {
    return __pz_program_main(argc, argv, envp);
}
