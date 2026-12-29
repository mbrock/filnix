// FTLC embeds this file after its own libc. Only the Pizlonator supplies
// the hidden arguments to the allocator and the I/O boundary.
// Object headers, frames, origins, and thread records match staging Fil-C
// (0.687 x86-64) so one compiled object can link against either the built-in
// small collector or libpizlo/FUGC.
struct __pz_header {
    void *upper;
    unsigned long aux;
};

#define PZ_ADDR_MASK     0xffffffffffffUL
#define PZ_FLAG_GLOBAL   (1UL << 48)
#define PZ_FLAG_READONLY (2UL << 48)
#define PZ_FLAG_FREE     (4UL << 48)
#define PZ_FLAG_GLOB_AUX (16UL << 48)
#define PZ_FLAG_FUNC     (0x80UL << 48)
#define PZ_DENY_WRITE    (PZ_FLAG_READONLY | PZ_FLAG_FREE)
#define PZ_CODE_FLAGS    (PZ_FLAG_GLOBAL | PZ_FLAG_READONLY | PZ_FLAG_FUNC)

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

_Static_assert(sizeof(struct __pz_header) == 16, "Fil-C header size");
_Static_assert(sizeof(struct __pz_function_origin) == 48, "Fil-C function origin size");
_Static_assert(sizeof(struct __pz_origin) == 16, "Fil-C origin size");
_Static_assert(__builtin_offsetof(struct __pz_thread, state) == 8, "Fil-C thread state offset");
_Static_assert(__builtin_offsetof(struct __pz_thread, top_frame) == 16, "Fil-C thread top_frame offset");
_Static_assert(__builtin_offsetof(struct __pz_thread, data) == 128, "Fil-C thread data offset");
_Static_assert(__builtin_offsetof(struct __pz_thread, shadow) == 384, "Fil-C thread shadow offset");

// A caller can decode an unused argument. Zero selects the dispatcher's
// trap arm only if the program actually calls through the pointer.
long __pz_target(void *p, void *lower) {
    if (!lower || p != lower) return 0;
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    if ((h->aux & ~PZ_ADDR_MASK) != PZ_CODE_FLAGS) return 0;
    return *(const long *)p;
}

// A heap temporary cannot retain pointers into the caller's stack. Swap
// whole shadow slots through a small stack buffer, even for large records.
static void __pz_checked_swap(char *a, char *b, unsigned long width) {
    // A partial slot cannot carry a capability. Scalar stores clear the
    // affected slots without copying shadow words through the scratch space.
    if (width < sizeof(void *)) {
        for (unsigned long i = 0; i < width; ++i) {
            char x = a[i];
            a[i] = b[i];
            b[i] = x;
        }
        return;
    }
    unsigned long tmp[8];
    while (width) {
        unsigned long n = width < sizeof tmp ? width : sizeof tmp;
        memcpy(tmp, a, n);
        memcpy(a, b, n);
        memcpy(b, tmp, n);
        a += n;
        b += n;
        width -= n;
    }
}

// Build a max heap from the last parent up, then move each maximum to
// the end. The comparator always sees elements in the original array.
static void __pz_checked_sort(char *base, unsigned long n, unsigned long width,
        __compar_fn_t cmp, __compar_d_fn_t cmp_r, void *context) {
    if (n < 2) return;
    if (!width || n > ~0UL / width) __builtin_trap();
    unsigned long start = n / 2;
    while (n > 1) {
        unsigned long root = 0;
        if (start) root = --start;
        else __pz_checked_swap(base, base + --n * width, width);
        while (root < n / 2) {
            unsigned long child = 2 * root + 1;
            char *p = base + root * width, *q = base + child * width;
            if (child + 1 < n && (cmp ? cmp(q, q + width) : cmp_r(q, q + width, context)) < 0) {
                ++child;
                q += width;
            }
            if ((cmp ? cmp(p, q) : cmp_r(p, q, context)) >= 0) break;
            __pz_checked_swap(p, q, width);
            root = child;
        }
    }
}

void __pz_checked_qsort(void *base, unsigned long n, unsigned long width, __compar_fn_t cmp) {
    __pz_checked_sort(base, n, width, cmp, 0, 0);
}

void __pz_checked_qsort_r(void *base, unsigned long n, unsigned long width, __compar_d_fn_t cmp, void *context) {
    __pz_checked_sort(base, n, width, 0, cmp, context);
}

void *__pz_checked_bsearch(const void *key, const void *base, unsigned long n, unsigned long width, __compar_fn_t cmp) {
    if (n && (!width || n > ~0UL / width)) __builtin_trap();
    unsigned long lo = 0;
    while (lo < n) {
        unsigned long mid = lo + (n - lo) / 2;
        const char *p = (const char *)base + mid * width;
        int order = cmp(key, p);
        if (!order) return (void *)p;
        if (order < 0) n = mid;
        else lo = mid + 1;
    }
    return 0;
}

// --- Collector interface (small synchronous collector; replaceable at link time by FUGC) ---

struct __pz_block {
    struct __pz_block *next, *pending;
    void *allocation;
    _Alignas(16) struct __pz_header header;
    unsigned char bytes[];
};
_Static_assert(__builtin_offsetof(struct __pz_block, bytes) == sizeof(struct __pz_block), "bytes must trail block");
_Static_assert(sizeof(struct __pz_block) % 16 == 0, "block size must keep alignment");

static struct __pz_header __pz_dead;
static struct __pz_block *__pz_blocks;
static struct __pz_block *__pz_work;
static struct __pz_header **__pz_globals;
static unsigned long __pz_global_count;
static unsigned long __pz_global_cap;
static unsigned long __pz_budget = 65536;
static const int __pz_zero_marking = 0;
const int *__pz_marking_ptr = &__pz_zero_marking;
// Threaded programs poll this word. FUGC's shim sets it when a worker wants
// to run alone. It stays zero in programs that never create a thread.
const int *__pz_gate_ptr = &__pz_zero_marking;
static struct __pz_thread __pz_main_thread;
static struct __pz_thread *__pz_active_thread = &__pz_main_thread;

__attribute__((noinline)) struct __pz_thread *__pz_thread_get(void) {
    return __pz_active_thread;
}

__attribute__((noinline)) const int *__pz_gc_marking_ptr(void) {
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
    struct __pz_block *b = (struct __pz_block *)((char *)lower - __builtin_offsetof(struct __pz_block, bytes));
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

__attribute__((noinline)) unsigned long __pz_gc_collect(struct __pz_thread *t) {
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

__attribute__((noinline)) struct __pz_header *__pz_gc_alloc_aligned(struct __pz_thread *t, unsigned long size,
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
    // Zero the payload, including recycled storage. Even a zero-size object
    // gets a distinct lower that free can check, but admits no byte access.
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

__attribute__((noinline)) struct __pz_header *__pz_gc_alloc(struct __pz_thread *t, unsigned long size) {
    return __pz_gc_alloc_aligned(t, size, 16);
}

__attribute__((noinline)) unsigned long __pz_gc_ensure_aux(struct __pz_thread *t, struct __pz_header *h) {
    (void)t;
    unsigned long cur = h->aux & PZ_ADDR_MASK;
    if (cur) return cur;
    unsigned long size = (unsigned long)h->upper - (unsigned long)(h + 1);
    unsigned long words = (size + 7) / 8;
    void *aux = calloc(words ? words : 1, 8);
    if (!aux || ((unsigned long)aux & ~PZ_ADDR_MASK)) __builtin_trap();
    __pz_budget = words * 8 < __pz_budget ? __pz_budget - words * 8 : 0;
    h->aux |= (unsigned long)aux;
    return (unsigned long)aux;
}

__attribute__((noinline)) void __pz_gc_free(struct __pz_header *h) {
    h->upper = h + 1;
    h->aux |= PZ_FLAG_FREE;
}

__attribute__((noinline)) struct __pz_header *__pz_gc_realloc(struct __pz_thread *t, struct __pz_header *old, unsigned long n) {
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

__attribute__((noinline)) void __pz_gc_store_barrier(struct __pz_thread *t, void *lower) {
    (void)t;
    (void)lower;
}

__attribute__((noinline)) void __pz_gc_poll(struct __pz_thread *t, const struct __pz_origin *origin) {
    (void)t;
    (void)origin;
}

__attribute__((noinline)) void __pz_gc_register_global(struct __pz_thread *t, struct __pz_header *h) {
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

__attribute__((noinline)) int __pz_gc_fork(void) {
    return fork();
}

// --- Shared checked-runtime helpers (layout-only, collector-independent) ---

struct __pz_handler {
    struct __pz_header *header;
    unsigned long depth;
    struct __pz_handler *next;
    struct __pz_handler *all_prev;
    struct __pz_handler *all_next;
};
_Static_assert(sizeof(struct __pz_handler) == 40, "update the handler slot in pizlo.cpp");

struct __pz_jump {
    jmp_buf state;
    struct __pz_scope *saved_scope;
    unsigned long serial;
    unsigned long num_lowers;
    void *stack_snap[];
};

struct __pz_scope {
    struct __pz_scope *prev;
    struct __pz_handler *handlers;
};
_Static_assert(sizeof(struct __pz_scope) == 16, "update the scope slot in pizlo.cpp");

static _Alignas(16) struct __pz_header __pz_jmp_sentinel;
static struct __pz_scope *__pz_top;
static unsigned long __pz_serial;
unsigned long __pz_stack_lo;
unsigned long __pz_stack_size;

// Only a function that owns a borrowed object may revoke it. Its record joins
// a list before the address can escape and leaves after the object is free.
// So an empty list proves that a caller's live object is not borrowed.
struct __pz_shard {
    _Alignas(64) struct __pz_handler *borrowed;
    int lock;
};
static struct __pz_shard __pz_shards[256];
static struct __pz_shard *__pz_shard_of(struct __pz_header *h) {
    unsigned long a = (unsigned long)h;
    return &__pz_shards[(a >> 4 ^ a >> 12 ^ a >> 20) & 255];
}
static void __pz_check_owned(struct __pz_header *h) {
    struct __pz_shard *shard = __pz_shard_of(h);
    if (!__atomic_load_n(&shard->borrowed, __ATOMIC_ACQUIRE)) return;
    __ftl_spin_lock(&shard->lock);
    for (struct __pz_handler *rec = shard->borrowed; rec; rec = rec->all_next)
        if (rec->header == h) __builtin_trap();
    __ftl_spin_unlock(&shard->lock);
}

// The native bridge only sees slot numbers. Checked stores keep the callback,
// argument and result in a registered global until join consumes the result.
static struct {
    void *(*run)(void *);
    void *value;
    int busy;
} __pz_workers[256];

// Object emission replaces these bodies with calls into the FUGC shim.
int __pz_fugc_create(unsigned long id) { __builtin_trap(); }
void __pz_fugc_join(unsigned long id) { __builtin_trap(); }
unsigned long __pz_fugc_self(void) { __builtin_trap(); }
const int *__pz_fugc_gate(void) { __builtin_trap(); }
void __pz_fugc_exclusive(void) { __builtin_trap(); }
void __pz_fugc_poll(struct __pz_thread *t, const struct __pz_origin *origin) { __builtin_trap(); }
void __pz_fugc_wait(unsigned long addr, int value) { __builtin_trap(); }
void __pz_fugc_wake(unsigned long addr) { __builtin_trap(); }
void *__pz_fugc_buffer(void *old, unsigned long n) { __builtin_trap(); }
void *__pz_fugc_tls(unsigned long offset) { __builtin_trap(); }
long __pz_fugc_io(int fd, void *tmp, unsigned long n, int reading) { __builtin_trap(); }

void __pz_checked_worker(unsigned long id) {
    __pz_workers[id].value = __pz_workers[id].run(__pz_workers[id].value);
}

int __pz_checked_pthread_create(pthread_t *out, const pthread_attr_t *attr,
                                void *(*run)(void *), void *arg) {
    if (attr) return 95;
    __pz_fugc_exclusive(); // for the worker table
    for (unsigned long id = 1; id < 256; ++id) {
        if (__pz_workers[id].busy) continue;
        __pz_workers[id].busy = 1;
        __pz_workers[id].run = run;
        __pz_workers[id].value = arg;
        int rc = __pz_fugc_create(id);
        if (rc) {
            __pz_workers[id].run = 0;
            __pz_workers[id].value = 0;
            __pz_workers[id].busy = 0;
        } else *out = id;
        return rc;
    }
    return 11;
}

int __pz_checked_pthread_join(pthread_t id, void **out) {
    if (id == __pz_fugc_self()) return 35;
    __pz_fugc_exclusive();
    if (!id || id >= 256 || __pz_workers[id].busy != 1) return 3;
    __pz_workers[id].busy = 2;
    __pz_fugc_join(id);
    if (out) *out = __pz_workers[id].value;
    __pz_workers[id].run = 0;
    __pz_workers[id].value = 0;
    __pz_workers[id].busy = 0;
    return 0;
}

pthread_t __pz_checked_pthread_self(void) { return __pz_fugc_self(); }
int __pz_checked_pthread_equal(pthread_t a, pthread_t b) { return a == b; }
int __pz_checked_pthread_mutexattr_init(pthread_mutexattr_t *a) { *a = 0; return 0; }
int __pz_checked_pthread_mutexattr_settype(pthread_mutexattr_t *a, int kind) {
    if ((unsigned)kind > 2) return 22;
    *a = kind;
    return 0;
}
int __pz_checked_pthread_mutexattr_destroy(pthread_mutexattr_t *a) { return 0; }
// The lock word is 0 when free, 1 when held and 2 when a worker may be asleep
// on it. The program can overwrite a mutex, so nothing here relies on it for
// memory safety.
int __pz_checked_pthread_mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *a) {
    m->__kind = a ? *a : 0;
    m->__lock = 0;
    m->__owner = 0;
    m->__count = 0;
    return 0;
}
static int __pz_checked_mutex_claim(pthread_mutex_t *m, long me) {
    __atomic_store_n(&m->__owner, me, __ATOMIC_RELAXED);
    m->__count = 1;
    return 0;
}
int __pz_checked_pthread_mutex_trylock(pthread_mutex_t *m) {
    long me = __pz_fugc_self() + 1;
    if (__atomic_load_n(&m->__lock, __ATOMIC_RELAXED)) {
        if (m->__kind != 1 || __atomic_load_n(&m->__owner, __ATOMIC_RELAXED) != me) return 16;
        ++m->__count;
        return 0;
    }
    int old = __atomic_exchange_n(&m->__lock, 1, __ATOMIC_ACQUIRE);
    // Restore a waiter's mark. If the owner left meanwhile, the lock is ours.
    if (old == 2) old = __atomic_exchange_n(&m->__lock, 2, __ATOMIC_ACQUIRE);
    return old ? 16 : __pz_checked_mutex_claim(m, me);
}
int __pz_checked_pthread_mutex_lock(pthread_mutex_t *m) {
    long me = __pz_fugc_self() + 1;
    if (!__atomic_exchange_n(&m->__lock, 1, __ATOMIC_ACQUIRE)) return __pz_checked_mutex_claim(m, me);
    int mine = __atomic_load_n(&m->__owner, __ATOMIC_RELAXED) == me;
    // Every failed attempt leaves 2 behind, even when this worker owns the
    // lock, because the exchange above may have erased a waiter's mark.
    while (__atomic_exchange_n(&m->__lock, 2, __ATOMIC_ACQUIRE)) {
        if (mine && m->__kind == 1) { ++m->__count; return 0; }
        if (mine && m->__kind == 2) return 35;
        __pz_fugc_wait((unsigned long)&m->__lock, 2);
    }
    return __pz_checked_mutex_claim(m, me);
}
int __pz_checked_pthread_mutex_unlock(pthread_mutex_t *m) {
    if (__atomic_load_n(&m->__owner, __ATOMIC_RELAXED) != (long)__pz_fugc_self() + 1) return 1;
    if (--m->__count) return 0;
    __atomic_store_n(&m->__owner, 0, __ATOMIC_RELAXED);
    if (__atomic_exchange_n(&m->__lock, 0, __ATOMIC_RELEASE) == 2) __pz_fugc_wake((unsigned long)&m->__lock);
    return 0;
}
int __pz_checked_pthread_mutex_destroy(pthread_mutex_t *m) { return m->__lock ? 16 : 0; }

struct __pz_bss_init {
    void *lower;
    unsigned long size;
    void *aux;
    unsigned long flags;
};

// The caller can store heap pointers in the shared localtime/gmtime result.
static struct {
    struct __pz_header h;
    struct tm tm;
} __pz_cal;
static void *__pz_cal_aux[(sizeof(struct tm) + 7) / 8];
static struct {
    struct __pz_header h;
    char buf[20];
} __pz_tmpnam;
static void *__pz_tmpnam_aux[(sizeof(__pz_tmpnam.buf) + 7) / 8];
static int __pz_started;

void __pz_init(struct __pz_thread *t, const struct __pz_bss_init *bss, unsigned long nbss,
               struct __pz_header *const *roots, unsigned long nroots, const int *gate) {
    if (__pz_started) return;
    __pz_started = 1;
    __pz_marking_ptr = __pz_gc_marking_ptr();
    if (gate) __pz_gate_ptr = gate;
    extern unsigned long *__ftl_envp;
    unsigned long sp = (unsigned long)&t;
    unsigned long top = (unsigned long)__ftl_envp;
    if (top <= sp || top - sp >= (1UL << 28)) top = sp + (1UL << 20);
    unsigned long lo = (t->stack_limit && t->stack_limit < sp) ? t->stack_limit : (top - (64UL << 20));
    __pz_stack_lo = lo;
    __pz_stack_size = top - lo;
    __pz_jmp_sentinel.upper = &__pz_jmp_sentinel + 1;
    __pz_jmp_sentinel.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
    __pz_cal.h.upper = &__pz_cal.tm + 1;
    __pz_cal.h.aux = (unsigned long)__pz_cal_aux | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
    __pz_gc_register_global(t, &__pz_cal.h);
    __pz_tmpnam.h.upper = __pz_tmpnam.buf + sizeof __pz_tmpnam.buf;
    __pz_tmpnam.h.aux = (unsigned long)__pz_tmpnam_aux | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
    __pz_gc_register_global(t, &__pz_tmpnam.h);
    for (unsigned long i = 0; i < nbss; ++i) {
        struct __pz_header *h = (struct __pz_header *)bss[i].lower - 1;
        h->upper = (char *)bss[i].lower + bss[i].size;
        h->aux = (unsigned long)bss[i].aux | bss[i].flags;
        if (bss[i].aux) __pz_gc_register_global(t, h);
    }
    for (unsigned long i = 0; i < nroots; ++i) __pz_gc_register_global(t, roots[i]);
}

extern void (*__ftl_atexit_hook)(void);
extern int (*__ftl_fflush_hook)(void);
extern void (*__ftl_statics_hook)(void);
extern void __ftl_flush(void);

__attribute__((noinline)) void __pz_flush_atexit(void) {
    if (__ftl_statics_hook) {
        __ftl_statics_hook();
        __ftl_statics_hook = 0;
    }
    if (__ftl_atexit_hook) __ftl_atexit_hook();
    if (__ftl_fflush_hook) __ftl_fflush_hook();
    __ftl_flush();
}

// Copy kernel argv strings into inline-header global objects so every element
// has its 16-byte Fil-C header immediately below its payload.
char **__pz_start(struct __pz_thread *t, int argc, char **argv) {
    if (argc < 0) __builtin_trap();
    unsigned long count = (unsigned long)argc + 1;
    unsigned long vec_bytes = count * sizeof(char *);
    struct __pz_header *vh = calloc(1, sizeof *vh + vec_bytes);
    void **vaux = calloc(count, sizeof(void *));
    if (!vh || !vaux) __builtin_trap();
    char **vec = (char **)(vh + 1);
    vh->upper = (char *)vec + vec_bytes;
    vh->aux = (unsigned long)vaux | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
    for (int i = 0; i < argc; ++i) {
        unsigned long len = strlen(argv[i]) + 1;
        struct __pz_header *sh = calloc(1, sizeof *sh + len);
        void **saux = len >= 8 ? calloc((len + 7) / 8, sizeof(void *)) : 0;
        if (!sh || (len >= 8 && !saux)) __builtin_trap();
        char *dst = (char *)(sh + 1);
        memcpy(dst, argv[i], len);
        sh->upper = dst + len;
        sh->aux = (unsigned long)saux | PZ_FLAG_GLOBAL | (saux ? PZ_FLAG_GLOB_AUX : 0);
        if (saux) __pz_gc_register_global(t, sh);
        vec[i] = dst;
        vaux[i] = dst;
    }
    __pz_gc_register_global(t, vh);
    return vec;
}

static int __pz_is_stack(void *lower) {
    return (unsigned long)lower - __pz_stack_lo < __pz_stack_size;
}

__attribute__((noinline)) void *__pz_transfer_stack(void *val_lower, void *dest_lower) {
    unsigned long vdepth = *((unsigned long *)val_lower - 3);
    struct __pz_header *dh = (struct __pz_header *)dest_lower - 1;
    if (dh->aux & PZ_FLAG_GLOBAL) {
        if (!__pz_is_stack(dest_lower)) return 0;
        unsigned long ddepth = *((unsigned long *)dest_lower - 3);
        return vdepth <= ddepth ? val_lower : 0;
    }
    // Another worker can read a borrowed object, but only the owner of a stack
    // can tell that a lower points into it. Never let one leave its worker.
    if (__pz_gate_ptr != &__pz_zero_marking) return 0;
    for (struct __pz_scope *s = __pz_top; s; s = s->prev)
        for (struct __pz_handler *h = s->handlers; h; h = h->next)
            if ((void *)(h->header + 1) == dest_lower)
                return vdepth <= h->depth ? val_lower : 0;
    return 0;
}

static void *__pz_transfer_rt(void *val_lower, void *dest_lower) {
    if (!val_lower) return 0;
    struct __pz_header *vh = (struct __pz_header *)val_lower - 1;
    if (!(vh->aux & PZ_FLAG_GLOBAL) || !__pz_is_stack(val_lower))
        return val_lower;
    return __pz_transfer_stack(val_lower, dest_lower);
}

// FUGC can replace a revoked lower in the second word of the box while
// marking it, and another worker can store a new pair.
void *__pz_unbox(void *entry) {
    if ((unsigned long)entry & 1) {
        void **box = (void **)((char *)entry - 1);
        return __atomic_load_n(box + 1, __ATOMIC_RELAXED);
    }
    return entry;
}

// Only object mode emits these calls. The selected collector supplies them.
void *__pz_gc_atomic_load(void *lower, void *addr, void **out) { __builtin_trap(); }
void __pz_gc_atomic_store(struct __pz_thread *t, void *lower, void *addr,
                          void *value, void *val_lower) { __builtin_trap(); }

// Both first stores and atomic stores can allocate an aux buffer. Re-read
// both roots and check the destination again after this safepoint.
__attribute__((noinline)) unsigned long __pz_slow_store(struct __pz_thread *t, void *addr,
        void *value, void **dest_slot, void **val_slot, unsigned long atomic) {
    void *dl = *dest_slot;
    if (!dl) __builtin_trap();
    struct __pz_header *h = (struct __pz_header *)dl - 1;
    __pz_gc_ensure_aux(t, h);
    dl = *dest_slot;
    void *vl = *val_slot;
    if (!dl) __builtin_trap();
    h = (struct __pz_header *)dl - 1;
    if (h->aux & PZ_DENY_WRITE) __builtin_trap();
    unsigned long size = (unsigned long)h->upper - (unsigned long)dl;
    unsigned long off = (unsigned long)addr - (unsigned long)dl;
    if (size < 8 || off > size - 8 || (off & 7)) __builtin_trap();
    unsigned long aux = h->aux & PZ_ADDR_MASK;
    if (!aux) __builtin_trap();
    vl = __pz_transfer_rt(vl, dl);
    // FUGC scans native stack aux arrays as plain lowers, never as boxes.
    // These slots are private to this worker and cannot escape its stack.
    if (atomic && !__pz_is_stack(dl)) {
        __pz_gc_atomic_store(t, dl, addr, value, vl);
        return 0;
    }
    if (vl && *__pz_marking_ptr) __pz_gc_store_barrier(t, vl);
    ((void **)aux)[off / 8] = vl;
    if (atomic) *(void **)addr = value;
    return 0;
}

__attribute__((noinline)) void __pz_ensure_bulk(struct __pz_thread *t, void **dst_slot, void *dst,
                                                unsigned long n, void **src_slot, const void *src) {
    void *dl = *dst_slot;
    if (!dl) __builtin_trap();
    struct __pz_header *dh = (struct __pz_header *)dl - 1;
    __pz_gc_ensure_aux(t, dh);
    dl = *dst_slot;
    void *sl = *src_slot;
    if (!dl || !sl) __builtin_trap();
    dh = (struct __pz_header *)dl - 1;
    struct __pz_header *sh = (struct __pz_header *)sl - 1;
    if (dh->aux & PZ_DENY_WRITE) __builtin_trap();
    unsigned long dsize = (unsigned long)dh->upper - (unsigned long)dl;
    unsigned long doff = (unsigned long)dst - (unsigned long)dl;
    if (dsize < n || doff > dsize - n) __builtin_trap();
    unsigned long ssize = (unsigned long)sh->upper - (unsigned long)sl;
    unsigned long soff = (unsigned long)src - (unsigned long)sl;
    if (ssize < n || soff > ssize - n) __builtin_trap();
    if (!(dh->aux & PZ_ADDR_MASK)) __builtin_trap();
}

__attribute__((noinline)) void *__pz_alloc(unsigned long count, unsigned long width,
                                           struct __pz_thread *t, int stress) {
    if (width && count > 0x7fffffffffffUL / width) return 0;
    if (stress) __pz_gc_collect(t);
    struct __pz_header *h = __pz_gc_alloc(t, count * width);
    return h ? (void *)(h + 1) : 0;
}

void __pz_free(void *p, void *lower) {
    if (!p && !lower) return;
    if (!p || !lower || p != lower) __builtin_trap();
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    if (h->aux & (PZ_FLAG_GLOBAL | PZ_FLAG_FREE)) __builtin_trap();
    __pz_check_owned(h);
    __pz_gc_free(h);
}

void *__pz_realloc(void *p, unsigned long n, void *old_lower,
                   struct __pz_thread *t, int stress) {
    if (!p && !old_lower) return __pz_alloc(1, n, t, stress);
    if (!p || !old_lower || p != old_lower) __builtin_trap();
    struct __pz_header *old = (struct __pz_header *)old_lower - 1;
    if (old->aux & (PZ_FLAG_GLOBAL | PZ_FLAG_FREE)) __builtin_trap();
    __pz_check_owned(old);
    if (!n) { __pz_gc_free(old); return 0; }
    if (n > 0x7fffffffffffUL) return 0;
    if (stress) __pz_gc_collect(t);
    struct __pz_header *fresh = __pz_gc_realloc(t, old, n);
    return fresh ? (void *)(fresh + 1) : 0;
}

unsigned long __pz_collect(struct __pz_thread *t) {
    return __pz_gc_collect(t);
}

// Checked calls acquire a hidden thread and target __pz_collect instead.
unsigned long __ftlc_collect(void) { return 0; }

// A short read invalidates only the slots it actually overwrote.
static void __pz_clear(void *lower, void *p, unsigned long n) {
    if (!n || !lower) return;
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    if (!shadow) return;
    unsigned long start = (unsigned long)p - (unsigned long)lower;
    for (unsigned long i = start / 8; i < (start + n + 7) / 8; ++i) shadow[i] = 0;
}

long __pz_read(int fd, void *p, unsigned long n, void *lower) {
    long got = read(fd, p, n);
    if (got > 0) __pz_clear(lower, p, got);
    return got;
}

static unsigned long __pz_room(void *lower, const void *p, int writing) {
    if (!lower) __builtin_trap();
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    if (writing && (h->aux & PZ_DENY_WRITE)) __builtin_trap();
    unsigned long size = (unsigned long)h->upper - (unsigned long)lower;
    unsigned long off = (unsigned long)p - (unsigned long)lower;
    if (off >= size) __builtin_trap();
    return size - off;
}

// The kernel only sees a private buffer. A blocked read must not write to
// checked memory while another worker relies on running alone. The compiler
// roots the destination and we check its bounds again on return.
long __pz_thread_io(int fd, void *p, unsigned long n, void **slot, int reading) {
    void *tmp = n ? __pz_fugc_buffer(0, n) : 0;
    if (n && !tmp) { errno = 12; return -1; }
    if (!reading && n) memcpy(tmp, p, n);
    long rc = __pz_fugc_io(fd, tmp, n, reading);
    if (reading && rc > 0) {
        if (__pz_room(*slot, p, 1) < (unsigned long)rc) __builtin_trap();
        memcpy(p, tmp, rc);
        __pz_clear(*slot, p, rc);
    }
    if (tmp) __pz_fugc_buffer(tmp, 0);
    if (rc < 0) { errno = -rc; return -1; }
    return rc;
}

unsigned long __pz_string(void *lower, const char *p) {
    unsigned long n = __pz_room(lower, p, 0);
    for (unsigned long i = 0; i < n; ++i) if (!p[i]) return i;
    __builtin_trap();
}

__attribute__((noinline)) void __pz_enter(struct __pz_scope *s, struct __pz_thread *t,
                                          unsigned long handlers, int stress) {
    if (handlers && stress) __pz_gc_collect(t);
    s->prev = __pz_top;
    s->handlers = 0;
    __pz_top = s;
}

__attribute__((noinline)) void *__pz_borrow(struct __pz_thread *t, unsigned long size,
                                            unsigned long align, unsigned long depth,
                                            struct __pz_scope *s, void **root,
                                            struct __pz_handler *rec) {
    struct __pz_header *h = align > 16
        ? __pz_gc_alloc_aligned(t, size, align)
        : __pz_gc_alloc(t, size);
    if (!h) __builtin_trap();
    *root = (void *)(h + 1);
    void *upper = (char *)(h + 1) + size;
    if (h->upper != upper) {
        // FUGC rounds allocations up to 16 bytes and derives shadow size from
        // upper - lower. Allocate and zero the shadow before narrowing bounds
        // for odd sizes so scanning cannot read stale tail bytes.
        if (size & 7) {
            __pz_gc_ensure_aux(t, h);
            h = (struct __pz_header *)*root - 1;
            upper = (char *)(h + 1) + size;
        }
        h->upper = upper;
    }
    rec->header = h;
    rec->depth = depth;
    rec->next = s->handlers;
    s->handlers = rec;
    struct __pz_shard *shard = __pz_shard_of(h);
    __ftl_spin_lock(&shard->lock);
    rec->all_prev = 0;
    rec->all_next = shard->borrowed;
    if (rec->all_next) rec->all_next->all_prev = rec;
    __atomic_store_n(&shard->borrowed, rec, __ATOMIC_RELEASE);
    __ftl_spin_unlock(&shard->lock);
    return (void *)(h + 1);
}

__attribute__((noinline)) void __pz_leave(struct __pz_scope *s) {
    if (__pz_top != s) __builtin_trap();
    __pz_top = s->prev;
    while (s->handlers) {
        struct __pz_handler *h = s->handlers;
        s->handlers = h->next;
        __pz_gc_free(h->header);
        struct __pz_shard *shard = __pz_shard_of(h->header);
        __ftl_spin_lock(&shard->lock);
        if (h->all_prev) h->all_prev->all_next = h->all_next;
        else __atomic_store_n(&shard->borrowed, h->all_next, __ATOMIC_RELEASE);
        if (h->all_next) h->all_next->all_prev = h->all_prev;
        __ftl_spin_unlock(&shard->lock);
    }
}

static const struct __pz_function_origin __pz_sj_fo = {
    { "__pz_setjmp_prep", "runtime.c", 1 }, 0, 0, 0, 0, 0
};
static const struct __pz_origin __pz_sj_orig = { &__pz_sj_fo.base, 1, 1 };

// Each static setjmp site owns one GC-managed jump buffer rooted in
// frame->lowers[aux_end + site]. Re-executing the site in a loop overwrites
// that buffer in place while keeping its serial so older jmp_buf handles resume
// the latest iteration. Snapshotted heap/global lowers live in the jump
// buffer's GC-scanned aux buffer, while non-borrowed stack lowers stay in its
// payload so concurrent FUGC never dereferences popped C stack headers.
__attribute__((noinline)) long *__pz_setjmp_prep(struct __pz_thread *t, long *env,
                                                 void *lower, struct __pz_frame *f,
                                                 unsigned long site, int stress) {
    if (((unsigned long)env & 7) != 0) __builtin_trap();
    if (__pz_room(lower, env, 1) < sizeof(jmp_buf)) __builtin_trap();
    const struct __pz_function_origin *fo = (const struct __pz_function_origin *)f->origin->origin_node;
    unsigned total = fo->base.num_lowers;
    unsigned aux_end = total - fo->num_setjmps;
    unsigned aux_begin = aux_end - fo->num_stack_auxes;
    if (site >= fo->num_setjmps) __builtin_trap();

    struct {
        struct __pz_frame *parent;
        const struct __pz_origin *origin;
        void *lowers[1];
    } root;
    root.parent = t->top_frame;
    root.origin = &__pz_sj_orig;
    root.lowers[0] = lower;
    t->top_frame = (struct __pz_frame *)&root;

    if (stress) {
        __pz_gc_collect(t);
        lower = root.lowers[0];
        if (__pz_room(lower, env, 1) < sizeof(jmp_buf)) __builtin_trap();
    }

    struct __pz_header *eh = (struct __pz_header *)lower - 1;
    if (!(eh->aux & PZ_ADDR_MASK)) {
        if (eh->aux & PZ_FLAG_GLOBAL) __builtin_trap();
        __pz_gc_ensure_aux(t, eh);
        lower = root.lowers[0];
        if (__pz_room(lower, env, 1) < sizeof(jmp_buf)) __builtin_trap();
    }

    void **site_slot = &f->lowers[aux_end + site];
    struct __pz_jump *j = (struct __pz_jump *)*site_slot;
    if (!j) {
        unsigned long obj_size = sizeof(struct __pz_jump) + (unsigned long)aux_begin * sizeof(void *);
        struct __pz_header *jh = __pz_gc_alloc(t, obj_size);
        if (!jh) __builtin_trap();
        j = (struct __pz_jump *)(jh + 1);
        *site_slot = j;
        if (*__pz_marking_ptr) __pz_gc_store_barrier(t, j);
        unsigned long s = ++__pz_serial;
        if (!s) __builtin_trap();
        s ^= s >> 30;
        s *= 0xbf58476d1ce4e5b9UL;
        s ^= s >> 27;
        s *= 0x94d049bb133111ebUL;
        s ^= s >> 31;
        if (!s) s = 1;
        j->serial = s;
        j->num_lowers = aux_begin;
    }

    struct __pz_header *jh = (struct __pz_header *)j - 1;
    void **gc_snap = (void **)(jh->aux & PZ_ADDR_MASK);
    if (!gc_snap && aux_begin) {
        for (unsigned r = 0; r < aux_begin; ++r) {
            void *lo = f->lowers[r];
            if (!lo) continue;
            struct __pz_header *lh = (struct __pz_header *)lo - 1;
            if ((lh->aux & PZ_FLAG_GLOBAL) && __pz_is_stack(lo)) continue;
            gc_snap = (void **)__pz_gc_ensure_aux(t, jh);
            j = (struct __pz_jump *)*site_slot;
            break;
        }
    }

    lower = root.lowers[0];
    t->top_frame = root.parent;

    if (aux_begin) {
        jh = (struct __pz_header *)j - 1;
        gc_snap = (void **)(jh->aux & PZ_ADDR_MASK);
        for (unsigned r = 0; r < aux_begin; ++r) {
            void *lo = f->lowers[r];
            if (lo) {
                struct __pz_header *lh = (struct __pz_header *)lo - 1;
                if ((lh->aux & PZ_FLAG_GLOBAL) && __pz_is_stack(lo)) {
                    j->stack_snap[r] = lo;
                    if (gc_snap) gc_snap[r] = 0;
                    continue;
                }
                if (*__pz_marking_ptr) __pz_gc_store_barrier(t, lo);
            }
            j->stack_snap[r] = 0;
            if (gc_snap) gc_snap[r] = lo;
        }
    }
    j->saved_scope = __pz_top;

    eh = (struct __pz_header *)lower - 1;
    void **eshadow = (void **)(eh->aux & PZ_ADDR_MASK);
    if (!eshadow) __builtin_trap();
    unsigned long off = (unsigned long)env - (unsigned long)lower;
    unsigned long words = sizeof(jmp_buf) / sizeof(long);
    __pz_clear(lower, env, sizeof(jmp_buf));
    eshadow[off / 8] = &__pz_jmp_sentinel + 1;
    env[0] = (long)j->serial;
    for (unsigned long i = 1; i < words; ++i) env[i] = 0;
    return j->state;
}

__attribute__((noinline)) long *__pz_longjmp_prep(struct __pz_thread *t, long *env,
                                                  void *lower) {
    if (((unsigned long)env & 7) != 0) __builtin_trap();
    if (__pz_room(lower, env, 0) < sizeof(jmp_buf)) __builtin_trap();
    struct __pz_header *eh = (struct __pz_header *)lower - 1;
    void **eshadow = (void **)(eh->aux & PZ_ADDR_MASK);
    unsigned long off = (unsigned long)env - (unsigned long)lower;
    if (!eshadow || __pz_unbox(eshadow[off / 8]) != &__pz_jmp_sentinel + 1) __builtin_trap();
    unsigned long serial = (unsigned long)env[0];
    if (!serial) __builtin_trap();
    unsigned long words = sizeof(jmp_buf) / sizeof(long);
    for (unsigned long i = 1; i < words; ++i)
        if (env[i]) __builtin_trap();
    for (struct __pz_frame *f = t->top_frame; f; f = f->parent) {
        const struct __pz_function_origin *fo = (const struct __pz_function_origin *)f->origin->origin_node;
        unsigned total = fo->base.num_lowers;
        unsigned aux_end = total - fo->num_setjmps;
        unsigned aux_begin = aux_end - fo->num_stack_auxes;
        for (unsigned k = aux_end; k < total; ++k) {
            struct __pz_jump *j = (struct __pz_jump *)f->lowers[k];
            if (!j || j->serial != serial) continue;
            if (j->num_lowers != aux_begin) __builtin_trap();
            while (__pz_top != j->saved_scope) {
                if (!__pz_top) __builtin_trap();
                __pz_leave(__pz_top);
            }
            t->top_frame = f;
            struct __pz_header *jh = (struct __pz_header *)j - 1;
            void **gc_snap = (void **)(jh->aux & PZ_ADDR_MASK);
            for (unsigned r = 0; r < aux_begin; ++r) {
                void *lo = j->stack_snap[r];
                if (!lo && gc_snap) {
                    lo = gc_snap[r];
                    if (lo && *__pz_marking_ptr) __pz_gc_store_barrier(t, lo);
                }
                f->lowers[r] = lo;
            }
            return j->state;
        }
    }
    __builtin_trap();
}

static int __pz_int_arg(va_list ap, void *al) {
    int arg;
    if (__pz_room(al, ap, 0) < sizeof arg) __builtin_trap();
    memcpy(&arg, ap, sizeof arg);
    return arg;
}

int __pz_os_openat(int fd, const char *path, int flags, va_list ap, void *pl, void *al) {
    __pz_string(pl, path);
    int mode = 0, tmp = 020000000 | __FTL_O_DIRECTORY;
    if ((flags & 64) || (flags & tmp) == tmp) mode = __pz_int_arg(ap, al);
    return openat(fd, path, flags, mode);
}

int __pz_os_open(const char *path, int flags, va_list ap, void *pl, void *al) {
    return __pz_os_openat(-100, path, flags, ap, pl, al);
}

long __pz_os_pread(int fd, void *buf, unsigned long n, long off, void *lower) {
    if (n && __pz_room(lower, buf, 1) < n) __builtin_trap();
    long got = pread(fd, buf, n, off);
    if (got > 0) __pz_clear(lower, buf, got);
    return got;
}

long __pz_os_pwrite(int fd, const void *buf, unsigned long n, long off, void *lower) {
    if (n && __pz_room(lower, buf, 0) < n) __builtin_trap();
    return pwrite(fd, buf, n, off);
}

int __pz_os_fcntl(int fd, int cmd, va_list ap, void *al) {
    // Linux F_GETFD/F_GETFL take no argument. Only F_SETFD/F_SETFL,
    // F_DUPFD and F_DUPFD_CLOEXEC can consume an integer here.
    if (cmd == 1 || cmd == 3) return fcntl(fd, cmd, 0L);
    if (cmd == 0 || cmd == 2 || cmd == 4 || cmd == 1030)
        return fcntl(fd, cmd, (long)__pz_int_arg(ap, al));
    errno = 95;
    return -1;
}

int __pz_os___ftl_assert_fail(const char *expr, const char *file, int line,
                              void *el, void *fl) {
    __pz_string(el, expr);
    __pz_string(fl, file);
    return __ftl_assert_fail(expr, file, line);
}

// Copy a read-only C string into a permanent inline-header global object.
static char *__pz_dup_ro(const char *s, struct __pz_header **slot) {
    if (!*slot) {
        unsigned long len = strlen(s) + 1;
        struct __pz_header *h = calloc(1, sizeof *h + len);
        if (!h) __builtin_trap();
        char *dst = (char *)(h + 1);
        memcpy(dst, s, len);
        h->upper = dst + len;
        h->aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
        *slot = h;
    }
    return (char *)(*slot + 1);
}

// FTLC returns a literal from its 134-entry table or reuses one buffer
// for unknown errors. Each distinct string gets its own read-only inline header.
char *__pz_os_strerror(int error, void **result) {
    static struct __pz_header *messages[134];
    static struct {
        struct __pz_header h;
        char buf[sizeof __ftl_strerror_buf];
    } unknown;
    char *s = strerror(error);
    if (s == __ftl_strerror_buf) {
        unsigned long size = strlen(s) + 1;
        memcpy(unknown.buf, s, size);
        unknown.h.upper = unknown.buf + size;
        unknown.h.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
        *result = unknown.buf;
        return unknown.buf;
    }
    if ((unsigned)error >= sizeof messages / sizeof *messages) __builtin_trap();
    char *dst = __pz_dup_ro(s, &messages[error]);
    *result = dst;
    return dst;
}

void __pz_os_perror(const char *s, void *lower) {
    unsigned long n = s ? __pz_string(lower, s) : 0;
    if (n) {
        int saved = errno;
        __ftl_before_stderr();
        write(2, s, n);
        write(2, ": ", 2);
        errno = saved;
    }
    perror(0);
}

// The target-specific part of FTLC's runtime follows this file.
int mkfifo(const char *, unsigned);
int symlink(const char *, const char *);
int rename(const char *, const char *);
int chdir(const char *);
int chmod(const char *, unsigned);
long readlink(const char *, char *, unsigned long);
char *getcwd(char *, unsigned long);
char *realpath(const char *, char *);
int fstatat(int, const char *, struct stat *, int);
int faccessat(int, const char *, int, int);
int unlinkat(int, const char *, int);
int symlinkat(const char *, int, const char *);

// Check the entire destination before a system call can have side effects.
// Fixed-size results pass through private storage so a failed call changes
// neither the caller's bytes nor their shadow.
static void __pz_output(void *d, void *p, unsigned long n) {
    if (__pz_room(d, p, 1) < n) __builtin_trap();
}

static void __pz_commit(void *d, void *p, const void *src, unsigned long n) {
    memcpy(p, src, n);
    __pz_clear(d, p, n);
}

static int __pz_stat(int fd, const char *path, int flags, struct stat *st, void *d) {
    __pz_output(d, st, sizeof *st);
    struct stat result = {0};
    int status = path ? fstatat(fd, path, &result, flags) : fstat(fd, &result);
    if (!status) __pz_commit(d, st, &result, sizeof result);
    return status;
}

int __pz_os_fstat(int fd, struct stat *st, void *d) {
    return __pz_stat(fd, 0, 0, st, d);
}

int __pz_os_fstatat(int fd, const char *path, struct stat *st, int flags, void *pd, void *d) {
    __pz_string(pd, path);
    return __pz_stat(fd, path, flags, st, d);
}

int __pz_os_stat(const char *path, struct stat *st, void *pd, void *d) {
    return __pz_os_fstatat(-100, path, st, 0, pd, d);
}

int __pz_os_lstat(const char *path, struct stat *st, void *pd, void *d) {
    return __pz_os_fstatat(-100, path, st, 0x100, pd, d);
}

int __pz_os_faccessat(int fd, const char *path, int mode, int flags, void *d) {
    __pz_string(d, path);
    return faccessat(fd, path, mode, flags);
}

int __pz_os_unlinkat(int fd, const char *path, int flags, void *d) {
    __pz_string(d, path);
    return unlinkat(fd, path, flags);
}

int __pz_os_linkat(int fd, const char *a, int to, const char *b, int flags, void *ad, void *bd) {
    __pz_string(ad, a);
    __pz_string(bd, b);
    return linkat(fd, a, to, b, flags);
}

int __pz_os_symlinkat(const char *a, int fd, const char *b, void *ad, void *bd) {
    __pz_string(ad, a);
    __pz_string(bd, b);
    return symlinkat(a, fd, b);
}

static int __pz_temp(char *path, void *d, int dir) {
    unsigned long n = __pz_string(d, path);
    __pz_output(d, path, n + 1);
    // Even a failed attempt can replace the six trailing Xs.
    if (n >= 6 && !strcmp(path + n - 6, "XXXXXX")) __pz_clear(d, path + n - 6, 6);
    return __ftl_mktemp(path, dir, 0);
}

int __pz_os_mkstemp(char *path, void *d) {
    return __pz_temp(path, d, 0);
}

char *__pz_os_mkdtemp(char *path, void *d, void **result) {
    int status = __pz_temp(path, d, 1);
    *result = status ? 0 : d;
    return status ? 0 : path;
}

#define PZ_PATH(fn) int __pz_os_##fn(const char *path, void *d) { \
    __pz_string(d, path); return fn(path); }
PZ_PATH(remove)
PZ_PATH(unlink)
PZ_PATH(rmdir)
PZ_PATH(chdir)
PZ_PATH(chroot)
#undef PZ_PATH

#define PZ_MODE(fn, type) int __pz_os_##fn(const char *path, type mode, void *d) { \
    __pz_string(d, path); return fn(path, mode); }
PZ_MODE(mkdir, unsigned)
PZ_MODE(mkfifo, unsigned)
PZ_MODE(chmod, unsigned)
PZ_MODE(access, int)
PZ_MODE(creat, int)
#undef PZ_MODE

#define PZ_PATHS(fn) int __pz_os_##fn(const char *a, const char *b, void *ad, void *bd) { \
    __pz_string(ad, a); __pz_string(bd, b); return fn(a, b); }
PZ_PATHS(link)
PZ_PATHS(symlink)
PZ_PATHS(rename)
#undef PZ_PATHS

int __pz_os_mknod(const char *path, unsigned mode, unsigned long dev, void *d) {
    __pz_string(d, path);
    return mknod(path, mode, dev);
}

int __pz_os_fchmodat(int fd, const char *path, unsigned mode, int flags, void *d) {
    __pz_string(d, path);
    return fchmodat(fd, path, mode, flags);
}

int __pz_os_chown(const char *path, unsigned uid, unsigned gid, void *d) {
    __pz_string(d, path);
    return chown(path, uid, gid);
}

int __pz_os_lchown(const char *path, unsigned uid, unsigned gid, void *d) {
    __pz_string(d, path);
    return lchown(path, uid, gid);
}

// Keep the native DIR opaque. Each open directory owns an opaque zero-byte
// inline-header token and a read-only inline-header dirent buffer.
struct __pz_dir {
    struct __pz_header handle_h;
    DIR *dirp;
    struct __pz_header entry_h;
    struct dirent entry;
    struct __pz_dir *next;
};
static struct __pz_dir *__pz_dirs;

static DIR *__pz_register_dir(DIR *p, void **result) {
    *result = 0;
    if (!p) return 0;
    struct __pz_dir *dir = calloc(1, sizeof *dir);
    if (!dir) __builtin_trap();
    dir->handle_h.upper = &dir->dirp;
    dir->handle_h.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
    dir->dirp = p;
    dir->entry_h.upper = &dir->entry;
    dir->entry_h.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
    dir->next = __pz_dirs;
    __pz_dirs = dir;
    *result = &dir->dirp;
    return (DIR *)&dir->dirp;
}

DIR *__pz_os_opendir(const char *path, void *d, void **result) {
    __pz_string(d, path);
    return __pz_register_dir(opendir(path), result);
}

DIR *__pz_os_fdopendir(int fd, void **result) {
    return __pz_register_dir(fdopendir(fd), result);
}

static struct __pz_dir **__pz_find_dir(DIR *p, void *d) {
    struct __pz_dir **link = &__pz_dirs;
    while (*link && (void *)&(*link)->dirp != d) link = &(*link)->next;
    if (!*link || (void *)p != d) __builtin_trap();
    return link;
}

struct dirent *__pz_os_readdir(DIR *p, void *d, void **result) {
    struct __pz_dir *dir = *__pz_find_dir(p, d);
    struct dirent *e = readdir(dir->dirp);
    *result = 0;
    if (e) {
        // Native readdir copies only the variable-length kernel record.
        unsigned long n = strlen(e->d_name) + 1;
        dir->entry = *e;
        memset(dir->entry.d_name + n, 0, sizeof dir->entry - __builtin_offsetof(struct dirent, d_name) - n);
        dir->entry_h.upper = (char *)&dir->entry + sizeof dir->entry;
        *result = &dir->entry;
        return &dir->entry;
    }
    return 0;
}

int __pz_os_dirfd(DIR *p, void *d) {
    return dirfd((*__pz_find_dir(p, d))->dirp);
}

void __pz_os_rewinddir(DIR *p, void *d) {
    rewinddir((*__pz_find_dir(p, d))->dirp);
}

int __pz_os_closedir(DIR *p, void *d) {
    struct __pz_dir **link = __pz_find_dir(p, d);
    struct __pz_dir *dir = *link;
    *link = dir->next;
    DIR *real = dir->dirp;
    dir->dirp = 0;
    dir->handle_h.upper = &dir->dirp;
    dir->handle_h.aux |= PZ_FLAG_FREE;
    dir->entry_h.upper = &dir->entry;
    dir->entry_h.aux |= PZ_FLAG_FREE;
    return closedir(real);
}

long __pz_os_readlink(const char *path, char *buf, unsigned long n, void *pd, void *d) {
    __pz_string(pd, path);
    if (n) __pz_output(d, buf, n);
    long got = readlink(path, buf, n);
    if (got > 0) __pz_clear(d, buf, got);
    return got;
}

char *__pz_os_getcwd(char *buf, unsigned long n, void *d, void **result) {
    __pz_output(d, buf, n);
    char *p = getcwd(buf, n);
    if (p) __pz_clear(d, buf, __pz_string(d, buf) + 1);
    *result = p ? d : 0;
    return p;
}

char *__pz_os_realpath(const char *path, char *buf, void *pd, void *d, void **result) {
    __pz_string(pd, path);
    char tmp[4096];
    *result = 0;
    if (!realpath(path, tmp)) return 0;
    unsigned long n = strlen(tmp) + 1;
    __pz_output(d, buf, n);
    __pz_commit(d, buf, tmp, n);
    *result = d;
    return buf;
}

// Checked code cannot change environ. Give each value a stable read-only
// inline-header copy, excluding the name and '=' even when two lookups overlap.
char *__pz_os_getenv(const char *name, void *d, void **result) {
    static struct __pz_header **values;
    unsigned long n = __pz_string(d, name);
    *result = 0;
    if (!environ || !n || strchr(name, '=')) return 0;
    if (!values) {
        unsigned long count = 0;
        while (environ[count]) ++count;
        values = calloc(count + 1, sizeof *values);
        if (!values) __builtin_trap();
    }
    for (unsigned long i = 0; environ[i]; ++i) {
        char *s = environ[i];
        if (strncmp(s, name, n) || s[n] != '=') continue;
        char *dst = __pz_dup_ro(s + n + 1, &values[i]);
        *result = dst;
        return dst;
    }
    return 0;
}

// A vector needs an in-bounds null sentinel and a checked string for
// every non-null element, including when argv starts inside an array.
static void __pz_vector(char *const *v, void *d) {
    unsigned long count = __pz_room(d, v, 0) / sizeof *v;
    unsigned long off = (unsigned long)v - (unsigned long)d;
    if (off % 8) __builtin_trap();
    struct __pz_header *h = (struct __pz_header *)d - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    for (unsigned long i = 0; i < count; ++i) {
        if (!v[i]) return;
        if (!shadow) __builtin_trap();
        __pz_string(__pz_unbox(shadow[off / 8 + i]), v[i]);
    }
    __builtin_trap();
}

#define PZ_EXEC(fn) int __pz_os_##fn(const char *path, char *const *args, void *pd, void *ad) { \
    __pz_string(pd, path); __pz_vector(args, ad); return fn(path, args); }
PZ_EXEC(execv)
PZ_EXEC(execvp)

#define PZ_EXEC_ENV(fn) int __pz_os_##fn(const char *path, char *const *args, char *const *env, \
    void *pd, void *ad, void *ed) { \
    __pz_string(pd, path); __pz_vector(args, ad); __pz_vector(env, ed); return fn(path, args, env); }
PZ_EXEC_ENV(execve)
PZ_EXEC_ENV(execvpe)

long __pz_os_times(struct tms *out, void *d) {
    struct tms tmp;
    if (out) __pz_output(d, out, sizeof tmp);
    long t = times(&tmp);
    if (out && t != -1) __pz_commit(d, out, &tmp, sizeof tmp);
    return t;
}

int __pz_os_uname(void *out, void *d) {
    char tmp[6 * 65] = {0};
    __pz_output(d, out, sizeof tmp);
    int status = __ftl_sysret(__builtin_syscall(__FTL_NR_uname, (long)tmp));
    if (!status) __pz_commit(d, out, tmp, sizeof tmp);
    return status;
}

int __pz_os_pipe(int *fds, void *d) {
    int pair[2];
    __pz_output(d, fds, sizeof pair);
    int status = pipe(pair);
    if (!status) __pz_commit(d, fds, pair, sizeof pair);
    return status;
}

int __pz_os_waitpid(int pid, int *status, int options, void *d) {
    int value;
    if (status) __pz_output(d, status, sizeof value);
    int child = waitpid(pid, &value, options);
    if (child > 0 && status) __pz_commit(d, status, &value, sizeof value);
    return child;
}

int __pz_os_wait(int *status, void *d) {
    return __pz_os_waitpid(-1, status, 0, d);
}

int __pz_os_utime(const char *path, const struct utimbuf *times, void *pd, void *td) {
    __pz_string(pd, path);
    if (times && __pz_room(td, times, 0) < sizeof *times) __builtin_trap();
    return utime(path, times);
}

long __pz_os_time(long *out, void *d) {
    if (out) __pz_output(d, out, sizeof *out);
    long value = time(0);
    if (out && value != -1) __pz_commit(d, out, &value, sizeof value);
    return value;
}

int __pz_os_clock_gettime(int id, struct timespec *out, void *d) {
    struct timespec ts;
    __pz_output(d, out, sizeof ts);
    int status = clock_gettime(id, &ts);
    if (!status) __pz_commit(d, out, &ts, sizeof ts);
    return status;
}

int __pz_os_nanosleep(const long *req, long *rem, void *rd, void *md) {
    long left[2];
    if (__pz_room(rd, req, 0) < sizeof left) __builtin_trap();
    if (rem) __pz_output(md, rem, sizeof left);
    int status = nanosleep(req, rem ? left : 0);
    if (status && errno == 4 && rem) __pz_commit(md, rem, left, sizeof left);
    return status;
}

int __pz_os_gettimeofday(struct timeval *tv, void *tz, void *td, void *zd) {
    struct timeval now;
    int zone[2];
    if (tv) __pz_output(td, tv, sizeof now);
    if (tz) __pz_output(zd, tz, sizeof zone);
    int status = gettimeofday(tv ? &now : 0, tz ? zone : 0);
    if (!status && tv) __pz_commit(td, tv, &now, sizeof now);
    if (!status && tz) __pz_commit(zd, tz, zone, sizeof zone);
    return status;
}

int __pz_os_utimensat(int fd, const char *path, const struct timespec *ts, int flags,
                      void *pd, void *td) {
    __pz_string(pd, path);
    if (ts && __pz_room(td, ts, 0) < 2 * sizeof *ts) __builtin_trap();
    return utimensat(fd, path, ts, flags);
}

int __pz_os_utimes(const char *path, const struct timeval *tv, void *pd, void *td) {
    __pz_string(pd, path);
    if (tv && __pz_room(td, tv, 0) < 2 * sizeof *tv) __builtin_trap();
    return utimes(path, tv);
}

int __pz_os_futimens(int fd, const struct timespec *ts, void *td) {
    if (ts && __pz_room(td, ts, 0) < 2 * sizeof *ts) __builtin_trap();
    return futimens(fd, ts);
}

// FTLC returns literals for locale names and UTC, and a fixed table of
// abbreviations for local time. Copy each distinct string into a permanent
// read-only inline-header object so old pointers stay valid across calls.
static char *__pz_literal(const char *s) {
    static struct { const char *orig; struct __pz_header *h; } strings[256 + 8];
    if (!s) return 0;
    for (int i = 0; i < (int)(sizeof strings / sizeof *strings); ++i) {
        if (strings[i].orig && strings[i].orig != s) continue;
        strings[i].orig = s;
        return __pz_dup_ro(s, &strings[i].h);
    }
    __builtin_trap();
}

char *__pz_os_setlocale(int cat, const char *name, void *d, void **result) {
    if (name) __pz_string(d, name);
    char *s = __pz_literal(setlocale(cat, name));
    *result = s;
    return s;
}

struct lconv *__pz_os_localeconv(void **result) {
    static struct {
        struct __pz_header h;
        struct lconv lc;
    } out;
    static void *shadow[(sizeof(struct lconv) + 7) / 8];
    struct lconv *lc = localeconv();
    // The first ten members are strings. The rest are single bytes.
    _Static_assert(__builtin_offsetof(struct lconv, int_frac_digits) == 80, "lconv layout");
    out.lc = *lc;
    for (int i = 0; i < 10; ++i) {
        char *copy = __pz_literal(((char **)lc)[i]);
        ((char **)&out.lc)[i] = copy;
        shadow[i] = copy;
    }
    out.h.upper = &out.lc + 1;
    out.h.aux = (unsigned long)shadow | PZ_FLAG_GLOBAL | PZ_FLAG_READONLY | PZ_FLAG_GLOB_AUX;
    *result = &out.lc;
    return &out.lc;
}

static unsigned long __pz_zone_slot(void *d, const struct tm *tm) {
    unsigned long off = (unsigned long)&tm->tm_zone - (unsigned long)d;
    if (off % 8) __builtin_trap();
    return off / 8;
}

static void __pz_export_tm(void *d, struct tm *out, struct tm *tmp) {
    unsigned long slot = __pz_zone_slot(d, out);
    struct __pz_header *h = (struct __pz_header *)d - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    if (!shadow) shadow = (void **)(__pz_gc_ensure_aux(__pz_thread_get(), h) & PZ_ADDR_MASK);
    char *zone = __pz_literal(tmp->tm_zone);
    tmp->tm_zone = zone;
    __pz_commit(d, out, tmp, sizeof *tmp);
    if (zone && *__pz_marking_ptr) __pz_gc_store_barrier(__pz_thread_get(), zone);
    shadow[slot] = zone;
}

#define PZ_CALENDAR(fn) \
struct tm *__pz_os_##fn##_r(const long *t, struct tm *out, void *td, \
                            void *d, void **result) { \
    struct tm tmp = {0}; \
    if (__pz_room(td, t, 0) < sizeof *t) __builtin_trap(); \
    __pz_output(d, out, sizeof tmp); \
    *result = 0; \
    if (!fn##_r(t, &tmp)) return 0; \
    __pz_export_tm(d, out, &tmp); \
    *result = d; \
    return out; \
} \
struct tm *__pz_os_##fn(const long *t, void *td, void **result) { \
    return __pz_os_##fn##_r(t, &__pz_cal.tm, td, &__pz_cal.tm, result); \
}
PZ_CALENDAR(localtime)
PZ_CALENDAR(gmtime)

static long __pz_normalize(struct tm *tm, void *d, int utc) {
    __pz_output(d, tm, sizeof *tm);
    struct tm tmp = *tm;
    // Only export a pointer written by libc, including on overflow.
    tmp.tm_zone = 0;
    long t = utc ? timegm(&tmp) : mktime(&tmp);
    if (tmp.tm_zone) __pz_export_tm(d, tm, &tmp);
    return t;
}
long __pz_os_timegm(struct tm *tm, void *d) { return __pz_normalize(tm, d, 1); }
long __pz_os_mktime(struct tm *tm, void *d) { return __pz_normalize(tm, d, 0); }

char *__pz_os_strptime(const char *s, const char *fmt, struct tm *tm, void *sd,
                       void *fd, void *d, void **result) {
    __pz_string(sd, s);
    __pz_string(fd, fmt);
    __pz_output(d, tm, sizeof *tm);
    struct tm tmp = *tm;
    tmp.tm_zone = 0;
    char *end = strptime(s, fmt, &tmp);
    *result = end ? sd : 0;
    if (end && tmp.tm_zone) __pz_export_tm(d, tm, &tmp);
    else if (end) __pz_commit(d, tm, &tmp, __builtin_offsetof(struct tm, tm_zone));
    return end;
}

unsigned long __pz_os_strftime(char *out, unsigned long n, const char *fmt, const struct tm *tm,
                               void *od, void *fd, void *d) {
    __pz_string(fd, fmt);
    if (__pz_room(d, tm, 0) < sizeof *tm) __builtin_trap();
    if (tm->tm_zone) {
        struct __pz_header *h = (struct __pz_header *)d - 1;
        void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
        __pz_string(shadow ? __pz_unbox(shadow[__pz_zone_slot(d, tm)]) : 0, tm->tm_zone);
    }
    if (!n) return 0;
    __pz_output(od, out, n);
    // The destination might overlap the format or the zone string.
    char *buf = malloc(n);
    if (!buf) return 0;
    unsigned long len = strftime(buf, n, fmt, tm);
    if (len || !*fmt) __pz_commit(od, out, buf, len + 1);
    free(buf);
    return len;
}

// A native handler can interrupt the collector or a shadow store. It only
// records a number. Checked callbacks run with ordinary roots and dispatch.
static volatile int __pz_pending[65];
static void __pz_note(int sig) { __pz_pending[sig] = 1; }

static int __pz_install(int sig, int kind) {
    // Only defer notification signals. In particular, never return from a
    // synchronous fault to the instruction that caused it.
    if (kind == 2 && sig != 10 && sig != 12 && sig != 14 && sig != 17) {
        errno = 95;
        return -1;
    }
    __sighandler_t old = signal(sig, kind == 2 ? __pz_note : kind ? SIG_IGN : SIG_DFL);
    if (old == SIG_ERR) return -1;
    if (kind != 2) __pz_pending[sig] = 0;
    return old == SIG_DFL ? 0 : old == SIG_IGN ? 1 : 2;
}

static int __pz_take(void) {
    for (int i = 1; i <= 64; ++i) {
        if (!__pz_pending[i]) continue;
        __pz_pending[i] = 0;
        return i;
    }
    return 0;
}

static struct {
    __sighandler_t handlers[65];
    int busy;
} __pz_signals;

static void __pz_checked_deliver(void) {
    if (__pz_signals.busy) return;
    __pz_signals.busy = 1;
    int saved = errno, sig;
    while ((sig = __pz_take())) {
        __sighandler_t h = __pz_signals.handlers[sig];
        if (h != SIG_DFL && h != SIG_IGN) h(sig);
    }
    errno = saved;
    __pz_signals.busy = 0;
}

__sighandler_t __pz_checked_signal(int sig, __sighandler_t h) {
    __pz_checked_deliver();
    if (h == SIG_ERR) { errno = 22; return SIG_ERR; }
    int old = __pz_install(sig, h == SIG_DFL ? 0 : h == SIG_IGN ? 1 : 2);
    if (old < 0) return SIG_ERR;
    __sighandler_t prev = __pz_signals.handlers[sig];
    __pz_signals.handlers[sig] = h;
    return old == 0 ? SIG_DFL : old == 1 ? SIG_IGN : prev;
}

static int __pz_raise(int sig) { return raise(sig); }
static int __pz_kill(int pid, int sig) { return kill(pid, sig); }
static unsigned __pz_sleep(unsigned seconds) { return sleep(seconds); }

int sigprocmask(int, const sigset_t *, sigset_t *);
int sigsuspend(const sigset_t *);
int __pz_os_fork(void) {
    // Children inherit dispositions but start without pending signals.
    sigset_t mask, old;
    sigfillset(&mask);
    if (sigprocmask(0, &mask, &old)) return -1;
    int pid = __pz_gc_fork();
    if (!pid) for (int i = 1; i <= 64; ++i) __pz_pending[i] = 0;
    sigprocmask(2, &old, 0);
    return pid;
}

static int __pz_pause(void) {
    // Block delivery between checking the flags and entering sigsuspend.
    sigset_t mask, old;
    sigfillset(&mask);
    if (sigprocmask(0, &mask, &old)) return -1;
    int i = 1;
    while (i <= 64 && !__pz_pending[i]) ++i;
    if (i > 64) sigsuspend(&old);
    sigprocmask(2, &old, 0);
    errno = 4;
    return -1;
}

int __pz_checked_pause(void) {
    int status = __pz_pause();
    __pz_checked_deliver();
    return status;
}

int __pz_checked_raise(int sig) {
    int status = __pz_raise(sig);
    __pz_checked_deliver();
    return status;
}

int __pz_checked_kill(int pid, int sig) {
    int status = __pz_kill(pid, sig);
    __pz_checked_deliver();
    return status;
}

unsigned __pz_checked_sleep(unsigned seconds) {
    __pz_checked_deliver();
    unsigned left = __pz_sleep(seconds);
    __pz_checked_deliver();
    return left;
}

int __pz_os_setvbuf(FILE *fp, char *buf, int mode, unsigned long size,
                    void *fd, void *bd) {
    (void)fd;
    if ((unsigned long)fp - 1 >= 256) __builtin_trap();
    // FTLC uses the size hint but never retains the caller's buffer.
    if (buf && size && mode == 0) __pz_output(bd, buf, size);
    return setvbuf(fp, buf, mode, size);
}

void __pz_os_setbuf(FILE *fp, char *buf, void *fd, void *bd) {
    __pz_os_setvbuf(fp, buf, buf ? 0 : 2, 8192, fd, bd);
}

FILE *__pz_os_tmpfile(void **result) {
    *result = 0;
    return tmpfile();
}

FILE *__pz_os_fdopen(int fd, const char *mode, void *md, void **result) {
    __pz_string(md, mode);
    *result = 0;
    if (fd >= 256) { errno = 24; return 0; }
    return fdopen(fd, mode);
}

FILE *__pz_os_fopen(const char *path, const char *mode, void *pd,
                    void *md, void **result) {
    __pz_string(pd, path);
    __pz_string(md, mode);
    *result = 0;
    FILE *fp = fopen(path, mode);
    // FTLC can also open write-only streams outside its stream table.
    if ((unsigned long)fp > 256) return __ftl_no_stream(fileno(fp));
    return fp;
}

FILE *__pz_os_freopen(const char *path, const char *mode, FILE *fp,
                      void *pd, void *md, void *fd, void **result) {
    (void)fd;
    if (path) __pz_string(pd, path);
    __pz_string(md, mode);
    if ((unsigned long)fp - 1 >= 256) __builtin_trap();
    *result = 0;
    FILE *out = freopen(path, mode, fp);
    if ((unsigned long)out > 256) return __ftl_no_stream(fileno(out));
    return out;
}

double __pz_os_frexp(double x, int *exp, void *d) {
    int e;
    __pz_output(d, exp, sizeof e);
    double r = frexp(x, &e);
    __pz_commit(d, exp, &e, sizeof e);
    return r;
}

int __pz_os_system(const char *cmd, void *d) {
    if (cmd) __pz_string(d, cmd);
    return system(cmd);
}

char *__pz_os_tmpnam(char *buf, void *d, void **result) {
    char tmp[sizeof __pz_tmpnam.buf];
    if (buf) __pz_output(d, buf, sizeof tmp);
    *result = 0;
    if (!tmpnam(tmp)) return 0;
    unsigned long n = strlen(tmp) + 1;
    if (buf) {
        __pz_commit(d, buf, tmp, n);
        *result = d;
        return buf;
    }
    __pz_commit(__pz_tmpnam.buf, __pz_tmpnam.buf, tmp, n);
    *result = __pz_tmpnam.buf;
    return __pz_tmpnam.buf;
}

unsigned long __pz_file(void *p, unsigned long width, unsigned long count, FILE *fp,
                        void *d, int input) {
    if (!width || !count) return 0;
    if (count > __pz_room(d, p, input) / width) __builtin_trap();
    if (!input) return fwrite(p, width, count, fp);
    // A partial last element changes bytes even though fread omits it
    // from the returned element count. Ask for bytes, then divide.
    unsigned long got = fread(p, 1, width * count, fp);
    __pz_clear(d, p, got);
    return got / width;
}

// Capture the output in FTLC's private string. No native formatter sees
// the destination, even for sprintf where the source has no size argument.
_Static_assert(sizeof(struct __ftl_fprint_save) == 32, "update the formatter slot in pizlo.cpp");
void __pz_begin(struct __ftl_fprint_save *save) { __ftl_fprint_open(save); }

int __pz_finish(struct __ftl_fprint_save *save, char *p, unsigned long n, void *d) {
    __ftl_cap = save->cap;
    unsigned long len = __ftl_slen(&save->t);
    if (n) {
        unsigned long k = len < n ? len : n - 1;
        if (k >= __pz_room(d, p, 1)) __builtin_trap();
        memcpy(p, __ftl_sdata(&save->t), k);
        p[k] = 0;
        __pz_clear(d, p, k + 1);
    }
    __ftl_str_free(&save->t);
    return __ftl_fmt_count(len);
}

// These scalar routines go through the same IR pass as application code.
// They need no knowledge of descriptors and never read past a terminator.
unsigned long __pz_checked_strlen(const char *s) {
    unsigned long n = 0;
    while (s[n]) ++n;
    return n;
}

int __pz_checked_strcmp(const char *a, const char *b) {
    for (;;) {
        unsigned char x = *a++, y = *b++;
        if (!x || x != y) return x - y;
    }
}

int __pz_checked_strncmp(const char *a, const char *b, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) {
        unsigned char x = a[i], y = b[i];
        if (!x || x != y) return x - y;
    }
    return 0;
}

unsigned long __pz_checked_strnlen(const char *s, unsigned long n) {
    unsigned long i = 0;
    while (i < n && s[i]) ++i;
    return i;
}

void *__pz_checked_memchr(const void *p, int c, unsigned long n) {
    const unsigned char *s = p;
    for (unsigned long i = 0; i < n; ++i)
        if (s[i] == (unsigned char)c) return (void *)(s + i);
    return 0;
}

char *__pz_checked_strchr(const char *s, int c) {
    while (*s && *s != (char)c) ++s;
    return *s == (char)c ? (char *)s : 0;
}

char *__pz_checked_strrchr(const char *s, int c) {
    char *last = 0;
    do {
        if (*s == (char)c) last = (char *)s;
    } while (*s++);
    return last;
}

char *__pz_checked___xpg_basename(char *p) {
    if (!p || !*p) return (char *)".";
    unsigned long n = __pz_checked_strlen(p);
    while (n > 1 && p[n - 1] == '/') p[--n] = 0;
    char *s = __pz_checked_strrchr(p, '/');
    return s && s[1] ? s + 1 : p;
}

char *__pz_checked_dirname(char *p) {
    unsigned long n = p ? __pz_checked_strlen(p) : 0;
    while (n > 1 && p[n - 1] == '/') --n;
    while (n && p[n - 1] != '/') --n;
    if (!n) return (char *)".";
    while (n > 1 && p[n - 1] == '/') --n;
    p[n] = 0;
    return p;
}

int __pz_checked_strncasecmp(const char *a, const char *b, unsigned long n) {
    while (n--) {
        int x = tolower((unsigned char)*a++), y = tolower((unsigned char)*b++);
        if (!x || x != y) return x - y;
    }
    return 0;
}

int __pz_checked_strcasecmp(const char *a, const char *b) {
    return __pz_checked_strncasecmp(a, b, ~0UL);
}

char *__pz_checked_strstr(const char *s, const char *needle) {
    unsigned long n = __pz_checked_strlen(needle);
    if (!n) return (char *)s;
    while (*s) {
        if (!__pz_checked_strncmp(s, needle, n)) return (char *)s;
        ++s;
    }
    return 0;
}

unsigned long __pz_checked_strspn(const char *s, const char *set) {
    unsigned long i = 0;
    while (s[i] && __pz_checked_strchr(set, s[i])) ++i;
    return i;
}

unsigned long __pz_checked_strcspn(const char *s, const char *set) {
    unsigned long i = 0;
    while (s[i] && !__pz_checked_strchr(set, s[i])) ++i;
    return i;
}

char *__pz_checked_strpbrk(const char *s, const char *set) {
    s += __pz_checked_strcspn(s, set);
    return *s ? (char *)s : 0;
}

char *__pz_checked_strcpy(char *d, const char *s) {
    char *p = d;
    while ((*p++ = *s++)) {}
    return d;
}

char *__pz_checked_strcat(char *d, const char *s) {
    __pz_checked_strcpy(d + __pz_checked_strlen(d), s);
    return d;
}

char *__pz_checked_strncpy(char *d, const char *s, unsigned long n) {
    unsigned long i = 0;
    for (; i < n && s[i]; ++i) d[i] = s[i];
    for (; i < n; ++i) d[i] = 0;
    return d;
}

char *__pz_checked_strncat(char *d, const char *s, unsigned long n) {
    char *p = d + __pz_checked_strlen(d);
    while (n-- && *s) *p++ = *s++;
    *p = 0;
    return d;
}

char *__pz_checked_strndup(const char *s, unsigned long n) {
    n = __pz_checked_strnlen(s, n);
    char *p = malloc(n + 1);
    if (p) {
        __pz_checked_strncpy(p, s, n);
        p[n] = 0;
    }
    return p;
}

char *__pz_checked_strdup(const char *s) {
    return __pz_checked_strndup(s, ~0UL);
}

char *__pz_checked_strtok_r(char *s, const char *delim, char **save) {
    if (!s) s = *save;
    if (!s) return 0;
    s += __pz_checked_strspn(s, delim);
    char *end = s + __pz_checked_strcspn(s, delim);
    if (*end) *end++ = 0;
    *save = end;
    return *s ? s : 0;
}

static char *__pz_token;
char *__pz_checked_strtok(char *s, const char *delim) {
    return __pz_checked_strtok_r(s, delim, &__pz_token);
}

int __pz_checked_puts(const char *s) {
    unsigned long n = __pz_checked_strlen(s);
    __ftl_put_str(s, n);
    __ftl_put_char('\n');
    return n < 0x7fffffffUL ? (int)n + 1 : 0x7fffffff;
}

int __pz_checked_fputs(const char *s, FILE *fp) {
    unsigned long n = __pz_checked_strlen(s);
    return fwrite(s, 1, n, fp) == n ? 1 : -1;
}

char *__pz_checked_fgets(char *p, int n, FILE *fp) {
    if (n <= 0) return 0;
    int i = 0;
    while (i < n - 1) {
        int c = fgetc(fp);
        if (c < 0) {
            if (!i || ferror(fp)) return 0;
            break;
        }
        p[i++] = (char)c;
        if (c == '\n') break;
    }
    p[i] = 0;
    return p;
}

// Both output parameters can belong to the caller or to different heap
// objects. Keep the old buffer reachable until realloc succeeds.
long __pz_checked_getdelim(char **line, unsigned long *capacity, int delim, FILE *fp) {
    char *buf = *line;
    unsigned long n = 0, size = buf ? *capacity : 0;
    for (;;) {
        if (size < n + 2) {
            if (size > 0x7fffffffffffffffUL / 2) return -1;
            size = size < 128 ? 128 : size * 2;
            buf = realloc(buf, size);
            if (!buf) return -1;
            *line = buf;
            *capacity = size;
        }
        int c = fgetc(fp);
        if (c < 0) {
            if (!n || ferror(fp)) return -1;
            break;
        }
        buf[n++] = (char)c;
        if (c == (unsigned char)delim) break;
    }
    buf[n] = 0;
    return (long)n;
}

long __pz_checked_getline(char **line, unsigned long *capacity, FILE *fp) {
    return __pz_checked_getdelim(line, capacity, '\n', fp);
}

void __pz_checked_format(const char *s) {
    if (!s) s = "(null)";
    __ftl_put_str(s, __pz_checked_strlen(s));
}

void __pz_checked_text(const char *s, int width, int flags, int prec) {
    if (!s) s = prec < 0 || prec >= 6 ? "(null)" : "";
    long n = __pz_checked_strnlen(s, prec < 0 ? ~0UL : (unsigned long)prec);
    if (!(flags & 1)) __ftl_pad(' ', width - n);
    __ftl_put_str(s, n);
    if (flags & 1) __ftl_pad(' ', width - n);
}

// FTLC packs variadic arguments in eight-byte slots. Read them here, where
// the pass checks the packet and recovers the shadow of each string pointer.
// Only scalar conversions go to the native formatter.
static int __pz_checked_decimal(const char **p) {
    long n = 0;
    while (**p >= '0' && **p <= '9') {
        n = 10 * n + *(*p)++ - '0';
        if (n > 0x7fffffff) abort();
    }
    return (int)n;
}

static void __pz_checked_render(const char *fmt, va_list ap) {
    while (*fmt) {
        if (*fmt != '%') { __ftl_put_char(*fmt++); continue; }
        ++fmt;
        if (*fmt == '%') { ++fmt; __ftl_put_char('%'); continue; }
        int flags = 0;
        for (;; ++fmt) {
            if (*fmt == '-') flags |= 1;
            else if (*fmt == '0') flags |= 2;
            else if (*fmt == '+') flags |= 4;
            else if (*fmt == ' ') flags |= 8;
            else if (*fmt == '#') flags |= 256;
            else break;
        }
        int width = *fmt == '*' ? (++fmt, va_arg(ap, int)) : __pz_checked_decimal(&fmt);
        if (width == -2147483647 - 1) abort();
        if (width < 0) { flags |= 1; width = -width; }
        int prec = -1;
        if (*fmt == '.') {
            ++fmt;
            prec = *fmt == '*' ? (++fmt, va_arg(ap, int)) : __pz_checked_decimal(&fmt);
            if (prec < 0) prec = -1;
        }
        int bytes = 4;
        if (*fmt == 'h') {
            ++fmt;
            bytes = *fmt == 'h' ? (++fmt, 1) : 2;
        } else if (*fmt == 'l' || *fmt == 'z' || *fmt == 't' || *fmt == 'j') {
            if (*fmt++ == 'l' && *fmt == 'l') ++fmt;
            bytes = 8;
        }
        int c = *fmt++;
        if (c == 's' && bytes == 4) __pz_checked_text(va_arg(ap, char *), width, flags, prec);
        else if (c == 'c' && bytes == 4) __ftl_put_fmt_char(va_arg(ap, int), width, flags);
        else if (c == 'p') __ftl_put_fmt_ptr((long)va_arg(ap, void *), width, flags);
        else if (c == 'd' || c == 'i') {
            long v = va_arg(ap, long);
            if (bytes == 1) v = (signed char)v;
            if (bytes == 2) v = (short)v;
            if (bytes == 4) v = (int)v;
            __ftl_put_fmt_int(v, width, flags, prec);
        } else if (c == 'u' || c == 'x' || c == 'X' || c == 'o') {
            unsigned long v = va_arg(ap, unsigned long);
            if (bytes == 1) v = (unsigned char)v;
            if (bytes == 2) v = (unsigned short)v;
            if (bytes == 4) v = (unsigned int)v;
            int radix = c == 'x' ? 32 : c == 'X' ? 96 : c == 'o' ? 128 : 0;
            __ftl_put_fmt_int((long)v, width, (flags & ~12) | 16 | radix, prec);
        } else if (c == 'a' || c == 'A') {
            __ftl_put_fmt_hexf(va_arg(ap, double), width, flags, prec, c == 'A');
        } else if (c && __pz_checked_strchr("fFeEgG", c)) {
            __ftl_put_fmt_f64(va_arg(ap, double), width, flags | (c < 'a' ? 64 : 0), prec, c | 32);
        } else abort();
    }
}

int __pz_checked_vfprintf(FILE *fp, const char *fmt, va_list ap) {
    struct __ftl_fprint_save save;
    __ftl_fprint_open(&save);
    __pz_checked_render(fmt, ap);
    return __ftl_fprint_close(&save, fp);
}

int __pz_checked_vprintf(const char *fmt, va_list ap) {
    return __pz_checked_vfprintf(stdout, fmt, ap);
}

int __pz_checked_vsnprintf(char *p, unsigned long n, const char *fmt, va_list ap) {
    struct __ftl_sink_save save;
    __ftl_sink_open(&save, p, n);
    __pz_checked_render(fmt, ap);
    return __ftl_sink_close(&save);
}

int __pz_checked_vsprintf(char *p, const char *fmt, va_list ap) {
    return __pz_checked_vsnprintf(p, ~0UL, fmt, ap);
}

// Look ahead only when the conversion needs another byte. In particular,
// scanning a character from a pipe must not wait for a second character.
struct __pz_input {
    FILE *fp;
    const char *s;
    int next;
};

static int __pz_checked_peek(struct __pz_input *in) {
    if (in->next == -2) {
        if (in->fp) in->next = fgetc(in->fp);
        else in->next = *in->s ? (unsigned char)*in->s++ : -1;
    }
    return in->next;
}

static int __pz_checked_scan(FILE *fp, const char *s, const char *fmt, va_list ap) {
    struct __pz_input in = {fp, s, -2};
    int assigned = 0;
    while (*fmt) {
        int c = (unsigned char)*fmt++;
        if (isspace(c)) {
            while (isspace(__pz_checked_peek(&in))) in.next = -2;
            continue;
        }
        if (c != '%' || *fmt == '%') {
            if (c == '%') ++fmt;
            if (__pz_checked_peek(&in) < 0) return assigned ? assigned : -1;
            if (in.next != c) break;
            in.next = -2;
            continue;
        }
        int skip = *fmt == '*';
        if (skip) ++fmt;
        int width = __pz_checked_decimal(&fmt);
        int wide = *fmt == 'l';
        if (wide) ++fmt;
        c = *fmt++;
        if (c != 'c') while (isspace(__pz_checked_peek(&in))) in.next = -2;
        if (__pz_checked_peek(&in) < 0) return assigned ? assigned : -1;
        if (!width) width = c == 'c' ? 1 : 0x7fffffff;
        if (!wide && (c == 's' || c == 'c')) {
            char *p = skip ? 0 : va_arg(ap, char *);
            int n = 0;
            while (n < width && __pz_checked_peek(&in) >= 0) {
                if (c == 's' && isspace(in.next)) break;
                if (!skip) p[n] = (char)in.next;
                ++n;
                in.next = -2;
            }
            if (!skip && c == 's') p[n] = 0;
        } else if (c == 'd' || c == 'u') {
            int neg = in.next == '-';
            if (neg || in.next == '+') { in.next = -2; --width; }
            if (!width || !isdigit(__pz_checked_peek(&in))) break;
            unsigned long v = 0;
            while (width-- && isdigit(__pz_checked_peek(&in))) {
                v = 10 * v + (in.next - '0');
                in.next = -2;
            }
            if (neg) v = 0UL - v;
            if (!skip) {
                if (wide && c == 'd') *va_arg(ap, long *) = (long)v;
                else if (wide) *va_arg(ap, unsigned long *) = v;
                else if (c == 'd') *va_arg(ap, int *) = (int)v;
                else *va_arg(ap, unsigned int *) = (unsigned int)v;
            }
        } else abort();
        if (!skip) ++assigned;
    }
    if (fp && in.next >= 0) ungetc(in.next, fp);
    return assigned;
}

int __pz_checked_vsscanf(const char *s, const char *fmt, va_list ap) {
    return __pz_checked_scan(0, s, fmt, ap);
}

int __pz_checked_vfscanf(FILE *fp, const char *fmt, va_list ap) {
    return __pz_checked_scan(fp, 0, fmt, ap);
}

int __pz_checked_vscanf(const char *fmt, va_list ap) {
    return __pz_checked_scan(stdin, 0, fmt, ap);
}
