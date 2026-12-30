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
    if (h->aux & PZ_FLAG_GLOBAL) __builtin_trap();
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
    struct __pz_handler *saved_alloca;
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
static struct __pz_handler *__pz_alloca_top;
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

// Object emission replaces these bodies with calls into the FUGC shim.
int __pz_fugc_create(unsigned long id) { __builtin_trap(); }
void __pz_fugc_join(unsigned long id) { __builtin_trap(); }
unsigned long __pz_fugc_self(void) { __builtin_trap(); }
const int *__pz_fugc_gate(void) { __builtin_trap(); }
void __pz_fugc_poll(struct __pz_thread *t, const struct __pz_origin *origin) { __builtin_trap(); }
long __pz_fugc_syscall(long nr, long a, long b, long c, long d, long e, long f) { __builtin_trap(); }
int __pz_fugc_wait(unsigned long addr, int value, int clock, long sec, long nsec) { __builtin_trap(); }
void __pz_fugc_wake(unsigned long addr, int n) { __builtin_trap(); }
void *__pz_fugc_tls(unsigned long offset) { __builtin_trap(); }
void *__pz_fugc_malloc(unsigned long n) { __builtin_trap(); }
void *__pz_fugc_calloc(unsigned long n, unsigned long width) { __builtin_trap(); }
void *__pz_fugc_realloc(void *p, unsigned long n) { __builtin_trap(); }
void __pz_fugc_free(void *p) { __builtin_trap(); }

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
        __pz_fugc_wait((unsigned long)&m->__lock, 2, -1, 0, 0);
    }
    return __pz_checked_mutex_claim(m, me);
}
int __pz_checked_pthread_mutex_unlock(pthread_mutex_t *m) {
    if (__atomic_load_n(&m->__owner, __ATOMIC_RELAXED) != (long)__pz_fugc_self() + 1) return 1;
    if (--m->__count) return 0;
    __atomic_store_n(&m->__owner, 0, __ATOMIC_RELAXED);
    if (__atomic_exchange_n(&m->__lock, 0, __ATOMIC_RELEASE) == 2) __pz_fugc_wake((unsigned long)&m->__lock, 1);
    return 0;
}
int __pz_checked_pthread_mutex_destroy(pthread_mutex_t *m) { return m->__lock ? 16 : 0; }

// The native bridge only sees slot numbers. Checked stores keep the callback,
// argument and result in a registered global until join consumes the result.
static struct {
    pthread_mutex_t lock;
    struct {
        void *(*run)(void *);
        void *value;
        int busy;
    } slots[256];
    void **keys[128];
    void (*destroy[128])(void *);
} __pz_workers;

// Keep each key's values in checked memory so collection sees their capabilities.
int __pz_checked_pthread_key_create(pthread_key_t *key, void (*destroy)(void *)) {
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    int rc = 11;
    for (unsigned k = 0; k < 128; ++k) {
        if (__pz_workers.keys[k]) continue;
        __pz_workers.keys[k] = calloc(256, sizeof(void *));
        __pz_workers.destroy[k] = destroy;
        if (__pz_workers.keys[k]) { *key = k; rc = 0; }
        break;
    }
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    return rc;
}
int __pz_checked_pthread_key_delete(pthread_key_t k) {
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    void **values = k < 128 ? __pz_workers.keys[k] : 0;
    if (values) __pz_workers.keys[k] = 0;
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    if (!values) return 22;
    free(values);
    return 0;
}
int __pz_checked_pthread_setspecific(pthread_key_t k, const void *value) {
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    void **values = k < 128 ? __pz_workers.keys[k] : 0;
    if (values) values[__pz_fugc_self()] = (void *)value;
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    return values ? 0 : 22;
}
void *__pz_checked_pthread_getspecific(pthread_key_t k) {
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    void **values = k < 128 ? __pz_workers.keys[k] : 0;
    void *value = values ? values[__pz_fugc_self()] : 0;
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    return value;
}
int __pz_checked_pthread_once(pthread_once_t *flag, void (*init)(void)) {
    for (;;) {
        int expected = 0;
        if (__atomic_compare_exchange_n(flag, &expected, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            init();
            __atomic_store_n(flag, 2, __ATOMIC_RELEASE);
            __pz_fugc_wake((unsigned long)flag, 0x7fffffff);
            return 0;
        }
        if (expected == 2) return 0;
        __pz_fugc_wait((unsigned long)flag, expected, -1, 0, 0);
    }
}
int __pz_checked_pthread_attr_init(pthread_attr_t *attr) {
    memset(attr, 0, sizeof *attr);
    return 0;
}
int __pz_checked_pthread_attr_setdetachstate(pthread_attr_t *attr, int state) {
    if (state) return 95;
    attr->__detach = 0;
    return 0;
}
int __pz_checked_pthread_attr_destroy(pthread_attr_t *attr) { return 0; }

// Checked workers cannot be cancelled. The lexical cleanup record suffices
// for normal execution, and the callback runs through checked dispatch.
__ftl_cleanup_t __pz_checked___ftl_cleanup_push(void (*fn)(void *), void *arg) {
    __ftl_cleanup_t record = {fn, arg};
    return record;
}
void __pz_checked___ftl_cleanup_pop(__ftl_cleanup_t *record, int run) {
    if (run) record->__f(record->__a);
}

// FTLC's libc takes its locks once a second thread exists. Until then, main
// keeps its position in stdin to itself.
static void __pz_go_threaded(void) {
    if (__ftl_threaded) return;
    __FTL_OSB(1);
    __ftl_sin_share();
    __ftl_threaded = 1;
}

void __pz_checked_worker(unsigned long id) {
    __pz_workers.slots[id].value = __pz_workers.slots[id].run(__pz_workers.slots[id].value);
    // A destructor can set values again. After four rounds, drop what is left
    // so the next worker with this number starts with empty slots.
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    for (int round = 0, more = 1; more; ++round) {
        more = 0;
        for (unsigned k = 0; k < 128; ++k) {
            void **values = __pz_workers.keys[k];
            void *value = values ? values[id] : 0;
            if (!value) continue;
            void (*destroy)(void *) = __pz_workers.destroy[k];
            values[id] = 0;
            more = 1;
            if (!destroy || round >= 4) continue;
            __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
            destroy(value);
            __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
        }
    }
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
}

int __pz_checked_pthread_create(pthread_t *out, const pthread_attr_t *attr,
                                void *(*run)(void *), void *arg) {
    if (attr && (attr->__detach || attr->__inherit || attr->__stack)) return 95;
    __pz_go_threaded();
    int rc = 11;
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    for (unsigned long id = 1; id < 256; ++id) {
        if (__pz_workers.slots[id].busy) continue;
        __pz_workers.slots[id].busy = 1;
        __pz_workers.slots[id].run = run;
        __pz_workers.slots[id].value = arg;
        rc = __pz_fugc_create(id);
        if (rc) {
            __pz_workers.slots[id].run = 0;
            __pz_workers.slots[id].value = 0;
            __pz_workers.slots[id].busy = 0;
        } else *out = id;
        break;
    }
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    return rc;
}

int __pz_checked_pthread_join(pthread_t id, void **out) {
    if (id == __pz_fugc_self()) return 35;
    if (!id || id >= 256) return 3;
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    int mine = __pz_workers.slots[id].busy == 1;
    if (mine) __pz_workers.slots[id].busy = 2;
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    if (!mine) return 3;
    __pz_fugc_join(id);
    if (out) *out = __pz_workers.slots[id].value;
    __pz_checked_pthread_mutex_lock(&__pz_workers.lock);
    __pz_workers.slots[id].run = 0;
    __pz_workers.slots[id].value = 0;
    __pz_workers.slots[id].busy = 0;
    __pz_checked_pthread_mutex_unlock(&__pz_workers.lock);
    return 0;
}

// The first word counts signals, so a signal that arrives between the unlock
// and the wait changes the word that the kernel compares. The second word
// counts the workers that may be asleep.
int __pz_checked_pthread_condattr_init(pthread_condattr_t *a) { *a = 0; return 0; }
int __pz_checked_pthread_condattr_destroy(pthread_condattr_t *a) { return 0; }
int __pz_checked_pthread_condattr_setclock(pthread_condattr_t *a, int clock) {
    if (clock != 0 && clock != 1) return 22;
    *a = clock;
    return 0;
}
int __pz_checked_pthread_cond_init(pthread_cond_t *c, const pthread_condattr_t *a) {
    c->__c[0] = c->__c[1] = 0;
    c->__clock = a ? *a & 1 : 0;
    return 0;
}
int __pz_checked_pthread_cond_destroy(pthread_cond_t *c) { return 0; }
static int __pz_checked_cond_sleep(pthread_cond_t *c, pthread_mutex_t *m, int clock, long sec, long nsec) {
    if (__atomic_load_n(&m->__owner, __ATOMIC_RELAXED) != (long)__pz_fugc_self() + 1) return 1;
    int *word = (int *)c->__c, count = m->__count;
    __atomic_fetch_add(&c->__c[1], 1, __ATOMIC_RELAXED);
    int seen = __atomic_load_n(word, __ATOMIC_RELAXED);
    m->__count = 1;
    __pz_checked_pthread_mutex_unlock(m);
    int rc = __pz_fugc_wait((unsigned long)word, seen, clock, sec, nsec);
    __atomic_fetch_sub(&c->__c[1], 1, __ATOMIC_RELAXED);
    __pz_checked_pthread_mutex_lock(m);
    m->__count = count;
    return rc;
}
int __pz_checked_pthread_cond_wait(pthread_cond_t *c, pthread_mutex_t *m) {
    return __pz_checked_cond_sleep(c, m, -1, 0, 0);
}
int __pz_checked_pthread_cond_timedwait(pthread_cond_t *c, pthread_mutex_t *m, const void *until) {
    const long *t = until;
    long sec = t[0], nsec = t[1];
    if (sec < 0 || (unsigned long)nsec >= 1000000000) return 22;
    return __pz_checked_cond_sleep(c, m, (int)c->__clock & 1, sec, nsec);
}
static int __pz_checked_cond_wake(pthread_cond_t *c, int n) {
    int *word = (int *)c->__c;
    __atomic_fetch_add(word, 1, __ATOMIC_SEQ_CST);
    if (__atomic_load_n(&c->__c[1], __ATOMIC_SEQ_CST)) __pz_fugc_wake((unsigned long)word, n);
    return 0;
}
int __pz_checked_pthread_cond_signal(pthread_cond_t *c) { return __pz_checked_cond_wake(c, 1); }
int __pz_checked_pthread_cond_broadcast(pthread_cond_t *c) { return __pz_checked_cond_wake(c, 0x7fffffff); }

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
    char buf[sizeof __ftl_asctime_buf];
} __pz_ctime;
static void *__pz_ctime_aux[(sizeof(__pz_ctime.buf) + 7) / 8];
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
    __pz_ctime.h.upper = __pz_ctime.buf + sizeof __pz_ctime.buf;
    __pz_ctime.h.aux = (unsigned long)__pz_ctime_aux | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
    __pz_gc_register_global(t, &__pz_ctime.h);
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

// Keep the callback tokens and their capabilities together. A callback may
// register another function, so pop one entry and unlock before calling it.
static struct {
    int lock, count;
    void (*callbacks[256])(void);
    long at[256], *seq;
    void (*statics)(void);
} __pz_exits;

void __pz_checked___ftl_statics_register(long *seq, void (*fn)(void)) {
    __pz_exits.seq = seq;
    __pz_exits.statics = fn;
}

int __pz_checked_atexit(void (*fn)(void)) {
    while (__atomic_exchange_n(&__pz_exits.lock, 1, __ATOMIC_ACQUIRE)) {}
    int rc = -1;
    if (__pz_exits.count < 256) {
        __pz_exits.at[__pz_exits.count] = __pz_exits.seq ? *__pz_exits.seq : 0;
        __pz_exits.callbacks[__pz_exits.count++] = fn;
        rc = 0;
    }
    __atomic_store_n(&__pz_exits.lock, 0, __ATOMIC_RELEASE);
    return rc;
}

// FTLC interleaves atexit callbacks with static destructors. If a callback
// initializes another static, restart the countdown at its new sequence.
int __pz_checked___ftl_run_atexit_after(long k) {
    long start = __pz_exits.seq ? *__pz_exits.seq : 0;
    for (;;) {
        while (__atomic_exchange_n(&__pz_exits.lock, 1, __ATOMIC_ACQUIRE)) {}
        int n = __pz_exits.count;
        if (n && __pz_exits.at[n - 1] < k) n = 0;
        void (*fn)(void) = n ? __pz_exits.callbacks[--__pz_exits.count] : 0;
        __atomic_store_n(&__pz_exits.lock, 0, __ATOMIC_RELEASE);
        if (!n) return 0;
        fn();
        if (__pz_exits.seq && *__pz_exits.seq != start) return 1;
    }
}

void __pz_checked_run_exits(void) {
    void (*fn)(void) = __pz_exits.statics;
    __pz_exits.statics = 0;
    if (fn) fn();
    while (__pz_checked___ftl_run_atexit_after(0)) {}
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

// The global initializer derives the short name from the checked argv[0].
void __pz_checked_progname(int argc, char **argv) {
    program_invocation_name = argc ? argv[0] : "";
}

void __pz_checked___ftl_progname_init(void) {
    if (!program_invocation_name) program_invocation_name = "";
    if (!program_invocation_short_name) {
        program_invocation_short_name = program_invocation_name;
        for (char *p = program_invocation_name; *p; ++p)
            if (*p == '/') program_invocation_short_name = p + 1;
    }
}

// Native getenv and execvp still walk environ without checks. Keep both the
// vector and its strings immutable so their terminators cannot disappear.
static void __pz_publish_env(char **v) {
    static char **lower;
    ((struct __pz_header *)v - 1)->aux |= PZ_FLAG_READONLY;
    lower = environ = v;
    ((struct __pz_header *)&environ - 1)->aux = (unsigned long)&lower | PZ_FLAG_GLOBAL |
                                               PZ_FLAG_GLOB_AUX | PZ_FLAG_READONLY;
}

char **__pz_environment(struct __pz_thread *t) {
    // Standalone startup writes at offset zero, before the wrapped payload.
    extern unsigned long *__ftl_envp;
    char **raw = (char **)__ftl_envp;
    int n = 0;
    while (raw && raw[n]) ++n;
    char **v = __pz_start(t, n, raw);
    for (int i = 0; i < n; ++i)
        ((struct __pz_header *)v[i] - 1)->aux |= PZ_FLAG_READONLY;
    __pz_publish_env(v);
    return v;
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
    for (struct __pz_handler *h = __pz_alloca_top; h; h = h->next)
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
void *__pz_gc_atomic_rmw(struct __pz_thread *t, void *lower, void *addr,
                         void *value, void *val_lower, unsigned long *rmw) { __builtin_trap(); }

// Both first stores and atomic stores can allocate an aux buffer. Re-read
// both roots and check the destination again after this safepoint.
__attribute__((noinline)) unsigned long __pz_slow_store(struct __pz_thread *t, void *addr,
        void *value, void **dest_slot, void **val_slot, unsigned long boxed, unsigned long *rmw) {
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
    if (boxed && !__pz_is_stack(dl)) {
        if (rmw) return (unsigned long)__pz_gc_atomic_rmw(t, dl, addr, value, vl, rmw);
        __pz_gc_atomic_store(t, dl, addr, value, vl);
        return 0;
    }
    unsigned long old = 0;
    if (rmw) {
        old = *(unsigned long *)addr;
        unsigned long expected = rmw[0];
        rmw[0] = ((unsigned long *)aux)[off / 8];
        if (rmw[1] && old != expected) return old;
    }
    if (vl && *__pz_marking_ptr) __pz_gc_store_barrier(t, vl);
    ((void **)aux)[off / 8] = vl;
    if (boxed || rmw) *(void **)addr = value;
    return old;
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

// Checked calls use the ordinary OS wrapper ABI. Only the hidden lower
// selects a header. The supplied address never changes the capability.
void *__ftlc_bound(void *p, unsigned long address, int which) { __builtin_trap(); }
int __ftlc_flags(void *p) { __builtin_trap(); }

void *__pz_os___ftlc_bound(void *p, unsigned long address, int which, void *lower, void **result) {
    *result = lower;
    if (!which) return (void *)address;
    if (!lower || which < 0) return lower;
    return ((struct __pz_header *)lower - 1)->upper;
}

int __pz_os___ftlc_flags(void *p, void *lower) {
    if (!lower) return 0;
    unsigned long aux = ((struct __pz_header *)lower - 1)->aux;
    if (aux & PZ_FLAG_FREE) return 0;
    return 1 | ((aux & PZ_FLAG_READONLY) && !(aux & PZ_FLAG_FUNC) ? 2 : 0);
}

// A short read invalidates only the slots it actually overwrote.
static void __pz_clear(void *lower, void *p, unsigned long n) {
    if (!n || !lower) return;
    struct __pz_header *h = (struct __pz_header *)lower - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    if (!shadow) return;
    unsigned long start = (unsigned long)p - (unsigned long)lower;
    for (unsigned long i = start / 8; i < (start + n + 7) / 8; ++i) shadow[i] = 0;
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

// Check the entire destination before a system call can have side effects.
static void __pz_output(void *d, const void *p, unsigned long n) {
    if (__pz_room(d, p, 1) < n) __builtin_trap();
}

// The kernel or libc wrote n bytes at p. The call may have waited, so another
// worker can have freed the object. Look again before using its shadow.
static void __pz_written(void *d, void *p, unsigned long n) {
    if (!n) return;
    __pz_output(d, p, n);
    __pz_clear(d, p, n);
}

// Fixed-size results pass through private storage so a failed call changes
// neither the caller's bytes nor their shadow.
static void __pz_commit(void *d, void *p, const void *src, unsigned long n) {
    __pz_output(d, p, n);
    memcpy(p, src, n);
    __pz_clear(d, p, n);
}

static void __pz_input(void *d, const void *p, void *dst, unsigned long n) {
    if (__pz_room(d, p, 0) < n) __builtin_trap();
    memcpy(dst, p, n);
}

int __pz_os___ftl_ovf(int op, unsigned long a, int as, unsigned long b, int bs,
                      void *res, int size, int rs, void *d) {
    if (size != 1 && size != 2 && size != 4 && size != 8) __builtin_trap();
    unsigned long bits;
    int overflow = __ftl_ovf(op, a, as, b, bs, &bits, size, rs);
    __pz_commit(d, res, &bits, size);
    return overflow;
}

long __pz_read(int fd, void *p, unsigned long n, void *lower) {
    long got = read(fd, p, n);
    if (got > 0) __pz_written(lower, p, got);
    return got;
}

unsigned long __pz_string(void *lower, const char *p) {
    unsigned long n = __pz_room(lower, p, 0);
    for (unsigned long i = 0; i < n; ++i) if (!p[i]) return i;
    __builtin_trap();
}

// Libc reads a string more than once and can wait in between. Another worker
// could overwrite the terminator meanwhile, so libc gets a private copy.
static char *__pz_text(void *lower, const char *p) {
    unsigned long n = __pz_string(lower, p);
    char *s = malloc(n + 1);
    if (!s) __builtin_trap();
    memcpy(s, p, n);
    s[n] = 0;
    return s;
}

// Copy only the characters that can belong to a number, so that parsing a
// long list of numbers takes linear time. The copy lasts until the next call.
static __thread char __pz_short_number[64];
static __thread char *__pz_long_number;
char *__pz_number(void *lower, const char *p) {
    unsigned long n = __pz_room(lower, p, 0), k = 0;
    while (k < n && isspace((unsigned char)p[k])) ++k;
    for (; k < n; ++k) {
        int c = (unsigned char)p[k];
        if (!isalnum(c) && c != '+' && c != '-' && c != '.' && c != '(' && c != ')' && c != '_') break;
    }
    if (k == n) __builtin_trap();
    char *s = __pz_short_number;
    if (k >= sizeof __pz_short_number) {
        free(__pz_long_number);
        s = __pz_long_number = malloc(k + 1);
        if (!s) __builtin_trap();
    }
    memcpy(s, p, k);
    s[k] = 0;
    return s;
}

// The wrappers below share a few tables. Every worker takes this lock to use
// them. It must not be held while a wrapper checks or changes an object.
static int __pz_tables;
static void __pz_hold(int on) {
    if (__builtin_ftl_threads_used() && __ftl_threaded) {
        if (on) __ftl_mutex_lock(&__pz_tables);
        else __ftl_mutex_unlock(&__pz_tables);
    }
}

static void __pz_shard_insert(struct __pz_handler *rec) {
    struct __pz_shard *shard = __pz_shard_of(rec->header);
    __ftl_spin_lock(&shard->lock);
    rec->all_prev = 0;
    rec->all_next = shard->borrowed;
    if (rec->all_next) rec->all_next->all_prev = rec;
    __atomic_store_n(&shard->borrowed, rec, __ATOMIC_RELEASE);
    __ftl_spin_unlock(&shard->lock);
}

static void __pz_shard_remove(struct __pz_handler *h) {
    struct __pz_shard *shard = __pz_shard_of(h->header);
    __ftl_spin_lock(&shard->lock);
    if (h->all_prev) h->all_prev->all_next = h->all_next;
    else __atomic_store_n(&shard->borrowed, h->all_next, __ATOMIC_RELEASE);
    if (h->all_next) h->all_next->all_prev = h->all_prev;
    __ftl_spin_unlock(&shard->lock);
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
    __pz_shard_insert(rec);
    return (void *)(h + 1);
}

__attribute__((noinline)) void __pz_leave(struct __pz_scope *s) {
    if (__pz_top != s) __builtin_trap();
    __pz_top = s->prev;
    while (s->handlers) {
        struct __pz_handler *h = s->handlers;
        s->handlers = h->next;
        __pz_gc_free(h->header);
        __pz_shard_remove(h);
    }
}

static const struct __pz_function_origin __pz_alloca_fo = {
    { "__pz_alloca", "runtime.c", 2 }, 0, 0, 0, 0, 0
};
static const struct __pz_origin __pz_alloca_orig = { &__pz_alloca_fo.base, 1, 1 };

__attribute__((noinline)) long __pz_alloca_mark(void) {
    return (long)__pz_alloca_top;
}

__attribute__((noinline)) void __pz_alloca_release(long mark) {
    struct __pz_handler *target = (struct __pz_handler *)mark;
    while (__pz_alloca_top != target) {
        struct __pz_handler *h = __pz_alloca_top;
        if (!h) __builtin_trap();
        __pz_alloca_top = h->next;
        __pz_gc_free(h->header);
        __pz_shard_remove(h);
        free(h);
    }
}

__attribute__((noinline)) void *__pz_alloca(unsigned long size, unsigned long align,
                                            struct __pz_thread *t, unsigned long depth,
                                            int stress, void **root_slot) {
    if (align < 16) align = 16;
    if ((align & (align - 1)) || align > 0x40000000UL || size > 0x7fffffffffffUL)
        __builtin_trap();
    if (stress) __pz_gc_collect(t);
    struct __pz_handler *rec = malloc(sizeof *rec);
    if (!rec) __builtin_trap();
    struct __pz_header *h = align > 16
        ? __pz_gc_alloc_aligned(t, size, align)
        : __pz_gc_alloc(t, size);
    if (!h) {
        free(rec);
        __builtin_trap();
    }
    struct {
        struct __pz_frame *parent;
        const struct __pz_origin *origin;
        void *lowers[2];
    } root;
    root.parent = t->top_frame;
    root.origin = &__pz_alloca_orig;
    root.lowers[0] = (void *)(h + 1);
    root.lowers[1] = 0;
    t->top_frame = (struct __pz_frame *)&root;

    void *upper = (char *)(h + 1) + size;
    if (h->upper != upper) {
        if (size & 7) {
            __pz_gc_ensure_aux(t, h);
            h = (struct __pz_header *)root.lowers[0] - 1;
            upper = (char *)(h + 1) + size;
        }
        h->upper = upper;
    }

    // Link each dynamic allocation onto a collector-scanned chain rooted in
    // the caller's frame so the object stays live until return or longjmp.
    struct __pz_header *nh = __pz_gc_alloc(t, 2 * sizeof(void *));
    if (!nh) {
        t->top_frame = root.parent;
        free(rec);
        __builtin_trap();
    }
    root.lowers[1] = (void *)(nh + 1);
    void **naux = (void **)__pz_gc_ensure_aux(t, nh);
    void *payload = root.lowers[0];
    void *node = root.lowers[1];
    void *prev = *root_slot;
    naux[0] = prev;
    naux[1] = payload;
    if (*__pz_marking_ptr) {
        if (prev) __pz_gc_store_barrier(t, prev);
        __pz_gc_store_barrier(t, payload);
        __pz_gc_store_barrier(t, node);
    }
    *root_slot = node;
    t->top_frame = root.parent;

    rec->header = (struct __pz_header *)payload - 1;
    rec->depth = depth;
    rec->next = __pz_alloca_top;
    __pz_alloca_top = rec;
    __pz_shard_insert(rec);
    return payload;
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
    j->saved_alloca = __pz_alloca_top;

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
            __pz_alloca_release((long)j->saved_alloca);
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
    int mode = 0, tmp = 020000000 | __FTL_O_DIRECTORY;
    if ((flags & 64) || (flags & tmp) == tmp) mode = __pz_int_arg(ap, al);
    char *s = __pz_text(pl, path);
    int out = openat(fd, s, flags, mode);
    free(s);
    return out;
}

int __pz_os_open(const char *path, int flags, va_list ap, void *pl, void *al) {
    return __pz_os_openat(-100, path, flags, ap, pl, al);
}

long __pz_os_pread(int fd, void *buf, unsigned long n, long off, void *lower) {
    if (n && __pz_room(lower, buf, 1) < n) __builtin_trap();
    long got = pread(fd, buf, n, off);
    if (got > 0) __pz_written(lower, buf, got);
    return got;
}

long __pz_os_pwrite(int fd, const void *buf, unsigned long n, long off, void *lower) {
    if (n && __pz_room(lower, buf, 0) < n) __builtin_trap();
    return pwrite(fd, buf, n, off);
}

static void *__pz_pointer_arg_lower(const void *ap, void *al) {
    if (__pz_room(al, ap, 0) < sizeof(void *)) __builtin_trap();
    unsigned long off = (unsigned long)ap - (unsigned long)al;
    void **aux = (void **)(((struct __pz_header *)al - 1)->aux & PZ_ADDR_MASK);
    if (!aux || off % 8) __builtin_trap();
    return __pz_unbox(aux[off / 8]);
}

long __pz_os_getrandom(void *buf, unsigned long size, unsigned flags, void *lower) {
    if (size) __pz_output(lower, buf, size);
    long got = getrandom(buf, size, flags);
    if (got > 0) __pz_written(lower, buf, got);
    return got;
}

// Accept only calls whose argument layout we can check.
long __pz_os_syscall(long nr, va_list ap, void *al) {
    if (nr == 318) {
        if (__pz_room(al, ap, 0) < 20) __builtin_trap();
        va_list first = ap;
        void *buf = va_arg(ap, void *);
        unsigned long size = va_arg(ap, unsigned long);
        unsigned flags = va_arg(ap, unsigned);
        void *lower = size ? __pz_pointer_arg_lower(first, al) : 0;
        return __pz_os_getrandom(buf, size, flags, lower);
    }
    // Landlock's ABI query uses a null pointer and a zero size instead of attributes.
    if (nr == 444) {
        if (__pz_room(al, ap, 0) < 20) __builtin_trap();
        va_list first = ap;
        const void *attr = va_arg(ap, const void *);
        unsigned long size = va_arg(ap, unsigned long);
        unsigned flags = va_arg(ap, unsigned);
        if (!attr && flags == 1 && !size) return __ftl_sysret(__builtin_syscall(444, 0L, 0L, 1L));
        unsigned long copy[3];
        if (!size || size > sizeof copy || flags) { errno = 22; return -1; }
        __pz_input(__pz_pointer_arg_lower(first, al), attr, copy, size);
        return __ftl_sysret(__builtin_syscall(444, (long)copy, size, 0L));
    }
    if (nr == 445) {
        if (__pz_room(al, ap, 0) < 28) __builtin_trap();
        int fd = va_arg(ap, int), kind = va_arg(ap, int);
        va_list slot = ap;
        const void *attr = va_arg(ap, const void *);
        unsigned flags = va_arg(ap, unsigned);
        if (kind != 1 || flags) { errno = 22; return -1; }
        // LANDLOCK_RULE_PATH_BENEATH packs a 64-bit mask and a 32-bit fd.
        char copy[12];
        __pz_input(__pz_pointer_arg_lower(slot, al), attr, copy, sizeof copy);
        return __ftl_sysret(__builtin_syscall(445, fd, kind, (long)copy, 0L));
    }
    if (nr == 446) {
        if (__pz_room(al, ap, 0) < 12) __builtin_trap();
        int fd = va_arg(ap, int);
        unsigned flags = va_arg(ap, unsigned);
        return __ftl_sysret(__builtin_syscall(446, fd, flags));
    }
    errno = 38;
    return -1;
}

int __pz_os_prctl(int option, va_list ap, void *al) {
    // PDEATHSIG, CHILD_SUBREAPER and NO_NEW_PRIVS take a single integer.
    if (option == 1 || option == 36 || option == 38) return prctl(option, (long)__pz_int_arg(ap, al), 0L, 0L, 0L);
    if (option == 2 || option == 37) {
        void *lower = __pz_pointer_arg_lower(ap, al);
        int *dest = va_arg(ap, int *), value;
        int rc = prctl(option, &value, 0L, 0L, 0L);
        if (!rc) __pz_commit(lower, dest, &value, sizeof value);
        return rc;
    }
    errno = 95;
    return -1;
}

int __pz_os_fcntl(int fd, int cmd, va_list ap, void *al) {
    // Linux F_GETFD/F_GETFL take no argument. Only F_SETFD/F_SETFL,
    // F_DUPFD and F_DUPFD_CLOEXEC can consume an integer here.
    if (cmd == 1 || cmd == 3) return fcntl(fd, cmd, 0L);
    if (cmd == 0 || cmd == 2 || cmd == 4 || cmd == 1030)
        return fcntl(fd, cmd, (long)__pz_int_arg(ap, al));
    // F_GETLK returns the conflicting lock. F_SETLK and F_SETLKW only
    // consume the request. The kernel never sees the caller's storage.
    if (cmd == 5 || cmd == 6 || cmd == 7) {
        void *lower = __pz_pointer_arg_lower(ap, al);
        struct flock *request = va_arg(ap, struct flock *), tmp;
        __pz_input(lower, request, &tmp, sizeof tmp);
        int status = fcntl(fd, cmd, (long)&tmp);
        if (!status && cmd == 5) __pz_commit(lower, request, &tmp, sizeof tmp);
        return status;
    }
    errno = 95;
    return -1;
}

int __pz_os___ftl_assert_fail(const char *expr, const char *file, int line,
                              void *el, void *fl) {
    __pz_string(el, expr);
    // FTLC stores the function's name after the terminator of the file name.
    __pz_string(fl, file);
    return __ftl_assert_fail(expr, file, line);
}

// Copy a read-only C string into a permanent inline-header global object. The
// caller holds the tables.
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
// for unknown errors. Each distinct literal gets its own read-only inline header.
char *__pz_os_strerror(int error, void **result) {
    static struct __pz_header *messages[134];
    static struct {
        struct __pz_header h;
        char buf[sizeof __ftl_strerror_buf];
    } unknown;
    __pz_hold(1);
    char *s = strerror(error), *dst = unknown.buf;
    if (s == __ftl_strerror_buf) {
        memset(unknown.buf, 0, sizeof unknown.buf);
        memcpy(unknown.buf, s, strlen(s));
        unknown.h.upper = unknown.buf + sizeof unknown.buf;
        unknown.h.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
    } else {
        if ((unsigned)error >= sizeof messages / sizeof *messages) __builtin_trap();
        dst = __pz_dup_ro(s, &messages[error]);
    }
    __pz_hold(0);
    *result = dst;
    return dst;
}

char *__pz_os___ftl_strerror_gnu(int error, char *buf, unsigned long n, void *d, void **result) {
    char tmp[sizeof __ftl_strerror_buf];
    __pz_hold(1);
    char *s = __ftl_strerror_gnu(error, tmp, sizeof tmp);
    __pz_hold(0);
    if (s != tmp) return __pz_os_strerror(error, result);
    if (n) {
        unsigned long len = strlen(tmp);
        if (len >= n) len = n - 1;
        tmp[len] = 0;
        __pz_commit(d, buf, tmp, len + 1);
    }
    *result = d;
    return buf;
}

void __pz_os_perror(const char *s, void *lower) {
    char *prefix = s ? __pz_text(lower, s) : 0;
    perror(prefix);
    free(prefix);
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
unsigned long confstr(int, char *, unsigned long);
typedef int __pz_regoff_t;
typedef struct { __pz_regoff_t rm_so; __pz_regoff_t rm_eo; } __pz_regmatch_t;
typedef struct {
    void *__prog;
    unsigned long __allocated, __used, __syntax;
    char *__fastmap;
    unsigned char *__translate;
    unsigned long re_nsub;
    int __cflags, __pad;
} __pz_regex_t;
int regcomp(__pz_regex_t *, const char *, int);
int regexec(const __pz_regex_t *, const char *, unsigned long, __pz_regmatch_t *, int);
void regfree(__pz_regex_t *);
unsigned long regerror(int, const __pz_regex_t *, char *, unsigned long);
int fstatat(int, const char *, struct stat *, int);
int faccessat(int, const char *, int, int);
int unlinkat(int, const char *, int);
int symlinkat(const char *, int, const char *);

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
    char *s = __pz_text(pd, path);
    int status = __pz_stat(fd, s, flags, st, d);
    free(s);
    return status;
}

int __pz_os_stat(const char *path, struct stat *st, void *pd, void *d) {
    return __pz_os_fstatat(-100, path, st, 0, pd, d);
}

int __pz_os_lstat(const char *path, struct stat *st, void *pd, void *d) {
    return __pz_os_fstatat(-100, path, st, 0x100, pd, d);
}

int __pz_os_faccessat(int fd, const char *path, int mode, int flags, void *d) {
    char *s = __pz_text(d, path);
    int status = faccessat(fd, s, mode, flags);
    free(s);
    return status;
}

int __pz_os_unlinkat(int fd, const char *path, int flags, void *d) {
    char *s = __pz_text(d, path);
    int status = unlinkat(fd, s, flags);
    free(s);
    return status;
}

int __pz_os_linkat(int fd, const char *a, int to, const char *b, int flags, void *ad, void *bd) {
    char *from = __pz_text(ad, a), *into = __pz_text(bd, b);
    int status = linkat(fd, from, to, into, flags);
    free(from);
    free(into);
    return status;
}

int __pz_os_symlinkat(const char *a, int fd, const char *b, void *ad, void *bd) {
    char *from = __pz_text(ad, a), *into = __pz_text(bd, b);
    int status = symlinkat(from, fd, into);
    free(from);
    free(into);
    return status;
}

static int __pz_temp(char *path, void *d, int dir, int flags) {
    char *s = __pz_text(d, path);
    unsigned long n = strlen(s);
    __pz_output(d, path, n + 1);
    int temp = n >= 6 && !strcmp(s + n - 6, "XXXXXX");
    int status = __ftl_mktemp(s, dir, flags);
    // Even a failed attempt can replace the six trailing Xs.
    if (temp) __pz_commit(d, path + n - 6, s + n - 6, 6);
    free(s);
    return status;
}

int __pz_os_mkostemp(char *path, int flags, void *d) {
    return __pz_temp(path, d, 0, flags);
}

int __pz_os_mkstemp(char *path, void *d) {
    return __pz_temp(path, d, 0, 0);
}

char *__pz_os_mkdtemp(char *path, void *d, void **result) {
    int status = __pz_temp(path, d, 1, 0);
    *result = status ? 0 : d;
    return status ? 0 : path;
}

#define PZ_PATH(fn) int __pz_os_##fn(const char *path, void *d) { \
    char *s = __pz_text(d, path); int status = fn(s); free(s); return status; }
PZ_PATH(remove)
PZ_PATH(unlink)
PZ_PATH(rmdir)
PZ_PATH(chdir)
PZ_PATH(chroot)
#undef PZ_PATH

#define PZ_MODE(fn, type) int __pz_os_##fn(const char *path, type mode, void *d) { \
    char *s = __pz_text(d, path); int status = fn(s, mode); free(s); return status; }
PZ_MODE(mkdir, unsigned)
PZ_MODE(mkfifo, unsigned)
PZ_MODE(chmod, unsigned)
PZ_MODE(access, int)
PZ_MODE(creat, int)
PZ_MODE(truncate, long)
#undef PZ_MODE

#define PZ_PATHS(fn) int __pz_os_##fn(const char *a, const char *b, void *ad, void *bd) { \
    char *from = __pz_text(ad, a), *into = __pz_text(bd, b); \
    int status = fn(from, into); free(from); free(into); return status; }
PZ_PATHS(link)
PZ_PATHS(symlink)
PZ_PATHS(rename)
#undef PZ_PATHS

int __pz_os_renameat(int oldfd, const char *a, int newfd, const char *b, void *ad, void *bd) {
    char *from = __pz_text(ad, a), *into = __pz_text(bd, b);
    int status = renameat(oldfd, from, newfd, into);
    free(from);
    free(into);
    return status;
}

int __pz_os_mknodat(int fd, const char *path, unsigned mode, unsigned long dev, void *d) {
    char *s = __pz_text(d, path);
    int status = mknodat(fd, s, mode, dev);
    free(s);
    return status;
}

int __pz_os_mknod(const char *path, unsigned mode, unsigned long dev, void *d) {
    return __pz_os_mknodat(-100, path, mode, dev, d);
}

int __pz_os_fchmodat(int fd, const char *path, unsigned mode, int flags, void *d) {
    char *s = __pz_text(d, path);
    int status = fchmodat(fd, s, mode, flags);
    free(s);
    return status;
}

int __pz_os_inotify_add_watch(int fd, const char *path, unsigned mask, void *d) {
    char *s = __pz_text(d, path);
    int status = inotify_add_watch(fd, s, mask);
    free(s);
    return status;
}

int __pz_os_fchownat(int fd, const char *path, unsigned uid, unsigned gid, int flags, void *d) {
    char *s = __pz_text(d, path);
    int status = fchownat(fd, s, uid, gid, flags);
    free(s);
    return status;
}

int __pz_os_chown(const char *path, unsigned uid, unsigned gid, void *d) {
    char *s = __pz_text(d, path);
    int status = chown(s, uid, gid);
    free(s);
    return status;
}

int __pz_os_lchown(const char *path, unsigned uid, unsigned gid, void *d) {
    char *s = __pz_text(d, path);
    int status = lchown(s, uid, gid);
    free(s);
    return status;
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
    __pz_hold(1);
    dir->next = __pz_dirs;
    __pz_dirs = dir;
    __pz_hold(0);
    *result = &dir->dirp;
    return (DIR *)&dir->dirp;
}

DIR *__pz_os_opendir(const char *path, void *d, void **result) {
    char *s = __pz_text(d, path);
    DIR *p = opendir(s);
    free(s);
    return __pz_register_dir(p, result);
}

DIR *__pz_os_fdopendir(int fd, void **result) {
    return __pz_register_dir(fdopendir(fd), result);
}

// The caller holds the tables, which also keeps two workers from reading the
// same stream at once.
static struct __pz_dir **__pz_find_dir(DIR *p, void *d) {
    struct __pz_dir **link = &__pz_dirs;
    while (*link && (void *)&(*link)->dirp != d) link = &(*link)->next;
    if (!*link || (void *)p != d) __builtin_trap();
    return link;
}

struct dirent *__pz_os_readdir(DIR *p, void *d, void **result) {
    __pz_hold(1);
    struct __pz_dir *dir = *__pz_find_dir(p, d);
    struct dirent *e = readdir(dir->dirp), *out = 0;
    if (e) {
        // Native readdir copies only the variable-length kernel record.
        unsigned long n = strlen(e->d_name) + 1;
        dir->entry = *e;
        memset(dir->entry.d_name + n, 0, sizeof dir->entry - __builtin_offsetof(struct dirent, d_name) - n);
        dir->entry_h.upper = (char *)&dir->entry + sizeof dir->entry;
        out = &dir->entry;
    }
    __pz_hold(0);
    *result = out;
    return out;
}

int __pz_os_dirfd(DIR *p, void *d) {
    __pz_hold(1);
    int fd = dirfd((*__pz_find_dir(p, d))->dirp);
    __pz_hold(0);
    return fd;
}

long __pz_os_telldir(DIR *p, void *d) {
    __pz_hold(1);
    long cookie = telldir((*__pz_find_dir(p, d))->dirp);
    __pz_hold(0);
    return cookie;
}

void __pz_os_seekdir(DIR *p, long cookie, void *d) {
    __pz_hold(1);
    seekdir((*__pz_find_dir(p, d))->dirp, cookie);
    __pz_hold(0);
}

void __pz_os_rewinddir(DIR *p, void *d) {
    __pz_hold(1);
    rewinddir((*__pz_find_dir(p, d))->dirp);
    __pz_hold(0);
}

int __pz_os_closedir(DIR *p, void *d) {
    __pz_hold(1);
    struct __pz_dir **link = __pz_find_dir(p, d);
    struct __pz_dir *dir = *link;
    *link = dir->next;
    DIR *real = dir->dirp;
    dir->dirp = 0;
    dir->handle_h.upper = &dir->dirp;
    dir->handle_h.aux |= PZ_FLAG_FREE;
    dir->entry_h.upper = &dir->entry;
    dir->entry_h.aux |= PZ_FLAG_FREE;
    __pz_hold(0);
    return closedir(real);
}

long __pz_os_readlink(const char *path, char *buf, unsigned long n, void *pd, void *d) {
    if (n) __pz_output(d, buf, n);
    char tmp[4096], *s = __pz_text(pd, path);
    long got = readlink(s, tmp, n < sizeof tmp ? n : sizeof tmp);
    free(s);
    if (got > 0) __pz_commit(d, buf, tmp, got);
    return got;
}

char *__pz_os_getcwd(char *buf, unsigned long n, void *d, void **result) {
    char tmp[4096];
    *result = 0;
    if (!buf && !d) {
        if (!getcwd(tmp, sizeof tmp)) return 0;
        unsigned long len = strlen(tmp) + 1;
        if (n && len > n) { errno = 34; return 0; }
        unsigned long alloc_n = n ? n : len;
        struct __pz_header *h = __pz_gc_alloc(__pz_thread_get(), alloc_n);
        if (!h) { errno = 12; return 0; }
        memcpy(h + 1, tmp, len);
        *result = h + 1;
        return (char *)(h + 1);
    }
    __pz_output(d, buf, n);
    if (!getcwd(tmp, n < sizeof tmp ? n : sizeof tmp)) return 0;
    __pz_commit(d, buf, tmp, strlen(tmp) + 1);
    *result = d;
    return buf;
}

unsigned long __pz_os_confstr(int name, char *buf, unsigned long n, void *d) {
    if (n) __pz_output(d, buf, n);
    char tmp[4096];
    unsigned long len = confstr(name, tmp, sizeof tmp);
    if (len && n) {
        unsigned long copy = n < len ? n - 1 : len - 1;
        if (copy >= sizeof tmp) copy = sizeof tmp - 1;
        tmp[copy] = 0;
        __pz_commit(d, buf, tmp, copy + 1);
    }
    return len;
}

struct __pz_regex {
    struct __pz_regex *next;
    unsigned long id;
    __pz_regex_t re;
};
static struct __pz_regex *__pz_regexes;
static unsigned long __pz_regex_seq;

static struct __pz_regex **__pz_find_regex(unsigned long id) {
    if (!id) __builtin_trap();
    struct __pz_regex **link = &__pz_regexes;
    while (*link && (*link)->id != id) link = &(*link)->next;
    if (!*link) __builtin_trap();
    return link;
}

int __pz_os_regcomp(__pz_regex_t *re, const char *pat, int cf, void *rd, void *pd) {
    __pz_output(rd, re, sizeof *re);
    char *s = __pz_text(pd, pat);
    struct __pz_regex *rec = calloc(1, sizeof *rec);
    if (!rec) { free(s); return 12; }
    int rc = regcomp(&rec->re, s, cf);
    free(s);
    if (rc) { free(rec); return rc; }
    __pz_hold(1);
    unsigned long id = ++__pz_regex_seq;
    if (!id) id = ++__pz_regex_seq;
    rec->id = id;
    rec->next = __pz_regexes;
    __pz_regexes = rec;
    __pz_hold(0);
    __pz_regex_t out = {0};
    out.__syntax = id;
    out.re_nsub = rec->re.re_nsub;
    out.__cflags = rec->re.__cflags;
    __pz_commit(rd, re, &out, sizeof out);
    return 0;
}

int __pz_os_regexec(const __pz_regex_t *re, const char *s, unsigned long nm,
                    __pz_regmatch_t *m, int ef, void *rd, void *sd, void *md) {
    __pz_regex_t copy;
    __pz_input(rd, re, &copy, sizeof copy);
    char *str = __pz_text(sd, s);
    unsigned long slen = strlen(str);
    __pz_regmatch_t *tmp = 0;
    if (ef & 4) {
        if (!m || !md) __builtin_trap();
        __pz_regmatch_t range;
        __pz_input(md, m, &range, sizeof range);
        if (range.rm_so < 0 || range.rm_eo < range.rm_so || (unsigned long)range.rm_eo > slen) {
            free(str);
            return 1;
        }
        unsigned long alloc_nm = nm ? nm : 1;
        if (alloc_nm > 0x7fffffffffffUL / sizeof *tmp) __builtin_trap();
        if (nm) __pz_output(md, m, nm * sizeof *tmp);
        tmp = malloc(alloc_nm * sizeof *tmp);
        if (!tmp) { free(str); return 12; }
        tmp[0] = range;
    } else if (nm && (m || md)) {
        if (nm > 0x7fffffffffffUL / sizeof *tmp) __builtin_trap();
        __pz_output(md, m, nm * sizeof *tmp);
        tmp = malloc(nm * sizeof *tmp);
        if (!tmp) { free(str); return 12; }
    }
    __pz_hold(1);
    struct __pz_regex *rec = *__pz_find_regex(copy.__syntax);
    int cflags = rec->re.__cflags;
    int rc = regexec(&rec->re, str, nm, tmp, ef);
    __pz_hold(0);
    if (!rc && tmp && nm && !(cflags & 8)) __pz_commit(md, m, tmp, nm * sizeof *tmp);
    free(tmp);
    free(str);
    return rc;
}

void __pz_os_regfree(__pz_regex_t *re, void *rd) {
    __pz_regex_t copy;
    __pz_input(rd, re, &copy, sizeof copy);
    __pz_output(rd, re, sizeof *re);
    if (!copy.__syntax) return;
    __pz_hold(1);
    struct __pz_regex **link = __pz_find_regex(copy.__syntax);
    struct __pz_regex *rec = *link;
    *link = rec->next;
    regfree(&rec->re);
    free(rec);
    __pz_hold(0);
    __pz_regex_t zeroed = {0};
    __pz_commit(rd, re, &zeroed, sizeof zeroed);
}

unsigned long __pz_os_regerror(int e, const __pz_regex_t *re, char *buf, unsigned long n,
                               void *rd, void *bd) {
    if (re || rd) {
        __pz_regex_t copy;
        __pz_input(rd, re, &copy, sizeof copy);
    }
    if (n) __pz_output(bd, buf, n);
    char tmp[256];
    unsigned long len = regerror(e, 0, tmp, sizeof tmp);
    if (n) {
        unsigned long copy = n < len ? n - 1 : len - 1;
        if (copy >= sizeof tmp) copy = sizeof tmp - 1;
        tmp[copy] = 0;
        __pz_commit(bd, buf, tmp, copy + 1);
    }
    return len;
}

char *__pz_os_realpath(const char *path, char *buf, void *pd, void *d, void **result) {
    char tmp[4096], *s = __pz_text(pd, path);
    *result = 0;
    char *p = realpath(s, tmp);
    free(s);
    if (!p) return 0;
    __pz_commit(d, buf, tmp, strlen(tmp) + 1);
    *result = d;
    return buf;
}

// Exclude the name and '=' from the bounds returned by getenv.
static struct __pz_header **__pz_env_values;
char *__pz_os_getenv(const char *name, void *d, void **result) {
    char *key = __pz_text(d, name), *dst = 0;
    unsigned long n = strlen(key);
    __pz_hold(1);
    if (environ && !__pz_env_values) {
        unsigned long count = 0;
        while (environ[count]) ++count;
        __pz_env_values = calloc(count + 1, sizeof *__pz_env_values);
        if (!__pz_env_values) __builtin_trap();
    }
    if (environ && n && !strchr(key, '='))
        for (unsigned long i = 0; environ[i] && !dst; ++i) {
            char *s = environ[i];
            if (!strncmp(s, key, n) && s[n] == '=') dst = __pz_dup_ro(s + n + 1, &__pz_env_values[i]);
        }
    __pz_hold(0);
    free(key);
    *result = dst;
    return dst;
}

// Old vectors may still be reachable through main's envp or a saved environ.
// Publish a new permanent snapshot, sharing all unchanged read-only strings.
static int __pz_change_env(char *key, char *value, int overwrite) {
    // A null key removes every entry for clearenv.
    unsigned long n = key ? strlen(key) : 0, count = 0, matches = 0;
    if (key && (!n || strchr(key, '='))) {
        free(key);
        free(value);
        errno = 22;
        return -1;
    }
    __pz_hold(1);
    while (environ[count]) {
        char *s = environ[count++];
        if (!key || (!strncmp(s, key, n) && s[n] == '=')) ++matches;
    }
    if (matches ? overwrite : value != 0) {
        unsigned long slots = count - matches + (value != 0) + 1;
        struct __pz_header *h = calloc(1, sizeof *h + slots * sizeof(char *));
        char **aux = calloc(slots, sizeof *aux);
        if (!h || !aux) __builtin_trap();
        char **v = (char **)(h + 1);
        h->upper = (char *)(v + slots);
        h->aux = (unsigned long)aux | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
        unsigned long j = 0;
        for (unsigned long i = 0; i < count; ++i) {
            char *s = environ[i];
            if (!key || (!strncmp(s, key, n) && s[n] == '=')) continue;
            v[j] = aux[j] = s;
            ++j;
        }
        if (value) {
            unsigned long len = strlen(value) + 1;
            char *s = malloc(n + 1 + len);
            if (!s) __builtin_trap();
            memcpy(s, key, n);
            s[n] = '=';
            memcpy(s + n + 1, value, len);
            struct __pz_header *entry = 0;
            v[j] = aux[j] = __pz_dup_ro(s, &entry);
            free(s);
        }
        __pz_publish_env(v);
        free(__pz_env_values);
        __pz_env_values = 0;
    }
    __pz_hold(0);
    free(key);
    free(value);
    return 0;
}

int __pz_os_setenv(const char *name, const char *value, int overwrite, void *nd, void *vd) {
    return __pz_change_env(__pz_text(nd, name), __pz_text(vd, value), overwrite);
}

int __pz_os_unsetenv(const char *name, void *nd) {
    return __pz_change_env(__pz_text(nd, name), 0, 1);
}

int __pz_os_clearenv(void) {
    return __pz_change_env(0, 0, 1);
}

// A vector needs an in-bounds null sentinel and a checked string for
// every non-null element, including when argv starts inside an array.
// The kernel reads the pointers again, so it gets private ones.
static char **__pz_vector(char *const *v, void *d) {
    unsigned long count = __pz_room(d, v, 0) / sizeof *v;
    unsigned long off = (unsigned long)v - (unsigned long)d;
    if (off % 8) __builtin_trap();
    struct __pz_header *h = (struct __pz_header *)d - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    char **out = calloc(count + 1, sizeof *out);
    if (!out) __builtin_trap();
    for (unsigned long i = 0; i < count; ++i) {
        char *s = __atomic_load_n(&v[i], __ATOMIC_RELAXED);
        if (!s) return out;
        if (!shadow) __builtin_trap();
        out[i] = __pz_text(__pz_unbox(shadow[off / 8 + i]), s);
    }
    __builtin_trap();
}
static void __pz_drop_vector(char **v) {
    for (char **p = v; *p; ++p) free(*p);
    free(v);
}

// FTLC starts its child on a private stack with a shared address space.
// It cannot participate in a threaded collection. Copy every argument the
// child will follow and only use this path in a single-threaded process.
int __pz_os_posix_spawn(int *pid, const char *path, const posix_spawn_file_actions_t *fa,
                        const posix_spawnattr_t *at, char *const *argv, char *const *env,
                        void *pd, void *sd, void *fd, void *td, void *ad, void *ed) {
    if (at || (__builtin_ftl_threads_used() && __ftl_threaded)) return 95;
    if (pid) __pz_output(pd, pid, sizeof *pid);
    posix_spawn_file_actions_t copy = {0};
    if (fa) __pz_input(fd, fa, &copy, sizeof copy);
    if (copy.__n < 0) return 22;
    struct __ftl_spawn_action *actions = copy.__a;
    copy.__a = 0;
    if (copy.__n) {
        void *lower = __pz_pointer_arg_lower(&fa->__a, fd);
        unsigned long bytes = (unsigned long)copy.__n * sizeof *actions;
        if (__pz_room(lower, actions, 0) < bytes) __builtin_trap();
        copy.__a = malloc(bytes);
        if (!copy.__a) return 12;
        memcpy(copy.__a, actions, bytes);
        for (int i = 0; i < copy.__n; ++i) {
            struct __ftl_spawn_action *a = &copy.__a[i];
            if ((unsigned)a->kind > 4) __builtin_trap();
            a->path = a->kind == 2 || a->kind == 3 ?
                __pz_text(__pz_pointer_arg_lower(&actions[i].path, lower), a->path) : 0;
        }
    }
    char *s = __pz_text(sd, path), **args = __pz_vector(argv, ad), **vars = __pz_vector(env, ed);
    int child;
    int rc = posix_spawn(&child, s, &copy, 0, args, vars);
    for (int i = 0; i < copy.__n; ++i) free(copy.__a[i].path);
    free(copy.__a);
    free(s);
    __pz_drop_vector(args);
    __pz_drop_vector(vars);
    if (!rc && pid) __pz_commit(pd, pid, &child, sizeof child);
    return rc;
}

// A zero-length query returns the required size without writing any bytes.
#define PZ_XATTR(prefix, type, lower, target, release) \
long __pz_os_##prefix##listxattr(type p, char *v, unsigned long n, lower void *vd) { \
    if (n) __pz_output(vd, v, n); \
    type t = target; \
    long r = prefix##listxattr(t, v, n); \
    release; \
    if (n && r > 0) __pz_written(vd, v, r); \
    return r; \
} \
long __pz_os_##prefix##getxattr(type p, const char *name, void *v, unsigned long n, lower void *nd, void *vd) { \
    if (n) __pz_output(vd, v, n); \
    type t = target; \
    char *s = __pz_text(nd, name); \
    long r = prefix##getxattr(t, s, v, n); \
    free(s); release; \
    if (n && r > 0) __pz_written(vd, v, r); \
    return r; \
} \
int __pz_os_##prefix##setxattr(type p, const char *name, const void *v, unsigned long n, int flags, lower void *nd, void *vd) { \
    if (n && __pz_room(vd, v, 0) < n) __builtin_trap(); \
    type t = target; \
    char *s = __pz_text(nd, name); \
    int r = prefix##setxattr(t, s, v, n, flags); \
    free(s); release; \
    return r; \
} \
int __pz_os_##prefix##removexattr(type p, const char *name, lower void *nd) { \
    type t = target; \
    char *s = __pz_text(nd, name); \
    int r = prefix##removexattr(t, s); \
    free(s); release; \
    return r; \
}
#define PZ_PATH_LOWER void *pd,
PZ_XATTR(, char *, PZ_PATH_LOWER, __pz_text(pd, p), free(t))
PZ_XATTR(l, char *, PZ_PATH_LOWER, __pz_text(pd, p), free(t))
PZ_XATTR(f, int, , p, )
#undef PZ_PATH_LOWER
#undef PZ_XATTR

int __pz_os_initgroups(const char *user, unsigned gid, void *d) {
    char *s = __pz_text(d, user);
    int rc = initgroups(s, gid);
    free(s);
    return rc;
}

int __pz_os_setgroups(unsigned long n, const unsigned *groups, void *d) {
    if (n && n > __pz_room(d, groups, 0) / sizeof *groups) __builtin_trap();
    return setgroups(n, groups);
}

int __pz_os_getgroups(int n, unsigned *groups, void *d) {
    if (n > 0) __pz_output(d, groups, (unsigned long)n * sizeof *groups);
    int count = getgroups(n, groups);
    if (n > 0 && count > 0) __pz_written(d, groups, count * sizeof *groups);
    return count;
}

int __pz_os_getloadavg(double *out, int n, void *d) {
    double load[3];
    int count = getloadavg(load, n);
    if (count > 0) __pz_commit(d, out, load, count * sizeof *load);
    return count;
}

#define PZ_EXEC(fn) int __pz_os_##fn(const char *path, char *const *args, void *pd, void *ad) { \
    char *s = __pz_text(pd, path), **a = __pz_vector(args, ad); \
    int status = fn(s, a); \
    free(s); __pz_drop_vector(a); return status; }
PZ_EXEC(execv)
PZ_EXEC(execvp)

static int __pz_checked_exec_list(const char *path, const char *arg, va_list ap, int search) {
    char *args[256];
    int n = 0;
    while (arg) {
        if (n == 255) { errno = 7; return -1; }
        args[n++] = (char *)arg;
        arg = va_arg(ap, char *);
    }
    args[n] = 0;
    return search ? execvp(path, args) : execv(path, args);
}

int __pz_checked_execl(const char *path, const char *arg, va_list ap) {
    return __pz_checked_exec_list(path, arg, ap, 0);
}

int __pz_checked_execlp(const char *path, const char *arg, va_list ap) {
    return __pz_checked_exec_list(path, arg, ap, 1);
}

#define PZ_EXEC_ENV(fn) int __pz_os_##fn(const char *path, char *const *args, char *const *env, \
    void *pd, void *ad, void *ed) { \
    char *s = __pz_text(pd, path), **a = __pz_vector(args, ad), **e = __pz_vector(env, ed); \
    int status = fn(s, a, e); \
    free(s); __pz_drop_vector(a); __pz_drop_vector(e); return status; }
PZ_EXEC_ENV(execve)
PZ_EXEC_ENV(execvpe)

long __pz_os_times(struct tms *out, void *d) {
    struct tms tmp;
    if (out) __pz_output(d, out, sizeof tmp);
    long t = times(&tmp);
    if (out && t != -1) __pz_commit(d, out, &tmp, sizeof tmp);
    return t;
}

long __pz_os_pathconf(const char *path, int name, void *pd) {
    char *s = __pz_text(pd, path);
    long value = pathconf(s, name);
    free(s);
    return value;
}

int __pz_os_ftok(const char *path, int id, void *pd) {
    char *s = __pz_text(pd, path);
    int key = ftok(s, id);
    free(s);
    return key;
}

int __pz_os_statfs(const char *path, struct statfs *out, void *pd, void *d) {
    struct statfs tmp = {0};
    char *s = __pz_text(pd, path);
    int status = statfs(s, &tmp);
    free(s);
    if (!status) __pz_commit(d, out, &tmp, sizeof tmp);
    return status;
}

int __pz_os_getrlimit(int resource, struct rlimit *out, void *d) {
    struct rlimit tmp;
    __pz_output(d, out, sizeof tmp);
    int status = getrlimit(resource, &tmp);
    if (!status) __pz_commit(d, out, &tmp, sizeof tmp);
    return status;
}

int __pz_os_setrlimit(int resource, const struct rlimit *in, void *d) {
    struct rlimit tmp;
    __pz_input(d, in, &tmp, sizeof tmp);
    return setrlimit(resource, &tmp);
}

int __pz_os_getrusage(int who, struct rusage *out, void *d) {
    struct rusage tmp;
    int status = getrusage(who, &tmp);
    if (!status) __pz_commit(d, out, &tmp, sizeof tmp);
    return status;
}

int __pz_os_uname(void *out, void *d) {
    char tmp[6 * 65] = {0};
    __pz_output(d, out, sizeof tmp);
    int status = __ftl_sysret(__builtin_syscall(__FTL_NR_uname, (long)tmp));
    if (!status) __pz_commit(d, out, tmp, sizeof tmp);
    return status;
}

int __pz_os_gethostname(char *out, unsigned long n, void *d) {
    char tmp[65];
    int status = gethostname(tmp, n < sizeof tmp ? n : sizeof tmp);
    if (!status) __pz_commit(d, out, tmp, strlen(tmp) + 1);
    return status;
}

// A private mapping has a metadata page, the requested pages and an equally
// large shadow. The header and shadow stay accessible when the caller puts
// guard pages at either end. Only the runtime can reach the list links.
struct __pz_mapping {
    struct __pz_mapping *next;
    unsigned long size;
    struct __pz_header header;
};
static struct __pz_mapping *__pz_maps;
static int __pz_map_lock;
enum { PZ_GUARD, PZ_LOCK, PZ_DONTDUMP, PZ_UNMAP };

void *__pz_os_mmap(void *addr, unsigned long n, int prot, int flags, int fd, long off,
                   void *d, void **ret) {
    *ret = 0;
    if (addr || prot != 3 || flags != 0x22 || fd != -1 || off) {
        errno = 95;
        return (void *)-1;
    }
    if (!n || n > 0x3ffffffff000UL) { errno = 22; return (void *)-1; }
    unsigned long size = (n + 4095) & ~4095UL;
    char *base = mmap(0, 4096 + size * 2, prot, flags, fd, off);
    if (base == (void *)-1) return base;
    char *p = base + 4096;
    struct __pz_mapping *m = (struct __pz_mapping *)p - 1;
    m->size = n;
    m->header.upper = p + n;
    m->header.aux = (unsigned long)(p + size) | PZ_FLAG_GLOBAL | PZ_FLAG_GLOB_AUX;
    __pz_gc_register_global(__pz_thread_get(), &m->header);
    __ftl_mutex_lock(&__pz_map_lock);
    m->next = __pz_maps;
    __pz_maps = m;
    __ftl_mutex_unlock(&__pz_map_lock);
    *ret = p;
    return p;
}

// Match the capability, not just the numeric address. Serialize changes to
// a mapping so a late operation cannot change a retired range. Like Linux,
// accept lengths up to the end of the last page.
static int __pz_map_op(void *d, const void *addr, unsigned long n, int op) {
    __ftl_mutex_lock(&__pz_map_lock);
    struct __pz_mapping **link = &__pz_maps;
    while (*link && (void *)(*link + 1) != d) link = &(*link)->next;
    struct __pz_mapping *m = *link;
    unsigned long start = (unsigned long)addr - (unsigned long)d;
    unsigned long size = m ? (m->size + 4095) & ~4095UL : 0;
    int rc = -1;
    if (!n || start >= size || n > size - start) errno = 22;
    else if (op == PZ_GUARD) rc = mprotect((void *)addr, n, 0);
    else if (op == PZ_LOCK) rc = mlock(addr, n);
    else if (op == PZ_DONTDUMP) rc = madvise((void *)addr, n, 16);
    else if (start || size - n >= 4096) errno = 22;
    else {
        // A worker may already have checked a load, or be sleeping in a
        // syscall with this address. Retire the pages without allowing the
        // kernel to reuse their addresses for unrelated data. The header
        // remains a zero-length root and stale capabilities fail bounds.
        if (!mprotect(d, size, 0)) {
            *link = m->next;
            __atomic_store_n(&m->header.upper, d, __ATOMIC_RELEASE);
            m->header.aux |= PZ_FLAG_FREE;
            // munlock can fail under a zero lock limit. MADV_DONTNEED
            // still succeeds if no page was actually locked.
            munlock(d, size);
            if (madvise(d, size * 2, 4)) __builtin_trap();
            rc = 0;
        }
    }
    __ftl_mutex_unlock(&__pz_map_lock);
    return rc;
}

int __pz_os_mprotect(void *p, unsigned long n, int prot, void *d) {
    if (prot) { errno = 95; return -1; }
    return __pz_map_op(d, p, n, PZ_GUARD);
}
int __pz_os_mlock(const void *p, unsigned long n, void *d) {
    return __pz_map_op(d, p, n, PZ_LOCK);
}
int __pz_os_madvise(void *p, unsigned long n, int advice, void *d) {
    if (advice != 16) { errno = 95; return -1; }
    return __pz_map_op(d, p, n, PZ_DONTDUMP);
}
int __pz_os_munmap(void *p, unsigned long n, void *d) {
    return __pz_map_op(d, p, n, PZ_UNMAP);
}

// SysV attachments lack a checked header and shadow. Reject creation too,
// so a caller taking its fallback path doesn't leak a persistent segment.
int __pz_os_shmget(int key, unsigned long n, int flags) {
    errno = 95;
    return -1;
}

void *__pz_os_shmat(int id, const void *addr, int flags, void *d, void **ret) {
    *ret = 0;
    errno = 95;
    return (void *)-1;
}

int __pz_os_shmdt(const void *addr, void *d) {
    errno = 95;
    return -1;
}

// IPC_RMID takes no buffer. IPC_SET reads a record and IPC_STAT writes
// one. Other commands can use different layouts and are not supported.
#define PZ_IPC_CTL(fn, record) \
int __pz_os_##fn(int id, int cmd, struct record *p, void *d) { \
    struct record tmp = {0}; \
    if (!cmd) return fn(id, cmd, 0); \
    if (cmd == 1) __pz_input(d, p, &tmp, sizeof tmp); \
    else if (cmd == 2) __pz_output(d, p, sizeof tmp); \
    else { errno = 95; return -1; } \
    int r = fn(id, cmd, &tmp); \
    if (cmd == 2 && r >= 0) __pz_commit(d, p, &tmp, sizeof tmp); \
    return r; \
}
PZ_IPC_CTL(msgctl, msqid_ds)
PZ_IPC_CTL(shmctl, shmid_ds)
#undef PZ_IPC_CTL

// The size excludes the leading message type. A receive can block while
// another worker frees the destination, so commit only after rechecking it.
long __pz_os_msgrcv(int id, void *p, unsigned long n, long type, int flags, void *d) {
    if (n > ~0UL - sizeof(long)) __builtin_trap();
    __pz_output(d, p, sizeof(long) + n);
    void *tmp = malloc(sizeof(long) + n);
    if (!tmp) { errno = 12; return -1; }
    long r = msgrcv(id, tmp, n, type, flags);
    if (r >= 0) __pz_commit(d, p, tmp, sizeof(long) + r);
    free(tmp);
    return r;
}

int __pz_os_msgsnd(int id, const void *p, unsigned long n, int flags, void *d) {
    if (n > ~0UL - sizeof(long) || sizeof(long) + n > __pz_room(d, p, 0)) __builtin_trap();
    void *tmp = malloc(sizeof(long) + n);
    if (!tmp) { errno = 12; return -1; }
    __pz_input(d, p, tmp, sizeof(long) + n);
    int r = msgsnd(id, tmp, n, flags);
    free(tmp);
    return r;
}

int __pz_os_semop(int id, struct sembuf *ops, unsigned long n, void *d) {
    if (!n) { errno = 22; return -1; }
    if (n > __pz_room(d, ops, 0) / sizeof *ops) __builtin_trap();
    struct sembuf *tmp = malloc(n * sizeof *ops);
    if (!tmp) { errno = 12; return -1; }
    __pz_input(d, ops, tmp, n * sizeof *ops);
    int r = semop(id, tmp, n);
    free(tmp);
    return r;
}

// FTLC's resolver returns up to eight addresses with three socket types
// each. Only the scalar fields and address bytes cross the native boundary.
struct __pz_answers {
    struct {
        int family, type, protocol;
        unsigned len;
        struct sockaddr_in6 address;
    } entries[24];
    char canon[256];
};

static int __pz_resolver;

// The checked caller gets the hidden capabilities through the OS wrapper.
int __pz_lookup(const char *node, const char *service, const struct addrinfo *hints,
                struct __pz_answers *out) { __builtin_trap(); }

int __pz_os___pz_lookup(const char *node, const char *service, const struct addrinfo *hints,
                        struct __pz_answers *out, void *nd, void *sd, void *hd, void *od) {
    struct addrinfo copy = {0}, *head;
    if (hints) __pz_input(hd, hints, &copy, __builtin_offsetof(struct addrinfo, ai_addrlen));
    char *host = node ? __pz_text(nd, node) : 0;
    char *port = service ? __pz_text(sd, service) : 0;
    // Forward and reverse lookup share FTLC's canonical-name buffer.
    if (__builtin_ftl_threads_used() && __ftl_threaded) __ftl_mutex_lock(&__pz_resolver);
    int rc = getaddrinfo(host, port, &copy, &head);
    if (__builtin_ftl_threads_used() && __ftl_threaded) __ftl_mutex_unlock(&__pz_resolver);
    free(host);
    free(port);
    if (rc) return rc;
    struct __pz_answers tmp = {0};
    int n = 0;
    for (struct addrinfo *p = head; p; p = p->ai_next) {
        if (n == 24 || p->ai_addrlen > sizeof tmp.entries[n].address) __builtin_trap();
        tmp.entries[n].family = p->ai_family;
        tmp.entries[n].type = p->ai_socktype;
        tmp.entries[n].protocol = p->ai_protocol;
        tmp.entries[n].len = p->ai_addrlen;
        memcpy(&tmp.entries[n].address, p->ai_addr, p->ai_addrlen);
        ++n;
    }
    if (head->ai_canonname) {
        unsigned long size = strlen(head->ai_canonname) + 1;
        if (size > sizeof tmp.canon) __builtin_trap();
        memcpy(tmp.canon, head->ai_canonname, size);
    }
    freeaddrinfo(head);
    __pz_commit(od, out, &tmp, sizeof tmp);
    return n;
}

void __pz_checked_freeaddrinfo(struct addrinfo *p) {
    while (p) {
        struct addrinfo *next = p->ai_next;
        free(p->ai_canonname);
        free(p);
        p = next;
    }
}

int __pz_checked_getaddrinfo(const char *node, const char *service, const struct addrinfo *hints,
                             struct addrinfo **result) {
    struct __pz_answers answers;
    int n = __pz_lookup(node, service, hints, &answers);
    if (n < 0) return n;
    struct addrinfo *head = 0;
    while (n) {
        --n;
        struct addrinfo *p = calloc(1, sizeof *p + answers.entries[n].len);
        if (!p) { __pz_checked_freeaddrinfo(head); return -10; }
        p->ai_family = answers.entries[n].family;
        p->ai_socktype = answers.entries[n].type;
        p->ai_protocol = answers.entries[n].protocol;
        p->ai_addrlen = answers.entries[n].len;
        p->ai_addr = (void *)(p + 1);
        memcpy(p->ai_addr, &answers.entries[n].address, p->ai_addrlen);
        p->ai_next = head;
        head = p;
    }
    if (*answers.canon && !(head->ai_canonname = strdup(answers.canon))) {
        __pz_checked_freeaddrinfo(head);
        return -10;
    }
    *result = head;
    return 0;
}

// Give each caller a checked snapshot instead of sharing libc's mutable
// host, service and dotted-address buffers across workers.
struct hostent *__pz_checked_gethostbyname(const char *name) {
    struct addrinfo hints = {0};
    hints.ai_family = 2;
    hints.ai_flags = 2;
    hints.ai_socktype = 1;
    struct __pz_answers *a = malloc(sizeof *a);
    int n = __pz_lookup(name, 0, &hints, a);
    if (n < 0) { h_errno = 1; return 0; }
    struct hostent *h = calloc(1, sizeof *h);
    h->h_name = a->canon;
    h->h_aliases = calloc(1, sizeof(char *));
    h->h_addrtype = 2;
    h->h_length = 4;
    h->h_addr_list = calloc(n + 1, sizeof(char *));
    for (int i = 0; i < n; ++i)
        h->h_addr_list[i] = (char *)&((struct sockaddr_in *)&a->entries[i].address)->sin_addr;
    return h;
}

char *__pz_checked_strdup(const char *s);
int __pz_checked_strcmp(const char *a, const char *b);

struct hostent *__pz_checked_gethostbyaddr(const void *addr, unsigned len, int type) {
    if (!(type == 2 && len == 4) && !(type == 10 && len == 16)) {
        h_errno = 3;
        return 0;
    }
    struct sockaddr_in6 sa = {0};
    struct sockaddr_in *v4 = (void *)&sa;
    sa.sin6_family = type;
    void *bytes = type == 2 ? (void *)&v4->sin_addr : (void *)&sa.sin6_addr;
    memcpy(bytes, addr, len);
    char host[256];
    if (getnameinfo((void *)&sa, type == 2 ? sizeof *v4 : sizeof sa, host, sizeof host, 0, 0, 8)) {
        h_errno = 1;
        return 0;
    }
    struct hostent *h = calloc(1, sizeof *h);
    h->h_name = __pz_checked_strdup(host);
    h->h_aliases = calloc(1, sizeof(char *));
    h->h_addrtype = type;
    h->h_length = len;
    h->h_addr_list = calloc(2, sizeof(char *));
    h->h_addr_list[0] = malloc(len);
    memcpy(h->h_addr_list[0], bytes, len);
    return h;
}

struct protoent *__pz_checked_getprotobyname(const char *name) {
    int n = !__pz_checked_strcmp(name, "ip") ? 0 : !__pz_checked_strcmp(name, "icmp") ? 1 :
            !__pz_checked_strcmp(name, "tcp") ? 6 : !__pz_checked_strcmp(name, "udp") ? 17 : -1;
    if (n < 0) return 0;
    struct protoent *p = calloc(1, sizeof *p);
    p->p_name = __pz_checked_strdup(name);
    p->p_proto = n;
    p->p_aliases = calloc(1, sizeof(char *));
    return p;
}

int __pz_os___ftl_find_service(const char *name, int port, const char *proto, char *out, char *type,
                               void *nd, void *pd, void *od, void *td) {
    char *s = name ? __pz_text(nd, name) : 0, *p = proto ? __pz_text(pd, proto) : 0;
    char official[64], protocol[16];
    int rc = __ftl_find_service(s, port, p, official, protocol);
    free(s);
    free(p);
    if (rc >= 0) {
        __pz_commit(od, out, official, strlen(official) + 1);
        __pz_commit(td, type, protocol, strlen(protocol) + 1);
    }
    return rc;
}

static struct servent *__pz_checked_service(const char *name, int number, const char *proto) {
    char *official = malloc(64), *protocol = malloc(16);
    int port = __ftl_find_service(name, number, proto, official, protocol);
    if (port < 0) return 0;
    struct servent *s = calloc(1, sizeof *s);
    s->s_name = official;
    s->s_aliases = calloc(1, sizeof(char *));
    s->s_port = htons(port);
    s->s_proto = protocol;
    return s;
}

struct servent *__pz_checked_getservbyname(const char *name, const char *proto) {
    return __pz_checked_service(name, 0, proto);
}

struct servent *__pz_checked_getservbyport(int port, const char *proto) {
    return __pz_checked_service(0, ntohs(port), proto);
}

char *__pz_checked_inet_ntoa(struct in_addr addr) {
    return (char *)inet_ntop(2, &addr, malloc(16), 16);
}

int __pz_os_getnameinfo(const struct sockaddr *sa, unsigned len, char *host, unsigned hl,
                        char *serv, unsigned sl, int flags, void *d, void *hd, void *sd) {
    struct sockaddr_storage tmp = {0};
    if (len < 2) return -6;
    __pz_input(d, sa, &tmp, len < sizeof tmp ? len : sizeof tmp);
    if ((tmp.ss_family == 2 && len < sizeof(struct sockaddr_in)) ||
        (tmp.ss_family == 10 && len < sizeof(struct sockaddr_in6))) return -6;
    char name[256], port[64];
    if (__builtin_ftl_threads_used() && __ftl_threaded) __ftl_mutex_lock(&__pz_resolver);
    int rc = getnameinfo((void *)&tmp, len, host ? name : 0, hl < sizeof name ? hl : sizeof name,
                         serv ? port : 0, sl < sizeof port ? sl : sizeof port, flags);
    if (__builtin_ftl_threads_used() && __ftl_threaded) __ftl_mutex_unlock(&__pz_resolver);
    if (!rc && host && hl) __pz_commit(hd, host, name, strlen(name) + 1);
    if (!rc && serv && sl) __pz_commit(sd, serv, port, strlen(port) + 1);
    return rc;
}

const char *__pz_os_hstrerror(int code, void **result) {
    static struct __pz_header *messages[7];
    __pz_hold(1);
    char *s = __pz_dup_ro(hstrerror(code), &messages[code < 0 ? 5 : code < 5 ? code : 6]);
    __pz_hold(0);
    *result = s;
    return s;
}

const char *__pz_os_gai_strerror(int code, void **result) {
    static struct __pz_header *messages[14];
    __pz_hold(1);
    char *s = __pz_dup_ro(gai_strerror(code), &messages[code <= 0 && code >= -12 ? -code : 13]);
    __pz_hold(0);
    *result = s;
    return s;
}

int __pz_os_inet_aton(const char *src, struct in_addr *dst, void *s, void *d) {
    struct in_addr addr;
    char *text = __pz_text(s, src);
    int rc = inet_aton(text, &addr);
    free(text);
    if (rc && dst) __pz_commit(d, dst, &addr, sizeof addr);
    return rc;
}

int __pz_os_inet_pton(int af, const char *src, void *dst, void *s, void *d) {
    unsigned char addr[16];
    char *text = __pz_text(s, src);
    int rc = inet_pton(af, text, addr);
    free(text);
    if (rc == 1) __pz_commit(d, dst, addr, af == 2 ? 4 : 16);
    return rc;
}

const char *__pz_os_inet_ntop(int af, const void *src, char *dst, unsigned n, void *s, void *d, void **result) {
    unsigned char addr[16];
    char text[48];
    *result = 0;
    if (af == 2 || af == 10) __pz_input(s, src, addr, af == 2 ? 4 : 16);
    if (!inet_ntop(af, addr, text, n < sizeof text ? n : sizeof text)) return 0;
    __pz_commit(d, dst, text, strlen(text) + 1);
    *result = d;
    return dst;
}

unsigned __pz_os_if_nametoindex(const char *name, void *d) {
    char *s = __pz_text(d, name);
    unsigned index = if_nametoindex(s);
    free(s);
    return index;
}

char *__pz_os_if_indextoname(unsigned index, char *name, void *d, void **result) {
    char tmp[16];
    *result = 0;
    __pz_output(d, name, sizeof tmp);
    if (!if_indextoname(index, tmp)) return 0;
    __pz_commit(d, name, tmp, sizeof tmp);
    *result = d;
    return name;
}

int __pz_os_socketpair(int domain, int type, int protocol, int *fds, void *d) {
    int pair[2];
    __pz_output(d, fds, sizeof pair);
    int rc = socketpair(domain, type, protocol, pair);
    if (!rc) __pz_commit(d, fds, pair, sizeof pair);
    return rc;
}

static int __pz_socket_input(int fd, const struct sockaddr *addr, unsigned n, void *d, int local) {
    struct sockaddr_storage tmp;
    if (n > sizeof tmp) { errno = 22; return -1; }
    if (n) __pz_input(d, addr, &tmp, n);
    return local ? bind(fd, (void *)&tmp, n) : connect(fd, (void *)&tmp, n);
}

int __pz_os_bind(int fd, const struct sockaddr *addr, unsigned n, void *d) {
    return __pz_socket_input(fd, addr, n, d, 1);
}

int __pz_os_connect(int fd, const struct sockaddr *addr, unsigned n, void *d) {
    return __pz_socket_input(fd, addr, n, d, 0);
}

// The kernel returns the full address length even when it truncated the
// copy. Never use that returned length as the caller's capacity.
static unsigned __pz_address_capacity(struct sockaddr *addr, unsigned *len, void *d, void *l) {
    unsigned cap;
    __pz_input(l, len, &cap, sizeof cap);
    __pz_output(l, len, sizeof cap);
    if (cap > sizeof(struct sockaddr_storage)) cap = sizeof(struct sockaddr_storage);
    if (cap) __pz_output(d, addr, cap);
    return cap;
}

static int __pz_socket_output(int fd, struct sockaddr *addr, unsigned *len, void *d, void *l, int op, int flags) {
    struct sockaddr_storage tmp = {0};
    unsigned cap = __pz_address_capacity(addr, len, d, l);
    unsigned n = cap;
    int rc = op == 0 ? accept4(fd, (void *)&tmp, &n, flags) : op == 1 ? getsockname(fd, (void *)&tmp, &n) : getpeername(fd, (void *)&tmp, &n);
    if (rc >= 0) {
        if (cap && n) __pz_commit(d, addr, &tmp, n < cap ? n : cap);
        __pz_commit(l, len, &n, sizeof n);
    }
    return rc;
}

int __pz_os_accept4(int fd, struct sockaddr *addr, unsigned *len, int flags, void *d, void *l) {
    return addr ? __pz_socket_output(fd, addr, len, d, l, 0, flags) : accept4(fd, 0, 0, flags);
}

int __pz_os_accept(int fd, struct sockaddr *addr, unsigned *len, void *d, void *l) {
    return __pz_os_accept4(fd, addr, len, 0, d, l);
}

int __pz_os_getsockname(int fd, struct sockaddr *addr, unsigned *len, void *d, void *l) {
    return __pz_socket_output(fd, addr, len, d, l, 1, 0);
}

int __pz_os_getpeername(int fd, struct sockaddr *addr, unsigned *len, void *d, void *l) {
    return __pz_socket_output(fd, addr, len, d, l, 2, 0);
}

// Only accept integer options. Some other options embed native pointers.
static int __pz_int_option(int level, int name) {
    return (level == 1 && (name == 2 || name == 3 || name == 4 || name == 9 || name == 15)) ||
           (level == 6 && name == 1) || (level == 41 && name == 26);
}

int __pz_os_setsockopt(int fd, int level, int name, const void *v, unsigned n, void *d) {
    int value;
    if (!__pz_int_option(level, name)) { errno = 95; return -1; }
    if (n != sizeof value) { errno = 22; return -1; }
    __pz_input(d, v, &value, sizeof value);
    return setsockopt(fd, level, name, &value, n);
}

int __pz_os_getsockopt(int fd, int level, int name, void *v, unsigned *len, void *d, void *l) {
    int value = 0;
    unsigned n;
    // SO_PROTOCOL returns an integer when a caller adopts an existing socket.
    if (!__pz_int_option(level, name) && !(level == 1 && name == 38)) { errno = 95; return -1; }
    __pz_input(l, len, &n, sizeof n);
    __pz_output(l, len, sizeof n);
    if (n > sizeof value) n = sizeof value;
    if (n) __pz_output(d, v, n);
    int rc = getsockopt(fd, level, name, &value, &n);
    if (!rc) {
        if (n > sizeof value) __builtin_trap();
        if (n) __pz_commit(d, v, &value, n);
        __pz_commit(l, len, &n, sizeof n);
    }
    return rc;
}

long __pz_os_sendto(int fd, const void *buf, unsigned long n, int flags, const struct sockaddr *addr,
                    unsigned len, void *d, void *ad) {
    // MSG_ZEROCOPY could retain the buffer after the call returns.
    if (flags & 0x4000000) { errno = 95; return -1; }
    if (n && __pz_room(d, buf, 0) < n) __builtin_trap();
    struct sockaddr_storage tmp;
    if (addr && len > sizeof tmp) { errno = 22; return -1; }
    if (addr && len) __pz_input(ad, addr, &tmp, len);
    return sendto(fd, buf, n, flags, addr ? (void *)&tmp : 0, len);
}

long __pz_os_send(int fd, const void *buf, unsigned long n, int flags, void *d) {
    return __pz_os_sendto(fd, buf, n, flags, 0, 0, d, 0);
}

long __pz_os_recvfrom(int fd, void *buf, unsigned long n, int flags, struct sockaddr *addr,
                      unsigned *len, void *d, void *ad, void *ld) {
    if (n) __pz_output(d, buf, n);
    struct sockaddr_storage tmp = {0};
    unsigned cap = addr ? __pz_address_capacity(addr, len, ad, ld) : 0, size = cap;
    long got = recvfrom(fd, buf, n, flags, addr ? (void *)&tmp : 0, addr ? &size : 0);
    if (got > 0) __pz_written(d, buf, (unsigned long)got < n ? (unsigned long)got : n);
    if (got >= 0 && addr) {
        if (cap && size) __pz_commit(ad, addr, &tmp, size < cap ? size : cap);
        __pz_commit(ld, len, &size, sizeof size);
    }
    return got;
}

long __pz_os_recv(int fd, void *buf, unsigned long n, int flags, void *d) {
    return __pz_os_recvfrom(fd, buf, n, flags, 0, 0, d, 0, 0);
}

int __pz_poll(struct pollfd *fds, unsigned long n, int timeout) { __builtin_trap(); }

int __pz_os___pz_poll(struct pollfd *fds, unsigned long n, int timeout, void *d) {
    if (n && n > __pz_room(d, fds, 1) / sizeof *fds) __builtin_trap();
    int rc = poll(fds, n, timeout);
    if (rc >= 0 && n) __pz_written(d, fds, n * sizeof *fds);
    return rc;
}

int __pz_os_select(int n, fd_set *r, fd_set *w, fd_set *e, struct timeval *tv,
                   void *rd, void *wd, void *ed, void *td) {
    if (n < 0 || n > 8 * sizeof(fd_set)) { errno = 22; return -1; }
    unsigned bytes = ((n + 63) / 64) * 8;
    struct timeval tmp;
    if (tv) { __pz_output(td, tv, sizeof tmp); __pz_input(td, tv, &tmp, sizeof tmp); }
    if (r && bytes) __pz_output(rd, r, bytes);
    if (w && bytes) __pz_output(wd, w, bytes);
    if (e && bytes) __pz_output(ed, e, bytes);
    int rc = select(n, r, w, e, tv ? &tmp : 0);
    if (tv) __pz_commit(td, tv, &tmp, sizeof tmp);
    if (rc >= 0) {
        if (r) __pz_written(rd, r, bytes);
        if (w) __pz_written(wd, w, bytes);
        if (e) __pz_written(ed, e, bytes);
    }
    return rc;
}

int __pz_os_pipe2(int *fds, int flags, void *d) {
    int pair[2];
    __pz_output(d, fds, sizeof pair);
    int status = pipe2(pair, flags);
    if (!status) __pz_commit(d, fds, pair, sizeof pair);
    return status;
}

int __pz_os_pipe(int *fds, void *d) {
    return __pz_os_pipe2(fds, 0, d);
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
    struct utimbuf tmp;
    if (times) __pz_input(td, times, &tmp, sizeof tmp);
    char *s = __pz_text(pd, path);
    int status = utime(s, times ? &tmp : 0);
    free(s);
    return status;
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

int __pz_os_clock_getres(int id, struct timespec *out, void *d) {
    struct timespec ts;
    if (out) __pz_output(d, out, sizeof ts);
    int status = clock_getres(id, out ? &ts : 0);
    if (out && !status) __pz_commit(d, out, &ts, sizeof ts);
    return status;
}

int __pz_os_nanosleep(const long *req, long *rem, void *rd, void *md) {
    long time[2], left[2];
    __pz_input(rd, req, time, sizeof time);
    if (rem) __pz_output(md, rem, sizeof left);
    int status = nanosleep(time, rem ? left : 0);
    if (status && errno == 4 && rem) __pz_commit(md, rem, left, sizeof left);
    return status;
}

// Only pass private storage to Linux. The request determines both the
// size and direction, so an unknown request cannot use a caller's pointer.
int __pz_os_ioctl(int fd, unsigned long request, va_list ap, void *al) {
    unsigned long n;
    switch (request) {
    case 0x5413: case 0x5414: n = 8; break; // TIOCGWINSZ, TIOCSWINSZ
    case 0x541b: case 0x5421: n = 4; break; // FIONREAD, FIONBIO
    default: errno = 95; return -1;
    }
    void *p;
    __pz_input(al, ap, &p, sizeof p);
    unsigned long off = (unsigned long)ap - (unsigned long)al;
    struct __pz_header *h = (struct __pz_header *)al - 1;
    void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
    if (!shadow || off % 8) __builtin_trap();
    void *d = __pz_unbox(shadow[off / 8]);
    unsigned long tmp = 0;
    if (request == 0x5414 || request == 0x5421) {
        __pz_input(d, p, &tmp, n);
        return ioctl(fd, request, (long)&tmp);
    }
    __pz_output(d, p, n);
    int status = ioctl(fd, request, (long)&tmp);
    if (!status) __pz_commit(d, p, &tmp, n);
    return status;
}

char *__pz_os_ttyname(int fd, void **result) {
    static struct {
        struct __pz_header h;
        char buf[128];
    } out;
    __pz_hold(1);
    char *s = ttyname(fd);
    if (s) {
        out.h.upper = out.buf + sizeof out.buf;
        out.h.aux = PZ_FLAG_GLOBAL | PZ_FLAG_READONLY;
        memcpy(out.buf, s, strlen(s) + 1);
    }
    __pz_hold(0);
    *result = s ? out.buf : 0;
    return *result;
}

int __pz_os_tcgetattr(int fd, struct termios *t, void *d) {
    struct termios tmp = {0};
    __pz_output(d, t, sizeof tmp);
    int status = tcgetattr(fd, &tmp);
    if (!status) __pz_commit(d, t, &tmp, sizeof tmp);
    return status;
}

int __pz_os_tcsetattr(int fd, int how, const struct termios *t, void *d) {
    struct termios tmp;
    __pz_input(d, t, &tmp, sizeof tmp);
    return tcsetattr(fd, how, &tmp);
}

unsigned __pz_os_cfgetospeed(const struct termios *t, void *d) {
    struct termios tmp;
    __pz_input(d, t, &tmp, sizeof tmp);
    return cfgetospeed(&tmp);
}

unsigned __pz_os_cfgetispeed(const struct termios *t, void *d) {
    struct termios tmp;
    __pz_input(d, t, &tmp, sizeof tmp);
    return cfgetispeed(&tmp);
}

#define PZ_SET_SPEED(fn) \
int __pz_os_##fn(struct termios *t, unsigned speed, void *d) { \
    struct termios tmp; \
    __pz_input(d, t, &tmp, sizeof tmp); \
    int status = fn(&tmp, speed); \
    if (!status) __pz_commit(d, t, &tmp, sizeof tmp); \
    return status; \
}
PZ_SET_SPEED(cfsetispeed)
PZ_SET_SPEED(cfsetospeed)
#undef PZ_SET_SPEED

int __pz_os_getitimer(int which, struct itimerval *v, void *d) {
    struct itimerval tmp;
    int rc = getitimer(which, &tmp);
    if (!rc) __pz_commit(d, v, &tmp, sizeof tmp);
    return rc;
}

int __pz_os_setitimer(int which, const struct itimerval *v, struct itimerval *old, void *vd, void *od) {
    struct itimerval tmp = {0}, previous;
    if (v) __pz_input(vd, v, &tmp, sizeof tmp);
    if (old) __pz_output(od, old, sizeof previous);
    int rc = setitimer(which, &tmp, old ? &previous : 0);
    if (!rc && old) __pz_commit(od, old, &previous, sizeof previous);
    return rc;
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
    struct timespec tmp[2];
    if (ts) __pz_input(td, ts, tmp, sizeof tmp);
    char *s = __pz_text(pd, path);
    int status = utimensat(fd, s, ts ? tmp : 0, flags);
    free(s);
    return status;
}

int __pz_os_utimes(const char *path, const struct timeval *tv, void *pd, void *td) {
    struct timeval tmp[2];
    if (tv) __pz_input(td, tv, tmp, sizeof tmp);
    char *s = __pz_text(pd, path);
    int status = utimes(s, tv ? tmp : 0);
    free(s);
    return status;
}

int __pz_os_futimens(int fd, const struct timespec *ts, void *td) {
    struct timespec tmp[2];
    if (ts) __pz_input(td, ts, tmp, sizeof tmp);
    return futimens(fd, ts ? tmp : 0);
}

// FTLC returns literals for locale names and UTC, and a fixed table of
// abbreviations for local time. Copy each distinct string into a permanent
// read-only inline-header object so old pointers stay valid across calls. The
// caller holds the tables.
static char *__pz_literal(const char *s) {
    // nl_langinfo adds 44 date/time strings and six other possible results.
    static struct { const char *orig; struct __pz_header *h; } strings[256 + 8 + 50];
    if (!s) return 0;
    for (int i = 0; i < (int)(sizeof strings / sizeof *strings); ++i) {
        if (strings[i].orig && strings[i].orig != s) continue;
        strings[i].orig = s;
        return __pz_dup_ro(s, &strings[i].h);
    }
    __builtin_trap();
}

int __pz_os_fnmatch(const char *pattern, const char *name, int flags, void *pd, void *nd) {
    char *p = __pz_text(pd, pattern), *s = __pz_text(nd, name);
    int status = fnmatch(p, s, flags);
    free(p);
    free(s);
    return status;
}

// FTLC's C and UTF-8 encoders have no shift state. Only the bytes that
// represent this character need space in the caller's buffer.
unsigned long __pz_os_wcrtomb(char *s, int wc, mbstate_t *state, void *d, void *sd) {
    char tmp[4];
    unsigned long n = wcrtomb(s ? tmp : 0, wc, 0);
    if (s && n != (unsigned long)-1) __pz_commit(d, s, tmp, n);
    return n;
}

int __pz_os_wctomb(char *s, int wc, void *d) {
    char tmp[4];
    int n = wctomb(s ? tmp : 0, wc);
    if (s && n > 0) __pz_commit(d, s, tmp, n);
    return n;
}

char *__pz_os_nl_langinfo(int item, void **result) {
    __pz_hold(1);
    char *s = __pz_literal(nl_langinfo(item));
    __pz_hold(0);
    *result = s;
    return s;
}

char *__pz_os_setlocale(int cat, const char *name, void *d, void **result) {
    char *copy = name ? __pz_text(d, name) : 0;
    __pz_hold(1);
    char *s = __pz_literal(setlocale(cat, copy));
    __pz_hold(0);
    free(copy);
    *result = s;
    return s;
}

struct lconv *__pz_os_localeconv(void **result) {
    static struct {
        struct __pz_header h;
        struct lconv lc;
    } out;
    static void *shadow[(sizeof(struct lconv) + 7) / 8];
    __pz_hold(1);
    struct lconv *lc = localeconv();
    // The first ten members are strings. The rest are single bytes.
    _Static_assert(__builtin_offsetof(struct lconv, int_frac_digits) == 80, "lconv layout");
    struct lconv copy = *lc;
    for (int i = 0; i < 10; ++i) shadow[i] = ((char **)&copy)[i] = __pz_literal(((char **)lc)[i]);
    // Another worker may be reading the previous result, which is the same.
    out.lc = copy;
    out.h.upper = &out.lc + 1;
    out.h.aux = (unsigned long)shadow | PZ_FLAG_GLOBAL | PZ_FLAG_READONLY | PZ_FLAG_GLOB_AUX;
    __pz_hold(0);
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
    __pz_hold(1);
    char *zone = __pz_literal(tmp->tm_zone);
    __pz_hold(0);
    __pz_output(d, out, sizeof *tmp);
    struct __pz_header *h = (struct __pz_header *)d - 1;
    if (!(h->aux & PZ_ADDR_MASK)) __pz_gc_ensure_aux(__pz_thread_get(), h);
    tmp->tm_zone = zone;
    __pz_commit(d, out, tmp, sizeof *tmp);
    if (zone && *__pz_marking_ptr) __pz_gc_store_barrier(__pz_thread_get(), zone);
    ((void **)(h->aux & PZ_ADDR_MASK))[slot] = zone;
}

#define PZ_CALENDAR(fn) \
struct tm *__pz_os_##fn##_r(const long *t, struct tm *out, void *td, \
                            void *d, void **result) { \
    struct tm tmp = {0}; \
    long when; \
    __pz_input(td, t, &when, sizeof when); \
    __pz_output(d, out, sizeof tmp); \
    *result = 0; \
    if (!fn##_r(&when, &tmp)) return 0; \
    __pz_export_tm(d, out, &tmp); \
    *result = d; \
    return out; \
} \
struct tm *__pz_os_##fn(const long *t, void *td, void **result) { \
    return __pz_os_##fn##_r(t, &__pz_cal.tm, td, &__pz_cal.tm, result); \
}
PZ_CALENDAR(localtime)
PZ_CALENDAR(gmtime)

static char *__pz_copy_time(char *s, void **result) {
    if (s) __pz_commit(__pz_ctime.buf, __pz_ctime.buf, s, strlen(s) + 1);
    *result = s ? __pz_ctime.buf : 0;
    return *result;
}

char *__pz_os_ctime(const long *t, void *td, void **result) {
    long when;
    __pz_input(td, t, &when, sizeof when);
    return __pz_copy_time(ctime(&when), result);
}

char *__pz_os_asctime(const struct tm *t, void *td, void **result) {
    struct tm tmp;
    __pz_input(td, t, &tmp, sizeof tmp);
    tmp.tm_zone = 0;
    return __pz_copy_time(asctime(&tmp), result);
}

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
    __pz_output(d, tm, sizeof *tm);
    struct tm tmp = *tm;
    tmp.tm_zone = 0;
    char *text = __pz_text(sd, s), *format = __pz_text(fd, fmt);
    char *end = strptime(text, format, &tmp);
    if (end) end = (char *)s + (end - text);
    free(text);
    free(format);
    *result = end ? sd : 0;
    if (end && tmp.tm_zone) __pz_export_tm(d, tm, &tmp);
    else if (end) __pz_commit(d, tm, &tmp, __builtin_offsetof(struct tm, tm_zone));
    return end;
}

unsigned long __pz_os_strftime(char *out, unsigned long n, const char *fmt, const struct tm *tm,
                               void *od, void *fd, void *d) {
    struct tm tmp;
    __pz_input(d, tm, &tmp, sizeof tmp);
    if (tmp.tm_zone) {
        struct __pz_header *h = (struct __pz_header *)d - 1;
        void **shadow = (void **)(h->aux & PZ_ADDR_MASK);
        tmp.tm_zone = __pz_text(shadow ? __pz_unbox(shadow[__pz_zone_slot(d, tm)]) : 0, tmp.tm_zone);
    }
    char *format = __pz_text(fd, fmt), *zone = (char *)tmp.tm_zone, *buf = 0;
    unsigned long len = 0;
    if (n) {
        __pz_output(od, out, n);
        // The destination might overlap the format or the zone string.
        buf = malloc(n);
        if (buf) len = strftime(buf, n, format, &tmp);
        if (buf && (len || !*format)) __pz_commit(od, out, buf, len + 1);
    }
    free(buf);
    free(zone);
    free(format);
    return len;
}

// A native handler can interrupt the collector or a shadow store. It only
// records a number. Checked callbacks run with ordinary roots and dispatch.
static volatile int __pz_pending[65];
volatile int __pz_pending_any;
static void __pz_note(int sig) {
    __pz_pending[sig] = 1;
    __atomic_store_n(&__pz_pending_any, 1, __ATOMIC_RELEASE);
}

static int __pz_install(int sig, int kind, int flags, unsigned long mask) {
    // Only defer notification signals. In particular, never return from a
    // synchronous fault to the instruction that caused it.
    if (kind == 2 && sig != 1 && sig != 2 && sig != 3 && sig != 10 && sig != 12 && sig != 13 && sig != 14 &&
        sig != 15 && sig != 17 && sig != 20 && sig != 24 && sig != 25) {
        errno = 95;
        return -1;
    }
    __pz_hold(1);
    __sighandler_t handler = kind == 2 ? __pz_note : kind ? SIG_IGN : SIG_DFL;
    __sighandler_t old;
    if (flags == 0x10000000 && !mask) old = signal(sig, handler);
    else {
        struct sigaction action = {0}, previous;
        action.sa_handler = handler;
        action.sa_mask.__bits[0] = mask;
        action.sa_flags = flags;
        old = sigaction(sig, kind < 0 ? 0 : &action, &previous) ? SIG_ERR : previous.sa_handler;
    }
    __pz_hold(0);
    if (old == SIG_ERR) return -1;
    if (kind == 0 || kind == 1) __pz_pending[sig] = 0;
    return old == SIG_DFL ? 0 : old == SIG_IGN ? 1 : 2;
}

char *__pz_os_strsignal(int sig, void **result) {
    static struct __pz_header *names[65];
    if ((unsigned)sig >= 65) sig = 0;
    __pz_hold(1);
    char *s = __pz_dup_ro(strsignal(sig), &names[sig]);
    __pz_hold(0);
    *result = s;
    return s;
}

int __pz_os_sigprocmask(int how, const sigset_t *set, sigset_t *old, void *sd, void *od) {
    sigset_t mask, prev = {0};
    if (set) __pz_input(sd, set, &mask, sizeof mask);
    if (old) __pz_output(od, old, sizeof prev);
    int rc = sigprocmask(how, set ? &mask : 0, old ? &prev : 0);
    if (!rc && old) __pz_commit(od, old, &prev, sizeof prev);
    return rc;
}

int __pz_os_sigwait(const sigset_t *set, int *sig, void *sd, void *d) {
    sigset_t mask;
    int value;
    __pz_input(sd, set, &mask, sizeof mask);
    __pz_output(d, sig, sizeof value);
    int rc = sigwait(&mask, &value);
    if (!rc) __pz_commit(d, sig, &value, sizeof value);
    return rc;
}

int __pz_os_sigtimedwait(const sigset_t *set, siginfo_t *info, const struct timespec *timeout,
                         void *sd, void *id, void *td) {
    sigset_t mask;
    siginfo_t tmp = {0};
    struct timespec ts;
    __pz_input(sd, set, &mask, sizeof mask);
    if (timeout) __pz_input(td, timeout, &ts, sizeof ts);
    if (info) __pz_output(id, info, sizeof tmp);
    int rc = sigtimedwait(&mask, &tmp, timeout ? &ts : 0);
    if (rc > 0 && info) __pz_commit(id, info, &tmp, sizeof tmp);
    return rc;
}

int __pz_os_sigfillset(sigset_t *set, void *d) {
    __pz_output(d, set, sizeof *set);
    int rc = sigfillset(set);
    __pz_written(d, set, sizeof *set);
    return rc;
}

int __pz_os_sigpending(sigset_t *set, void *d) {
    sigset_t tmp;
    int rc = sigpending(&tmp);
    if (!rc) __pz_commit(d, set, &tmp, sizeof tmp);
    return rc;
}

int __pz_os_sigemptyset(sigset_t *set, void *d) {
    __pz_output(d, set, sizeof *set);
    int rc = sigemptyset(set);
    __pz_written(d, set, sizeof *set);
    return rc;
}

static int __pz_take(void) {
    __atomic_store_n(&__pz_pending_any, 0, __ATOMIC_SEQ_CST);
    for (int i = 1; i <= 64; ++i) {
        if (__pz_pending[i] && __atomic_exchange_n(&__pz_pending[i], 0, __ATOMIC_ACQUIRE)) {
            for (int j = i + 1; j <= 64; ++j) {
                if (__pz_pending[j]) {
                    __atomic_store_n(&__pz_pending_any, 1, __ATOMIC_RELEASE);
                    break;
                }
            }
            return i;
        }
    }
    return 0;
}

static struct {
    __sighandler_t handlers[65];
    unsigned long masks[65];
    int flags[65];
} __pz_signals;

void __pz_checked_deliver(void) {
    int saved = errno, sig;
    while ((sig = __pz_take())) {
        __sighandler_t h = __pz_signals.handlers[sig];
        if (h != SIG_DFL && h != SIG_IGN) {
            sigset_t mask = {0}, prior;
            mask.__bits[0] = __pz_signals.masks[sig] | (1UL << (sig - 1));
            if (sigprocmask(0, &mask, &prior)) __builtin_trap();
            h(sig);
            if (sigprocmask(2, &prior, 0)) __builtin_trap();
        }
    }
    errno = saved;
}

int __pz_checked_poll(struct pollfd *fds, unsigned long n, int timeout) {
    __pz_checked_deliver();
    int rc = __pz_poll(fds, n, timeout);
    __pz_checked_deliver();
    return rc;
}

__sighandler_t __pz_checked_signal(int sig, __sighandler_t h) {
    __pz_checked_deliver();
    if (h == SIG_ERR) { errno = 22; return SIG_ERR; }
    int old = __pz_install(sig, h == SIG_DFL ? 0 : h == SIG_IGN ? 1 : 2, 0x10000000, 0);
    if (old < 0) return SIG_ERR;
    __sighandler_t prev = __pz_signals.handlers[sig];
    __pz_signals.handlers[sig] = h;
    __pz_signals.masks[sig] = 0;
    __pz_signals.flags[sig] = 0x10000000;
    return old == 0 ? SIG_DFL : old == 1 ? SIG_IGN : prev;
}

// Return only checked handlers, never the native notification trampoline.
int __pz_checked_sigaction(int sig, const struct sigaction *act, struct sigaction *old) {
    __pz_checked_deliver();
    int flags = act ? act->sa_flags : 0;
    // The kernel applies SA_RESTART and SA_RESETHAND to the notification handler.
    if (flags & ~0x90000000U) { errno = 95; return -1; }
    unsigned long mask = act ? act->sa_mask.__bits[0] : 0;
    __sighandler_t h = act ? act->sa_handler : SIG_DFL;
    if (h == SIG_ERR) { errno = 22; return -1; }
    int prev = __pz_install(sig, !act ? -1 : h == SIG_DFL ? 0 : h == SIG_IGN ? 1 : 2, flags, mask);
    if (prev < 0) return -1;
    if (old) {
        memset(old, 0, sizeof *old);
        old->sa_handler = prev == 0 ? SIG_DFL : prev == 1 ? SIG_IGN : __pz_signals.handlers[sig];
        old->sa_mask.__bits[0] = __pz_signals.masks[sig];
        old->sa_flags = __pz_signals.flags[sig];
    }
    if (act) {
        __pz_signals.handlers[sig] = h;
        __pz_signals.masks[sig] = mask;
        __pz_signals.flags[sig] = flags;
    }
    return 0;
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

static int __pz_pause(int replace, unsigned long bits) {
    // Block delivery between checking the flags and entering sigsuspend.
    sigset_t mask, old;
    sigfillset(&mask);
    if (sigprocmask(0, &mask, &old)) return -1;
    int i = 1;
    mask.__bits[0] = replace ? bits : old.__bits[0];
    while (i <= 64 && (!__pz_pending[i] || (mask.__bits[0] & (1UL << (i - 1))))) ++i;
    if (i > 64) sigsuspend(&mask);
    sigprocmask(2, &old, 0);
    errno = 4;
    return -1;
}

int __pz_checked_pause(void) {
    int status = __pz_pause(0, 0);
    __pz_checked_deliver();
    return status;
}

int __pz_checked_sigsuspend(const sigset_t *set) {
    int status = __pz_pause(1, set->__bits[0]);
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

// FTLC locks a stream while it refills or flushes, but not while it changes
// its position, flags or buffers. Hold the lock for the whole operation.
// stdin's position is thread-local, so taking its lock also loads it.
static struct __ftl_flock *__pz_claim(FILE *fp) {
    if ((unsigned long)fp - 1 >= __FTL_STREAMS) __builtin_trap();
    if (__builtin_ftl_threads_used() && __ftl_threaded)
        return (long)fp == 1 ? __ftl_sin_take() : __ftl_flock_take(fp);
    return 0;
}
static void __pz_unclaim(FILE *fp, struct __ftl_flock *l) {
    if (__builtin_ftl_threads_used() && __ftl_threaded) {
        if ((long)fp == 1) __ftl_sin_give(l);
        else __ftl_flock_drop(l);
    }
}
// These let a checked loop keep the stream to itself. The loop then reads with
// __pz_next, which relies on this check of the handle.
static void __pz_hold_stream(long fp) {
    if ((unsigned long)fp - 1 >= __FTL_STREAMS) __builtin_trap();
    flockfile((FILE *)fp);
}
static void __pz_drop_stream(long fp) { funlockfile((FILE *)fp); }
static int __pz_next(long fp) { return getc_unlocked((FILE *)fp); }

void __pz_os___ftl_osb_take(void) { __ftl_osb_take(); }
void __pz_os_flockfile(FILE *fp, void *fd) { __pz_hold_stream((long)fp); }
void __pz_os_funlockfile(FILE *fp, void *fd) {
    if ((unsigned long)fp - 1 >= __FTL_STREAMS) __builtin_trap();
    __pz_drop_stream((long)fp);
}

// Match the plain port's gnulib stream operations without exposing the
// stream table or its native buffers to checked callers.
unsigned long __freadahead(FILE *fp) {
    unsigned fd = fileno(fp);
    if (!fd) return __ftl_ilen - __ftl_ipos;
    if (fd < 3 || fd >= __FTL_STREAMS) return 0;
    struct __ftl_stream *s = &__ftl_files[fd];
    long end = s->boff + s->len;
    return s->boff <= s->pos && s->pos < end ? end - s->pos : 0;
}

int __freading(FILE *fp) {
    unsigned fd = fileno(fp);
    if (fd < 3 || fd >= __FTL_STREAMS) return fd == 0;
    struct __ftl_stream *s = &__ftl_files[fd];
    return s->readable && !s->wn && (s->len || s->eof || (fcntl(fd, 3) & 3) == 0);
}

void __fseterr(FILE *fp) {
    unsigned fd = fileno(fp);
    if (fd < 3) __ftl_std_err |= 1 << fd;
    else if (fd < __FTL_STREAMS) __ftl_files[fd].err = 1;
}

void __fpurge(FILE *fp) {
    unsigned fd = fileno(fp);
    if (!fd) __ftl_ipos = __ftl_ilen;
    else if (fd == 1) __ftl_olen = __ftl_osynced = 0;
    else if (fd >= 3 && fd < __FTL_STREAMS) {
        struct __ftl_stream *s = &__ftl_files[fd];
        s->pos += __freadahead(fp);
        s->len = s->wn = s->ungot = 0;
    }
}

#define PZ_STREAM(type, fn) type __pz_os_##fn(FILE *fp, void *fd) { \
    struct __ftl_flock *l = __pz_claim(fp); type r = fn(fp); __pz_unclaim(fp, l); return r; }
PZ_STREAM(int, fclose)
PZ_STREAM(int, pclose)
PZ_STREAM(int, feof)
PZ_STREAM(int, ferror)
PZ_STREAM(int, fgetc)
PZ_STREAM(int, getc)
PZ_STREAM(int, getc_unlocked)
PZ_STREAM(unsigned long, __fpending)
PZ_STREAM(unsigned long, __freadahead)
PZ_STREAM(int, __freading)
PZ_STREAM(long, ftell)
PZ_STREAM(long, ftello)
#undef PZ_STREAM

#define PZ_PUT(fn) int __pz_os_##fn(int c, FILE *fp, void *fd) { \
    struct __ftl_flock *l = __pz_claim(fp); int r = fn(c, fp); __pz_unclaim(fp, l); return r; }
PZ_PUT(fputc)
PZ_PUT(putc)
PZ_PUT(ungetc)
#undef PZ_PUT

int __pz_os_fileno(FILE *fp, void *fd) {
    if ((unsigned long)fp - 1 >= __FTL_STREAMS) __builtin_trap();
    return fileno(fp);
}
#define PZ_STREAM_VOID(fn) void __pz_os_##fn(FILE *fp, void *fd) { \
    struct __ftl_flock *l = __pz_claim(fp); fn(fp); __pz_unclaim(fp, l); }
PZ_STREAM_VOID(clearerr)
PZ_STREAM_VOID(__fseterr)
PZ_STREAM_VOID(__fpurge)
#undef PZ_STREAM_VOID
void __pz_os_rewind(FILE *fp, void *fd) {
    struct __ftl_flock *l = __pz_claim(fp);
    rewind(fp);
    __pz_unclaim(fp, l);
}
int __pz_os_fseek(FILE *fp, long off, int whence, void *fd) {
    struct __ftl_flock *l = __pz_claim(fp);
    int r = fseek(fp, off, whence);
    __pz_unclaim(fp, l);
    return r;
}
int __pz_os_fseeko(FILE *fp, long off, int whence, void *fd) {
    return __pz_os_fseek(fp, off, whence, fd);
}
int __pz_os_fflush(FILE *fp, void *fd) {
    if (!fp) return fflush(fp); // takes each stream's lock in turn
    struct __ftl_flock *l = __pz_claim(fp);
    int r = fflush(fp);
    __pz_unclaim(fp, l);
    return r;
}
int __pz_close_format(struct __ftl_fprint_save *save, FILE *fp) {
    struct __ftl_flock *l = __pz_claim(fp);
    int r = __ftl_fprint_close(save, fp);
    __pz_unclaim(fp, l);
    return r;
}

int __pz_os_setvbuf(FILE *fp, char *buf, int mode, unsigned long size,
                    void *fd, void *bd) {
    (void)fd;
    // FTLC uses the size hint but never retains the caller's buffer.
    if (buf && size && mode == 0) __pz_output(bd, buf, size);
    struct __ftl_flock *l = __pz_claim(fp);
    int r = setvbuf(fp, buf, mode, size);
    __pz_unclaim(fp, l);
    return r;
}

void __pz_os_setbuf(FILE *fp, char *buf, void *fd, void *bd) {
    __pz_os_setvbuf(fp, buf, buf ? 0 : 2, 8192, fd, bd);
}

FILE *__pz_os_tmpfile(void **result) {
    *result = 0;
    return tmpfile();
}

FILE *__pz_os_fdopen(int fd, const char *mode, void *md, void **result) {
    char *m = __pz_text(md, mode);
    *result = 0;
    FILE *fp = 0;
    if (fd >= __FTL_STREAMS) errno = 24;
    else fp = fdopen(fd, m);
    free(m);
    return fp;
}

void __pz_os_explicit_bzero(void *p, unsigned long n, void *d) {
    if (!n) return;
    __pz_output(d, p, n);
    explicit_bzero(p, n);
    __pz_written(d, p, n);
}

FILE *__pz_os_fmemopen(void *buf, unsigned long n, const char *mode, void *bd, void *md, void **result) {
    *result = 0;
    char *m = __pz_text(md, mode);
    // A writable stream would retain a native alias and write through it on close.
    if (*m != 'r' || strchr(m, '+') || !buf || n > 0x7fffffffffffffffUL) {
        free(m);
        errno = 95;
        return 0;
    }
    if (n && __pz_room(bd, buf, 0) < n) __builtin_trap();
    FILE *fp = fmemopen(buf, n, m);
    free(m);
    if (fp) __ftl_mstreams[(long)fp - 1]->buf = 0;
    return fp;
}

FILE *__pz_os_fopen(const char *path, const char *mode, void *pd,
                    void *md, void **result) {
    char *s = __pz_text(pd, path), *m = __pz_text(md, mode);
    *result = 0;
    FILE *fp = fopen(s, m);
    free(s);
    free(m);
    // FTLC can also open write-only streams outside its stream table.
    if ((unsigned long)fp > __FTL_STREAMS) return __ftl_no_stream(fileno(fp));
    return fp;
}

FILE *__pz_os_freopen(const char *path, const char *mode, FILE *fp,
                      void *pd, void *md, void *fd, void **result) {
    (void)fd;
    char *s = path ? __pz_text(pd, path) : 0, *m = __pz_text(md, mode);
    *result = 0;
    struct __ftl_flock *l = __pz_claim(fp);
    FILE *out = freopen(s, m, fp);
    __pz_unclaim(fp, l);
    free(s);
    free(m);
    if ((unsigned long)out > __FTL_STREAMS) return __ftl_no_stream(fileno(out));
    return out;
}

double __pz_os_frexp(double x, int *exp, void *d) {
    int e;
    __pz_output(d, exp, sizeof e);
    double r = frexp(x, &e);
    __pz_commit(d, exp, &e, sizeof e);
    return r;
}

double __pz_os_remquo(double x, double y, int *quo, void *d) {
    int bits = 0;
    double value = remquo(x, y, &bits);
    __pz_commit(d, quo, &bits, sizeof bits);
    return value;
}

double __pz_os_modf(double x, double *whole, void *d) {
    double integral;
    __pz_output(d, whole, sizeof integral);
    double fraction = modf(x, &integral);
    __pz_commit(d, whole, &integral, sizeof integral);
    return fraction;
}

FILE *__pz_os_popen(const char *cmd, const char *mode, void *cd, void *md, void **result) {
    char *s = __pz_text(cd, cmd), *m = __pz_text(md, mode);
    *result = 0;
    FILE *fp = popen(s, m);
    free(s);
    free(m);
    return fp;
}

int __pz_os_system(const char *cmd, void *d) {
    char *s = cmd ? __pz_text(d, cmd) : 0;
    int status = system(s);
    free(s);
    return status;
}

char *__pz_os_tmpnam(char *buf, void *d, void **result) {
    char tmp[sizeof __pz_tmpnam.buf];
    if (buf) __pz_output(d, buf, sizeof tmp);
    *result = 0;
    __pz_hold(1);
    char *made = tmpnam(tmp);
    __pz_hold(0);
    if (!made) return 0;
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

int __pz_os_getentropy(void *p, unsigned long n, void *d) {
    unsigned char bytes[256];
    if (n > sizeof bytes) {
        errno = 5; // EIO, as in FTLC's getentropy.
        return -1;
    }
    if (n) __pz_output(d, p, n);
    int status = getentropy(bytes, n);
    if (!status && n) __pz_commit(d, p, bytes, n);
    return status;
}

void __pz_os_arc4random_buf(void *p, unsigned long n, void *d) {
    if (!n) return;
    __pz_output(d, p, n);
    arc4random_buf(p, n);
    __pz_written(d, p, n);
}

// FTLC updates its generator without a lock. Nothing in here can wait, so
// the losers only back off, which also lets the winner draw several numbers.
static int __pz_dice;
static void __pz_shake(void) {
    while (__atomic_exchange_n(&__pz_dice, 1, __ATOMIC_ACQUIRE)) {
        for (int i = 0; i < 32; ++i) __builtin_ia32_pause();
        if (__atomic_load_n(&__pz_dice, __ATOMIC_RELAXED)) sched_yield();
    }
}
int __pz_os_rand(void) {
    __pz_shake();
    int r = rand();
    __atomic_store_n(&__pz_dice, 0, __ATOMIC_RELEASE);
    return r;
}
void __pz_os_srand(unsigned seed) {
    __pz_shake();
    srand(seed);
    __atomic_store_n(&__pz_dice, 0, __ATOMIC_RELEASE);
}
long __pz_os_random(void) { return __pz_os_rand(); }
void __pz_os_srandom(unsigned seed) { __pz_os_srand(seed); }

unsigned long __pz_file(void *p, unsigned long width, unsigned long count, FILE *fp,
                        void *d, int input) {
    if (!width || !count) return 0;
    if (count > __pz_room(d, p, input) / width) __builtin_trap();
    struct __ftl_flock *l = __pz_claim(fp);
    // A partial last element changes bytes even though fread omits it
    // from the returned element count. Ask for bytes, then divide.
    unsigned long got = input ? fread(p, 1, width * count, fp) : fwrite(p, width, count, fp);
    __pz_unclaim(fp, l);
    if (!input) return got;
    __pz_written(d, p, got);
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

// FTLC's decoder consumes at most four bytes, even when the caller passes
// MB_CUR_MAX for the last character in a shorter string.
static unsigned long __pz_decode(int *value, const char *s, unsigned long n, mbstate_t *state,
                                 void *sd, void *md) {
    mbstate_t tmp;
    if (state) __pz_input(md, state, &tmp, sizeof tmp);
    unsigned long len = n < 4 ? n : 4;
    if (s && len) {
        unsigned long room = __pz_room(sd, s, 0);
        if (len > room) len = room;
    }
    // The two libc functions have separate implicit conversion states.
    unsigned long r = value ? mbrtowc(value, s, len, state ? &tmp : 0) : mbrlen(s, len, state ? &tmp : 0);
    if (r == (unsigned long)-2 && len < n) __builtin_trap();
    if (state) __pz_commit(md, state, &tmp, sizeof tmp);
    return r;
}

unsigned long __pz_os_mbrlen(const char *s, unsigned long n, mbstate_t *state, void *sd, void *md) {
    return __pz_decode(0, s, n, state, sd, md);
}

unsigned long __pz_os_mbrtowc(int *wc, const char *s, unsigned long n, mbstate_t *state,
                             void *wd, void *sd, void *md) {
    int value = 0;
    unsigned long r = __pz_decode(&value, s, n, state, sd, md);
    if (s && wc && r < (unsigned long)-2) __pz_commit(wd, wc, &value, sizeof value);
    return r;
}

int __pz_os_mbtowc(int *wc, const char *s, unsigned long n, void *wd, void *sd) {
    if (!s) return 0;
    mbstate_t st = {0};
    int value = 0;
    unsigned long len = n < 4 ? n : 4;
    if (len) {
        unsigned long room = __pz_room(sd, s, 0);
        if (len > room) len = room;
    }
    unsigned long r = mbrtowc(&value, s, len, &st);
    if (r == (unsigned long)-2 && len < n) __builtin_trap();
    if (r >= (unsigned long)-2) {
        errno = 84;
        return -1;
    }
    if (wc) __pz_commit(wd, wc, &value, sizeof value);
    return (int)r;
}

int __pz_os_mblen(const char *s, unsigned long n, void *sd) {
    return __pz_os_mbtowc(0, s, n, 0, sd);
}

// These scalar routines go through the same IR pass as application code.
// They need no knowledge of descriptors and never read past a terminator.
unsigned long __pz_checked_mbsrtowcs(int *d, const char **src, unsigned long n, mbstate_t *state) {
    const char *s = *src;
    mbstate_t tmp = {0};
    if (!state) state = &tmp;
    else if (!d) {
        tmp = *state;
        state = &tmp;
    }
    unsigned long k = 0;
    while (!d || k < n) {
        int wc;
        unsigned long r = mbrtowc(&wc, s, 4, state);
        if (r == (unsigned long)-1) {
            if (d) *src = s;
            return r;
        }
        if (d) d[k] = wc;
        if (!r) {
            if (d) *src = 0;
            return k;
        }
        s += r;
        ++k;
    }
    *src = s;
    return k;
}

unsigned long __pz_checked_wcsrtombs(char *d, const int **src, unsigned long n, mbstate_t *state) {
    const int *s = *src;
    unsigned long k = 0;
    while (!d || k < n) {
        char bytes[4];
        int wc = *s;
        unsigned long r = wcrtomb(bytes, wc, state);
        if (r == (unsigned long)-1) {
            if (d) *src = s;
            return r;
        }
        if (d && r > n - k) break;
        if (d) for (unsigned long i = 0; i < r; ++i) d[k + i] = bytes[i];
        if (!wc) {
            if (d) *src = 0;
            return k;
        }
        ++s;
        k += r;
    }
    *src = s;
    return k;
}

wctype_t __pz_os_wctype(const char *name, void *lower) {
    char *s = __pz_text(lower, name);
    wctype_t type = wctype(s);
    free(s);
    return type;
}

unsigned long __pz_checked_wcslen(const int *s) {
    unsigned long n = 0;
    while (s[n]) ++n;
    return n;
}

unsigned long __pz_checked_wcsnlen(const int *s, unsigned long limit) {
    unsigned long n = 0;
    while (n < limit && s[n]) ++n;
    return n;
}

int *__pz_checked_wcsstr(const int *s, const int *needle) {
    unsigned long n = __pz_checked_wcslen(needle);
    if (!n) return (int *)s;
    for (; *s; ++s)
        if (!wcsncmp(s, needle, n)) return (int *)s;
    return 0;
}

int *__pz_checked_wcscpy(int *d, const int *s) {
    int *p = d;
    while ((*p++ = *s++)) {}
    return d;
}

int *__pz_checked_wcscat(int *d, const int *s) {
    __pz_checked_wcscpy(d + __pz_checked_wcslen(d), s);
    return d;
}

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

unsigned long __pz_checked_mbstowcs(int *dst, const char *src, unsigned long n) {
    return __pz_checked_mbsrtowcs(dst, &src, n, 0);
}

unsigned long __pz_checked_wcstombs(char *dst, const int *src, unsigned long n) {
    return __pz_checked_wcsrtombs(dst, &src, n, 0);
}

// FTLC parses wide integers as ASCII. Map the checked byte cursor back
// into the original string so the caller keeps its capability.
long __pz_checked_wcstol(const int *s, int **end, int base) {
    unsigned long n = 0;
    while (s[n] && (unsigned)s[n] < 128) ++n;
    char local[64], *buf = n < sizeof local ? local : malloc(n + 1), *cursor;
    if (!buf) {
        if (end) *end = (int *)s;
        errno = 12;
        return 0;
    }
    for (unsigned long i = 0; i < n; ++i) buf[i] = (char)s[i];
    buf[n] = 0;
    long value = strtol(buf, &cursor, base);
    if (end) *end = (int *)s + (cursor - buf);
    if (buf != local) free(buf);
    return value;
}

int __pz_checked_wcsncmp(const int *a, const int *b, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) {
        int x = a[i], y = b[i];
        if (x != y) return x < y ? -1 : 1;
        if (!x) break;
    }
    return 0;
}

int __pz_checked_wcscmp(const int *a, const int *b) {
    return __pz_checked_wcsncmp(a, b, ~0UL);
}

int __pz_checked_wcscoll(const int *a, const int *b) {
    return __pz_checked_wcscmp(a, b);
}

int *__pz_checked_wcsncpy(int *d, const int *s, unsigned long n) {
    unsigned long i = 0;
    for (; i < n && s[i]; ++i) d[i] = s[i];
    for (; i < n; ++i) d[i] = 0;
    return d;
}

int *__pz_checked_wcschr(const int *s, int c) {
    while (*s && *s != c) ++s;
    return *s == c ? (int *)s : 0;
}

int *__pz_checked_wcsrchr(const int *s, int c) {
    int *last = 0;
    do {
        if (*s == c) last = (int *)s;
    } while (*s++);
    return last;
}

int *__pz_checked_wcstok(int *s, const int *delim, int **save) {
    if (!s && !(s = *save)) { errno = 22; return 0; }
    while (*s && __pz_checked_wcschr(delim, *s)) ++s;
    if (!*s) { *save = 0; return 0; }
    int *start = s;
    while (*s && !__pz_checked_wcschr(delim, *s)) ++s;
    if (*s) { *s = 0; *save = s + 1; }
    else *save = 0;
    return start;
}

int *__pz_checked_wmemcpy(int *d, const int *s, unsigned long n) {
    if (n > ~0UL / sizeof *s) __builtin_trap();
    return (int *)memcpy(d, s, n * sizeof *s);
}

int *__pz_checked_wmemchr(const int *s, int c, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i)
        if (s[i] == c) return (int *)(s + i);
    return 0;
}

int __pz_checked_wmemcmp(const int *a, const int *b, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) {
        int x = a[i], y = b[i];
        if (x != y) return x < y ? -1 : 1;
    }
    return 0;
}

void *__pz_checked_memchr(const void *p, int c, unsigned long n) {
    const unsigned char *s = p;
    for (unsigned long i = 0; i < n; ++i)
        if (s[i] == (unsigned char)c) return (void *)(s + i);
    return 0;
}

void *__pz_checked_memmem(const void *haystack, unsigned long n, const void *needle, unsigned long m) {
    const unsigned char *s = haystack;
    if (!m) return (void *)s;
    if (m > n) return 0;
    for (unsigned long i = 0; i <= n - m; ++i)
        if (!memcmp(s + i, needle, m)) return (void *)(s + i);
    return 0;
}

char *__pz_checked_strchrnul(const char *s, int c) {
    while (*s && *s != (char)c) ++s;
    return (char *)s;
}

char *__pz_checked_strchr(const char *s, int c) {
    char *p = __pz_checked_strchrnul(s, c);
    return *p == (char)c ? p : 0;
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

char *__pz_checked_stpcpy(char *d, const char *s) {
    while ((*d++ = *s++)) {}
    return d - 1;
}

char *__pz_checked_strcpy(char *d, const char *s) {
    __pz_checked_stpcpy(d, s);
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
    __ftl_out_begin();
    __ftl_put_str(s, n);
    __ftl_put_char('\n');
    __ftl_out_end();
    return n < 0x7fffffffUL ? (int)n + 1 : 0x7fffffff;
}

int __pz_checked_fputs(const char *s, FILE *fp) {
    unsigned long n = __pz_checked_strlen(s);
    return fwrite(s, 1, n, fp) == n ? 1 : -1;
}

char *__pz_checked_fgets(char *p, int n, FILE *fp) {
    if (n <= 0) return 0;
    int i = 0, ok = 1;
    __pz_hold_stream((long)fp);
    while (i < n - 1) {
        int c = __pz_next((long)fp);
        if (c < 0) {
            ok = i && !ferror(fp);
            break;
        }
        p[i++] = (char)c;
        if (c == '\n') break;
    }
    __pz_drop_stream((long)fp);
    if (!ok) return 0;
    p[i] = 0;
    return p;
}

// Both output parameters can belong to the caller or to different heap
// objects. Keep the old buffer reachable until realloc succeeds.
static long __pz_checked_line(char **line, unsigned long *capacity, int delim, FILE *fp) {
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
        int c = __pz_next((long)fp);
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

long __pz_checked_getdelim(char **line, unsigned long *capacity, int delim, FILE *fp) {
    __pz_hold_stream((long)fp);
    long n = __pz_checked_line(line, capacity, delim, fp);
    __pz_drop_stream((long)fp);
    return n;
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

void __ftl_x87_put_fmt(const char *, int, int, int, int);

static int __pz_checked_render(const char *fmt, va_list ap) {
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
            else if (*fmt == '\'' || *fmt == 'I') flags |= 1 << 20;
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
        int bytes = 4, bigL = 0;
        if (*fmt == 'h') {
            ++fmt;
            bytes = *fmt == 'h' ? (++fmt, 1) : 2;
        } else if (*fmt == 'l' || *fmt == 'z' || *fmt == 't' || *fmt == 'j') {
            if (*fmt++ == 'l' && *fmt == 'l') ++fmt;
            bytes = 8;
        } else if (*fmt == 'L') {
            ++fmt;
            bigL = 1;
        }
        int c = *fmt++;
        if (c == 's' && bytes == 4) __pz_checked_text(va_arg(ap, char *), width, flags, prec);
        else if (c == 'c' && bytes == 4) __ftl_put_fmt_char(va_arg(ap, int), width, flags);
        else if (c == 'c' && bytes == 8) {
            char text[16];
            int n = wctomb(text, va_arg(ap, int));
            if (n < 0) return -1;
            if (!(flags & 1)) __ftl_pad(' ', width - n);
            __ftl_put_str(text, n);
            if (flags & 1) __ftl_pad(' ', width - n);
        } else if (c == 'p') __ftl_put_fmt_ptr((long)va_arg(ap, void *), width, flags);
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
        } else if (bigL && (c == 'a' || c == 'A' || (c && __pz_checked_strchr("fFeEgG", c)))) {
            long double v = va_arg(ap, long double);
            __ftl_x87_put_fmt((const char *)&v, width, flags, prec, c);
        } else if (c == 'a' || c == 'A') {
            __ftl_put_fmt_hexf(va_arg(ap, double), width, flags, prec, c == 'A');
        } else if (c && __pz_checked_strchr("fFeEgG", c)) {
            __ftl_put_fmt_f64(va_arg(ap, double), width, flags | (c < 'a' ? 64 : 0), prec, c | 32);
        } else abort();
    }
    return 0;
}

int __pz_checked_vfprintf(FILE *fp, const char *fmt, va_list ap) {
    struct __ftl_fprint_save save;
    __ftl_fprint_open(&save);
    int rc = __pz_checked_render(fmt, ap);
    int n = __ftl_fprint_close(&save, fp);
    return rc ? rc : n;
}

int __pz_checked_vprintf(const char *fmt, va_list ap) {
    return __pz_checked_vfprintf(stdout, fmt, ap);
}

int __pz_checked_vsnprintf(char *p, unsigned long n, const char *fmt, va_list ap) {
    struct __ftl_sink_save save;
    __ftl_sink_open(&save, p, n);
    int rc = __pz_checked_render(fmt, ap);
    int count = __ftl_sink_close(&save);
    return rc ? rc : count;
}

int __pz_checked_posix_memalign(void **out, unsigned long alignment, unsigned long size) {
    if (alignment < sizeof(void *) || (alignment & (alignment - 1))) return 22;
    void *p = aligned_alloc(alignment, size);
    if (!p) return 12;
    *out = p;
    return 0;
}

int __pz_checked_vasprintf(char **out, const char *fmt, va_list ap) {
    va_list copy;
    va_copy(copy, ap);
    int n = __pz_checked_vsnprintf(0, 0, fmt, copy);
    va_end(copy);
    if (n < 0) return -1;
    char *p = malloc((unsigned long)n + 1);
    if (!p) return -1;
    if (__pz_checked_vsnprintf(p, (unsigned long)n + 1, fmt, ap) != n) {
        free(p);
        return -1;
    }
    *out = p;
    return n;
}

int __pz_checked_vsprintf(char *p, const char *fmt, va_list ap) {
    return __pz_checked_vsnprintf(p, ~0UL, fmt, ap);
}

// Look ahead only when the conversion needs another byte. In particular,
// scanning a character from a pipe must not wait for a second character.
struct __pz_scan_input {
    FILE *fp;
    const char *s;
    int next;
};

static int __pz_checked_peek(struct __pz_scan_input *in) {
    if (in->next == -2) {
        if (in->fp) in->next = __pz_next((long)in->fp);
        else in->next = *in->s ? (unsigned char)*in->s++ : -1;
    }
    return in->next;
}

static int __pz_checked_scan(FILE *fp, const char *s, const char *fmt, va_list ap) {
    struct __pz_scan_input in = {fp, s, -2};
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
        } else if (c == 'd' || c == 'i' || c == 'u' || c == 'x' || c == 'X' || c == 'o') {
            int neg = in.next == '-';
            if (neg || in.next == '+') { in.next = -2; --width; }
            int base = c == 'x' || c == 'X' ? 16 : c == 'o' ? 8 : 10;
            int digits = 0;
            if ((base == 16 || c == 'i') && width && __pz_checked_peek(&in) == '0') {
                in.next = -2;
                digits = 1;
                if (c == 'i') base = 8;
                if (--width && tolower(__pz_checked_peek(&in)) == 'x') {
                    base = 16;
                    in.next = -2;
                    digits = 0;
                    --width;
                }
            }
            unsigned long v = 0;
            while (width--) {
                int ch = __pz_checked_peek(&in);
                if (!isxdigit(ch)) break;
                int digit = isdigit(ch) ? ch - '0' : tolower(ch) - 'a' + 10;
                if (digit >= base) break;
                v = base * v + digit;
                ++digits;
                in.next = -2;
            }
            if (!digits) break;
            if (neg) v = 0UL - v;
            if (!skip) {
                if (wide && (c == 'd' || c == 'i')) *va_arg(ap, long *) = (long)v;
                else if (wide) *va_arg(ap, unsigned long *) = v;
                else if (c == 'd' || c == 'i') *va_arg(ap, int *) = (int)v;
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
    __pz_hold_stream((long)fp);
    int n = __pz_checked_scan(fp, 0, fmt, ap);
    __pz_drop_stream((long)fp);
    return n;
}

int __pz_checked_vscanf(const char *fmt, va_list ap) {
    return __pz_checked_vfscanf(stdin, fmt, ap);
}
