// Link-time FUGC (libpizlo.so) runtime shim for ftlc --pizlo-object outputs.
// Routes the 11 collector hooks directly into Fil-C's concurrent collector.
#include <stddef.h>
#include <stdint.h>

struct __pz_header {
    void *upper;
    unsigned long aux;
};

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

struct __pz_thread {
    unsigned long stack_limit;
    unsigned char state;
    unsigned tid;
    struct __pz_frame *top_frame;
};

struct filc_stack_limit {
    void *stack_limit;
    void *stack_top;
};

struct filc_object_array_impl {
    size_t num_objects;
    size_t objects_capacity;
    struct __pz_header **objects;
};

struct pas_lock {
    uint32_t lock;
};

struct pas_heap_ref;

extern struct filc_stack_limit filc_compute_stack_limit(void);
extern void filc_initialize(struct filc_stack_limit stack_limit);
extern struct __pz_thread *filc_get_my_thread(void);
extern void filc_enter(struct __pz_thread *t);
extern void filc_exit(struct __pz_thread *t);
extern int filc_current_marking_state;
extern struct __pz_header *filc_allocate(struct __pz_thread *t, size_t size);
extern char *filc_object_ensure_aux_ptr_slow(struct __pz_thread *t, struct __pz_header *h);
extern void filc_free(struct __pz_header *h);
extern void filc_store_barrier_for_lower_slow(struct __pz_thread *t, void *lower);
extern void filc_pollcheck_slow(struct __pz_thread *t, const struct __pz_origin *origin);
extern uint64_t fugc_request_fresh(void);
extern void fugc_wait(uint64_t cycle);
extern int filc_native_zsys_fork_impl(struct __pz_thread *t);
extern struct filc_object_array_impl filc_global_variable_roots;
extern struct pas_lock filc_global_variable_roots_lock;
extern struct pas_heap_ref filc_object_array_heap;
extern void filc_object_array_impl_enlarge(struct filc_object_array_impl *array,
                                           size_t anticipated_size,
                                           struct pas_heap_ref *heap);
extern void pas_lock_lock_slow(struct pas_lock *lock);
extern void pas_lock_unlock_slow(struct pas_lock *lock);

#define PZ_ADDR_MASK     0xffffffffffffUL
#define PZ_MAX_ALLOC     (1UL << 40)

struct __pz_thread *__pz_thread_get(void) {
    return filc_get_my_thread();
}

const int *__pz_gc_marking_ptr(void) {
    return &filc_current_marking_state;
}

unsigned long __pz_gc_collect(struct __pz_thread *t) {
    filc_exit(t);
    fugc_wait(fugc_request_fresh());
    filc_enter(t);
    return 0;
}

struct __pz_header *__pz_gc_alloc(struct __pz_thread *t, unsigned long size) {
    if (size > PZ_MAX_ALLOC) return 0;
    return filc_allocate(t, size);
}

unsigned long __pz_gc_ensure_aux(struct __pz_thread *t, struct __pz_header *h) {
    unsigned long cur = h->aux & PZ_ADDR_MASK;
    if (cur) return cur;
    return (unsigned long)filc_object_ensure_aux_ptr_slow(t, h);
}

void __pz_gc_free(struct __pz_header *h) {
    filc_free(h);
}

struct __pz_header *__pz_gc_realloc(struct __pz_thread *t, struct __pz_header *old, unsigned long n) {
    if (n > PZ_MAX_ALLOC) return 0;
    struct __pz_header *fresh = filc_allocate(t, n);
    if (!fresh) return 0;

    // Root fresh across aux allocation and store barriers using the standard
    // Fil-C frame ABI so we do not depend on internal native-frame offsets.
    static const struct __pz_function_origin fo = {
        { "__pz_gc_realloc", "fugc_rt.c", 1 }, 0, 0, 0, 0, 0
    };
    static const struct __pz_origin orig = { &fo.base, 1, 1 };
    struct {
        struct __pz_frame *parent;
        const struct __pz_origin *origin;
        void *lowers[1];
    } frame;
    frame.parent = t->top_frame;
    frame.origin = &orig;
    frame.lowers[0] = fresh + 1;
    t->top_frame = (struct __pz_frame *)&frame;

    unsigned long old_size = (unsigned long)old->upper - (unsigned long)(old + 1);
    unsigned long kept = n < old_size ? n : old_size;
    if (kept) __builtin_memcpy(fresh + 1, old + 1, kept);

    unsigned long old_aux = old->aux & PZ_ADDR_MASK;
    if (old_aux && kept >= 8) {
        void **new_aux = (void **)__pz_gc_ensure_aux(t, fresh);
        void **src_aux = (void **)old_aux;
        unsigned long words = kept / 8;
        for (unsigned long i = 0; i < words; ++i) {
            void *lo = src_aux[i];
            if (lo) {
                if (filc_current_marking_state) filc_store_barrier_for_lower_slow(t, lo);
                new_aux[i] = lo;
            }
        }
    }
    filc_free(old);
    struct __pz_header *res = (struct __pz_header *)frame.lowers[0] - 1;
    t->top_frame = frame.parent;
    return res;
}

void __pz_gc_store_barrier(struct __pz_thread *t, void *lower) {
    filc_store_barrier_for_lower_slow(t, lower);
}

void __pz_gc_poll(struct __pz_thread *t, const struct __pz_origin *origin) {
    filc_pollcheck_slow(t, origin);
}

void __pz_gc_register_global(struct __pz_thread *t, struct __pz_header *h) {
    (void)t;
    uint32_t expected = 0;
    if (!__atomic_compare_exchange_n(&filc_global_variable_roots_lock.lock, &expected, 1,
                                     0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED))
        pas_lock_lock_slow(&filc_global_variable_roots_lock);
    size_t n = filc_global_variable_roots.num_objects;
    if (n + 1 > filc_global_variable_roots.objects_capacity)
        filc_object_array_impl_enlarge(&filc_global_variable_roots, n + 1, &filc_object_array_heap);
    filc_global_variable_roots.objects[n] = h;
    filc_global_variable_roots.num_objects = n + 1;
    expected = 1;
    if (!__atomic_compare_exchange_n(&filc_global_variable_roots_lock.lock, &expected, 0,
                                     0, __ATOMIC_RELEASE, __ATOMIC_RELAXED))
        pas_lock_unlock_slow(&filc_global_variable_roots_lock);
}

int __pz_gc_fork(void) {
    return filc_native_zsys_fork_impl(filc_get_my_thread());
}

extern int __pz_program_main(int argc, char **argv, char **envp);

int main(int argc, char **argv, char **envp) {
    filc_initialize(filc_compute_stack_limit());
    struct __pz_thread *t = filc_get_my_thread();
    filc_enter(t);
    int rc = __pz_program_main(argc, argv, envp);
    filc_exit(t);
    return rc;
}
