// Link-time FUGC (libpizlo.so) runtime shim for ftlc --pizlo-object outputs.
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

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
    unsigned long padding[13];
    unsigned long data[32];
    unsigned long shadow[32];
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

typedef struct __attribute__((aligned(16))) { void *ptr, *lower; } flight;
extern flight filc_load_ptr_atomic_with_manual_tracking_outline(flight);
extern void filc_store_ptr_atomic_outline(struct __pz_thread *, flight, flight);
extern flight filc_strong_cas_ptr_with_manual_tracking(struct __pz_thread *, flight, long, flight, flight);
extern void filc_memmove(struct __pz_thread *, flight, flight, size_t, const struct __pz_origin *);
extern struct filc_stack_limit filc_compute_stack_limit(void);
extern void filc_initialize(struct filc_stack_limit stack_limit);
extern struct __pz_thread *filc_get_my_thread(void);
extern void filc_enter(struct __pz_thread *t);
extern void filc_exit(struct __pz_thread *t);
extern int filc_current_marking_state;
extern struct __pz_header *filc_allocate(struct __pz_thread *t, size_t size);
extern struct __pz_header *filc_allocate_with_alignment(struct __pz_thread *t, size_t size, size_t alignment);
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

struct __pz_header *__pz_gc_alloc_aligned(struct __pz_thread *t, unsigned long size,
                                          unsigned long align) {
    if (size > PZ_MAX_ALLOC || align < 16 || (align & (align - 1))) return 0;
    return filc_allocate_with_alignment(t, size, align);
}

struct __pz_header *__pz_gc_alloc(struct __pz_thread *t, unsigned long size) {
    if (size > PZ_MAX_ALLOC) return 0;
    return filc_allocate(t, size);
}

unsigned long __pz_gc_ensure_aux(struct __pz_thread *t, struct __pz_header *h) {
    unsigned long cur = h->aux & PZ_ADDR_MASK;
    if (cur) return cur;
    if (h->aux & (1UL << 48)) __builtin_trap();
    return (unsigned long)filc_object_ensure_aux_ptr_slow(t, h);
}

void *__pz_gc_atomic_load(void *lower, void *addr, void **out) {
    flight value = filc_load_ptr_atomic_with_manual_tracking_outline((flight){addr, lower});
    *out = value.lower;
    return value.ptr;
}

void __pz_gc_atomic_store(struct __pz_thread *t, void *lower, void *addr,
                          void *value, void *val_lower) {
    filc_store_ptr_atomic_outline(t, (flight){addr, lower}, (flight){value, val_lower});
}

void *__pz_gc_atomic_rmw(struct __pz_thread *t, void *lower, void *addr,
                         void *value, void *val_lower, unsigned long *rmw) {
    flight slot = {addr, lower}, desired = {value, val_lower};
    // A writer can change just the lower at the same address. Exchange
    // must return the pair from the successful CAS, not an earlier load.
    flight expected = {(void *)rmw[0], NULL};
    for (;;) {
        flight old = filc_strong_cas_ptr_with_manual_tracking(t, slot, 0, expected, desired);
        if (rmw[1] || old.ptr == expected.ptr) {
            rmw[0] = (unsigned long)old.lower;
            return old.ptr;
        }
        expected.ptr = old.ptr;
    }
}

// A checked program may share &errno, but only its owner may revoke it. The
// owner publishes the cell before the program can name it and withdraws it
// after freeing it. The creator raises the limit before a worker starts.
static struct __pz_header *errors[256];
static unsigned error_limit;
static void check_free(struct __pz_header *h) {
    for (unsigned i = 0, n = __atomic_load_n(&error_limit, __ATOMIC_RELAXED); i < n; ++i)
        if (h == __atomic_load_n(&errors[i], __ATOMIC_ACQUIRE)) __builtin_trap();
}

// Two workers can free the same object. filc_free sets the flag with a
// compare-and-swap and panics if it loses.
void __pz_gc_free(struct __pz_header *h) {
    check_free(h);
    filc_free(h);
}

struct __pz_header *__pz_gc_realloc(struct __pz_thread *t, struct __pz_header *old, unsigned long n) {
    check_free(old);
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
    // Fil-C copies the lower, not the mutable box or its tag, and applies
    // the marking barrier even if allocating the new aux changed GC state.
    if (kept) filc_memmove(t, (flight){fresh + 1, fresh + 1},
                          (flight){old + 1, old + 1}, kept, &orig);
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

// Use libpizlo's own pthread trampoline, including its handshake lock,
// allocator setup, stack limits, native frames and thread teardown.
typedef struct { bool exception; size_t size; } cc_result;
struct function_object {
    struct __pz_header header;
    void *origin;
    cc_result (*entry)(struct __pz_thread *, void *, size_t);
};
#define FUNCTION(name, target) static struct function_object name = { \
    {&name.origin, (unsigned long)&name.origin + (0x83UL << 48)}, NULL, target }
extern void filc_run_deferred_global_ctors(struct __pz_thread *);
extern void filc_native_zregister_sys_errno_handler(struct __pz_thread *, flight);
extern flight pizlonated_zthread_create2(void);
extern bool filc_native_zthread_join(struct __pz_thread *, flight, flight);
extern struct __pz_header *filc_allocate_thread_local(struct __pz_thread *, size_t, size_t);

static struct {
    struct __pz_header header;
    void *slots[256];
} handles;
static void *handle_shadow[256];
static _Thread_local unsigned long worker_id, ticks;
static _Thread_local _Alignas(64) unsigned char runtime_tls[65536];

static _Thread_local struct __pz_header *error;
static _Thread_local struct __pz_header *cxx_cells[7];
static void make_errno(struct __pz_thread *t) {
    error = filc_allocate_thread_local(t, sizeof(int), 16);
    __atomic_store_n(&errors[worker_id], error, __ATOMIC_RELEASE);
    // As for errno, each cell needs a real header and a root owned by this
    // thread. The first two hold the active and caught exception pointers.
    for (int i = 0; i < 7; ++i)
        cxx_cells[i] = filc_allocate_thread_local(t, i < 2 ? sizeof(void *) : sizeof(int), 16);
}

void *__pz_fugc_tls(unsigned long offset) {
    if (offset == 16) return error;
    if (offset == 32) return error + 1;
    if (offset >= 40 && offset < 47) return cxx_cells[offset - 40];
    return runtime_tls + offset;
}

unsigned long __pz_fugc_self(void) { return worker_id; }

// Checked code runs in parallel. Like Fil-C, it never reaches a safepoint
// between a bounds check and the access, and FUGC cannot reclaim an object
// until every worker has reached one. A racing free therefore leaves the
// payload, shadow and header in place for accesses that already passed.
//
// FTLC_SERIAL=1 runs one worker at a time instead. Workers take turns in the
// order they asked, and a loop gives its turn away every 16384 polls.
static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t turn = PTHREAD_COND_INITIALIZER;
static unsigned long next_ticket, serving;
// Polls read this word inline.
static int serial;

// Everything that can wait happens between leave and enter. FUGC can then
// collect without this worker, which has its roots in its frames.
static void enter(struct __pz_thread *t) {
    if (serial) {
        pthread_mutex_lock(&gate);
        unsigned long ticket = next_ticket++;
        while (ticket != serving) pthread_cond_wait(&turn, &gate);
        pthread_mutex_unlock(&gate);
    }
    filc_enter(t);
}

static void yield_turn(void) {
    if (!serial) return;
    pthread_mutex_lock(&gate);
    ++serving;
    pthread_cond_broadcast(&turn);
    pthread_mutex_unlock(&gate);
}

static void leave(struct __pz_thread *t) {
    filc_exit(t);
    yield_turn();
}

const int *__pz_fugc_gate(void) { return &serial; }

void __pz_fugc_poll(struct __pz_thread *t, const struct __pz_origin *origin) {
    if (t->state & 14) filc_pollcheck_slow(t, origin);
    if (!serial || ++ticks & 16383) return;
    leave(t);
    enter(t);
}

// The compiler sends every system call that can wait here. The caller roots
// each object that the kernel reads or writes. FUGC marks a frame's objects
// even after another worker frees them, so their memory cannot be reused.
long __pz_fugc_syscall(long nr, long a, long b, long c, long d, long e, long f) {
    struct __pz_thread *t = filc_get_my_thread();
    leave(t);
    long rc = syscall(nr, a, b, c, d, e, f);
    if (rc < 0) rc = -errno;
    enter(t);
    return rc;
}

// The caller roots the object that holds the word, so its address stays
// mapped while the kernel compares it. A stale value only causes a retry.
// A negative clock waits forever. Otherwise the deadline is absolute.
int __pz_fugc_wait(unsigned long addr, int value, int clock, long sec, long nsec) {
    for (int i = 0; !serial && i < 100; ++i) {
        if (__atomic_load_n((int *)addr, __ATOMIC_RELAXED) != value) return 0;
        __builtin_ia32_pause();
    }
    struct timespec until = {sec, nsec};
    int op = FUTEX_WAIT_BITSET_PRIVATE | (clock == CLOCK_REALTIME ? FUTEX_CLOCK_REALTIME : 0);
    struct __pz_thread *t = filc_get_my_thread();
    leave(t);
    long rc = syscall(SYS_futex, addr, op, value, clock < 0 ? NULL : &until, NULL, FUTEX_BITSET_MATCH_ANY);
    int timeout = rc < 0 && errno == ETIMEDOUT;
    enter(t);
    return timeout ? ETIMEDOUT : 0;
}

void __pz_fugc_wake(unsigned long addr, int n) {
    syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, n, NULL, NULL, 0);
}

// FTLC's allocator keeps blocks in thread-local lists and does not know about
// these threads. Its libc gets the host's allocator instead.
void *__pz_fugc_malloc(size_t n) { return malloc(n); }
void *__pz_fugc_calloc(size_t n, size_t width) { return calloc(n, width); }
void *__pz_fugc_realloc(void *p, size_t n) { return realloc(p, n); }
void __pz_fugc_free(void *p) { free(p); }

static cc_result worker(struct __pz_thread *t, void *lower, size_t bytes) {
    (void)lower;
    if (bytes != 8 || !t->data[0] || t->data[0] >= 256) __builtin_trap();
    worker_id = t->data[0];
    filc_exit(t);
    enter(t);
    struct filc_stack_limit stack = filc_compute_stack_limit();
    *(unsigned long *)runtime_tls = (unsigned long)stack.stack_limit;
    *(unsigned long *)(runtime_tls + 8) = (unsigned long)stack.stack_top - (unsigned long)stack.stack_limit;
    make_errno(t);
    __pz_program_main(-1, (char **)worker_id, NULL);
    filc_free(error);
    __atomic_store_n(&errors[worker_id], NULL, __ATOMIC_RELEASE);
    yield_turn();
    t->data[0] = t->shadow[0] = 0;
    return (cc_result){false, 8};
}

// libpizlo reports pthread_create failures through its libc errno callback.
// POSIX pthread_create returns the error number and leaves errno unchanged.
static _Thread_local int create_error;
static cc_result set_error(struct __pz_thread *t, void *lower, size_t bytes) {
    (void)lower;
    (void)bytes;
    create_error = (int)t->data[0];
    return (cc_result){false, 0};
}

int __pz_fugc_create(unsigned long id) {
    FUNCTION(callback, worker);
    if (!id || id >= 256 || handles.slots[id]) __builtin_trap();
    if (id >= error_limit) __atomic_store_n(&error_limit, id + 1, __ATOMIC_RELAXED);
    // The generated Fil-C forwarder pushes the native frame that protects
    // the newborn thread until its handle has reached the registered array.
    struct __pz_thread *t = filc_get_my_thread();
    flight fn = pizlonated_zthread_create2();
    t->data[0] = t->shadow[0] = (unsigned long)&callback.origin;
    t->data[1] = id;
    t->shadow[1] = 0;
    t->data[2] = (unsigned long)&handles.slots[id];
    t->shadow[2] = (unsigned long)handles.slots;
    t->data[3] = t->shadow[3] = 0;
    create_error = EAGAIN;
    cc_result result = ((typeof(callback.entry) *)fn.ptr)[1](t, fn.lower, 32);
    if (result.exception) __builtin_trap();
    return (unsigned char)t->data[0] ? 0 : create_error;
}

void __pz_fugc_join(unsigned long id) {
    if (!id || id >= 256 || !handles.slots[id]) __builtin_trap();
    struct __pz_thread *t = filc_get_my_thread();
    flight handle = {handles.slots[id], handle_shadow[id]};
    yield_turn();
    if (!filc_native_zthread_join(t, handle, (flight){0})) __builtin_trap();
    filc_exit(t);
    enter(t);
    handles.slots[id] = handle_shadow[id] = NULL;
}

int main(int argc, char **argv, char **envp) {
    filc_initialize(filc_compute_stack_limit());
    struct __pz_thread *t = filc_get_my_thread();
    filc_enter(t);
    filc_run_deferred_global_ctors(t);
    FUNCTION(handler, set_error);
    filc_native_zregister_sys_errno_handler(t, (flight){&handler.origin, &handler.origin});
    handles.header.upper = handles.slots + 256;
    handles.header.aux = (unsigned long)handle_shadow | (17UL << 48);
    __pz_gc_register_global(t, &handles.header);
    make_errno(t);
    error_limit = 1;
    serial = getenv("FTLC_SERIAL") != NULL;
    next_ticket = 1; // main starts alone
    int rc = __pz_program_main(argc, argv, envp);
    filc_exit(t);
    return rc;
}
