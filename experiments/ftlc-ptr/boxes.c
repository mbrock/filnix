// This native probe uses the FTLC FUGC shim (included by the build). Only
// the probe leaves the ticket queue to run concurrent libpizlo operations.
#include <stdatomic.h>

extern flight filc_load_ptr_atomic_with_manual_tracking_outline(flight);
extern void filc_store_ptr_atomic_outline(struct __pz_thread *, flight, flight);
extern void filc_memmove(struct __pz_thread *, flight, flight, size_t, const struct __pz_origin *);

// The main thread's root frame keeps the slot and both candidates alive
// until all workers join. These native copies are not roots.
static flight slot, candidates[2];
static atomic_uint ready, finished;

static void check_pair(flight p) {
    for (unsigned i = 0; i < 2; ++i) {
        if (p.lower == candidates[i].lower && p.ptr == candidates[i].ptr &&
            *(unsigned *)p.ptr == 71 + i) return;
    }
    __builtin_trap();
}

static void contend(struct __pz_thread *t) {
    filc_exit(t);
    release();
    filc_enter(t);
    atomic_fetch_add(&ready, 1);
    while (atomic_load(&ready) != 4) filc_pollcheck_slow(t, NULL);
    unsigned n = 0;
    do {
        if (worker_id <= 2)
            filc_store_ptr_atomic_outline(t, slot, candidates[worker_id - 1]);
        check_pair(filc_load_ptr_atomic_with_manual_tracking_outline(slot));
        if (!(++n % 1024)) filc_pollcheck_slow(t, NULL);
    } while (n < 100000 || !atomic_load(&finished));
    filc_exit(t);
    acquire(t);
}

int __pz_program_main(int argc, char **argv, char **envp) {
    (void)argv;
    (void)envp;
    struct __pz_thread *t = filc_get_my_thread();
    if (argc == -1) {
        contend(t);
        return 0;
    }

    static const struct __pz_function_origin fo = {
        { "boxes", "boxes.c", 3 }, 0, 0, 0, 0, 0
    };
    static const struct __pz_origin orig = { &fo.base, 1, 1 };
    struct {
        struct __pz_frame *parent;
        const struct __pz_origin *origin;
        void *lowers[3];
    } frame = { t->top_frame, &orig, {0} };
    t->top_frame = (struct __pz_frame *)&frame;
    void *base = frame.lowers[0] = filc_allocate(t, 16) + 1;
    slot = (flight){ (char *)base + 8, base };
    flight empty = filc_load_ptr_atomic_with_manual_tracking_outline(slot);
    if (empty.ptr || empty.lower) __builtin_trap();
    for (unsigned i = 0; i < 2; ++i) {
        unsigned *p = frame.lowers[i + 1] = filc_allocate(t, 16) + 1;
        p[i + 1] = 71 + i;
        candidates[i] = (flight){ p + i + 1, p };
    }
    filc_store_ptr_atomic_outline(t, slot, candidates[0]);
    uintptr_t *shadow = (uintptr_t *)__pz_gc_ensure_aux(t, (struct __pz_header *)base - 1);
    if (!(shadow[1] & 1) || shadow[0]) __builtin_trap();

    // A bytewise copy must not alias the mutable box in the source slot.
    flight copy = { base, base };
    filc_memmove(t, copy, slot, sizeof(void *), &orig);
    filc_store_ptr_atomic_outline(t, slot, candidates[1]);
    flight saved = filc_load_ptr_atomic_with_manual_tracking_outline(copy);
    if (saved.ptr != candidates[0].ptr || saved.lower != candidates[0].lower) __builtin_trap();
    filc_store_ptr_atomic_outline(t, copy, (flight){0});

    for (unsigned i = 1; i <= 4; ++i)
        if (__pz_fugc_create(i)) __builtin_trap();
    while (atomic_load(&ready) != 4) __pz_fugc_yield();
    for (unsigned i = 0; i < 8; ++i) __pz_gc_collect(t);
    atomic_store(&finished, 1);
    for (unsigned i = 1; i <= 4; ++i) __pz_fugc_join(i);

    // Leave the tagged box as the only path from a root to its target.
    frame.lowers[1] = frame.lowers[2] = NULL;
    __pz_gc_collect(t);
    flight live = filc_load_ptr_atomic_with_manual_tracking_outline(slot);
    check_pair(live);
    filc_free((struct __pz_header *)live.lower - 1);
    __pz_gc_collect(t);
    flight dead = filc_load_ptr_atomic_with_manual_tracking_outline(slot);
    if (dead.ptr != live.ptr || !dead.lower ||
        ((struct __pz_header *)dead.lower)[-1].upper != dead.lower) __builtin_trap();
    filc_store_ptr_atomic_outline(t, slot, (flight){0});
    __pz_gc_collect(t);
    empty = filc_load_ptr_atomic_with_manual_tracking_outline(slot);
    if (empty.ptr || empty.lower) __builtin_trap();
    t->top_frame = frame.parent;
    return 0;
}
