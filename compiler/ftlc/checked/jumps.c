#include <alloca.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

unsigned long __ftlc_collect(void);

struct Handler {
    struct Handler *prev;
    jmp_buf env;
    volatile int status;
    int *local;
};

struct State {
    struct Handler *top;
    struct Handler *leaked;
    int *volatile saved_ptr;
    int calls;
};

typedef void (*Callback)(struct State *, void *);

static jmp_buf g_env;
static jmp_buf g_inner;
static jmp_buf g_copy;
static jmp_buf g_loop_bufs[2];
static jmp_buf g_single_buf;
static const long ro_env[10] = {1};
static int *g_escaped;
static char *g_alloca_escaped;
static void *g_borrow_sink;

static void throw_error(struct State *st, int code) {
    struct Handler *h = st->top;
    if (!h) abort();
    h->status = code;
    longjmp(h->env, 1);
}

static int run_protected(struct State *st, Callback fn, void *ud, int leak) {
    int local_val = 77;
    struct Handler h;
    h.status = 0;
    h.prev = st->top;
    h.local = &local_val;
    st->top = &h;
    if (leak) st->leaked = &h;
    switch (setjmp(h.env)) {
        case 0:
            fn(st, ud);
            break;
        default:
            break;
    }
    if (*h.local != 77) abort();
    st->top = h.prev;
    return h.status;
}

static void nested_cb(struct State *st, void *ud) {
    int depth = *(int *)ud;
    st->calls++;
    char *garbage = malloc(128);
    if (!garbage) abort();
    garbage[0] = (char)depth;
    if (depth > 0) {
        int next = depth - 1;
        int rc = run_protected(st, nested_cb, &next, 0);
        if (rc != next + 10) abort();
    }
    throw_error(st, depth + 10);
}

static void gc_then_throw(struct State *st, void *ud) {
    (void)ud;
    for (int i = 0; i < 4; ++i) {
        char *p = malloc(64);
        if (!p) abort();
        p[0] = (char)i;
    }
    __ftlc_collect();
    int *v = malloc(sizeof *v);
    if (!v) abort();
    *v = 99;
    st->saved_ptr = v;
    throw_error(st, 42);
}

static void save_global_and_return(void) {
    if (setjmp(g_env) == 0) return;
}

static void save_heap_and_return(jmp_buf *hb) {
    if (setjmp(*hb) == 0) return;
}

static void save_and_copy_to_global_and_return(void) {
    jmp_buf local_env;
    if (setjmp(local_env) == 0) {
        memcpy(&g_copy, &local_env, sizeof local_env);
        return;
    }
}

static void overwrite_global_and_return(void) {
    if (setjmp(g_env) == 0) return;
}

static void unwind_target(struct State *st, void *ud) {
    (void)ud;
    struct Handler inner;
    inner.status = 0;
    inner.prev = st->top;
    inner.local = 0;
    st->leaked = &inner;
    if (setjmp(inner.env) == 0) {
        if (setjmp(g_inner) == 0) {
            throw_error(st, 55);
        }
    }
}

static void free_borrowed_cb(struct State *st, void *ud) {
    (void)ud;
    free(st->top);
}

static void realloc_borrowed_cb(struct State *st, void *ud) {
    (void)ud;
    (void)realloc(st->top, 128);
}

static void escape_same_frame_cb(struct State *st, void *ud) {
    (void)ud;
    // Reading a same-frame stack pointer out of a live borrowed handler is legal,
    // but storing it into a global must strip its capability.
    if (*st->top->local != 77) abort();
    g_escaped = st->top->local;
}

static void noop_cb(struct State *st, void *ud) {
    (void)st;
    (void)ud;
}

static void test_rejump_and_roots(void) {
    jmp_buf env;
    volatile int count = 0;
    int *only_in_catch = malloc(sizeof *only_in_catch);
    if (!only_in_catch) abort();
    *only_in_catch = 12345;
    switch (setjmp(env)) {
        case 0:
            for (int i = 0; i < 4; ++i) {
                char *tmp = malloc(64);
                if (!tmp) abort();
                tmp[0] = (char)i;
            }
            __ftlc_collect();
            longjmp(env, 0);
        case 1:
            if (count == 0) {
                count = 1;
                __ftlc_collect();
                longjmp(env, 7);
            }
            abort();
        case 7:
            if (count != 1 || *only_in_catch != 12345) abort();
            break;
        default:
            abort();
    }
    // Re-saving to the same jmp_buf in a loop must not leak or fail.
    for (int i = 0; i < 8; ++i) {
        volatile int jumped = 0;
        if (setjmp(env) == 0) {
            jumped = 1;
            longjmp(env, i + 2);
        }
        if (!jumped) abort();
    }
    free(only_in_catch);
}

static void test_bulk_copy_into_borrowed(void) {
    int local_x = 88;
    struct {
        jmp_buf env;
        int *p;
    } h;
    g_borrow_sink = &h;
    int *src = &local_x;
    memcpy(&h.p, &src, sizeof src);
    if (setjmp(h.env) == 0) {
        if (*h.p != 88) abort();
        longjmp(h.env, 1);
    }
    if (*h.p != 88) abort();
    g_borrow_sink = 0;
}

static void test_volatile_ptr_and_reclaim(void) {
    struct State *st = calloc(1, sizeof *st);
    if (!st) abort();
    int depth = 25;
    if (run_protected(st, nested_cb, &depth, 0) != 35) abort();
    if (st->calls != 26) abort();
    if (run_protected(st, gc_then_throw, 0, 0) != 42) abort();
    if (!st->saved_ptr || *st->saved_ptr != 99) abort();
    free(st->saved_ptr);
    st->saved_ptr = 0;

    // Repeated protected calls must bound dead handler descriptors via collection.
    for (int i = 0; i < 200; ++i) {
        if (run_protected(st, noop_cb, 0, 0) != 0) abort();
    }
    __ftlc_collect();

    // Unwinding past an inner setjmp frame must cleanly restore outer state.
    if (run_protected(st, unwind_target, 0, 0) != 55) abort();
    free(st);
}

static void test_heap_and_global_jmp_buf(void) {
    jmp_buf *hb = malloc(sizeof *hb);
    if (!hb) abort();
    volatile int seen = 0;
    if (setjmp(*hb) == 0) {
        seen = 1;
        longjmp(*hb, 3);
    }
    if (seen != 1) abort();
    free(hb);

    volatile int gseen = 0;
    if (setjmp(g_env) == 0) {
        gseen = 1;
        longjmp(g_env, 4);
    }
    if (gseen != 1) abort();
}

static void test_atoi_roots_pz_string(void) {
    if (atoi("42") != 42) abort();
}

__attribute__((noinline)) static long spill_val(long x) { return x * 3 + 1; }
__attribute__((noinline)) static void spill_jump(jmp_buf *env, long s) {
    if (s > 0) longjmp(*env, 1);
}

// Values live across setjmp must not share spill slots with values computed
// only on the initial path before longjmp.
static void test_ssa_spill_slots_across_setjmp(void) {
    jmp_buf env;
    long s =
        spill_val(1) + (spill_val(2) + (spill_val(3) + (spill_val(4) + (spill_val(5) +
        (spill_val(6) + (spill_val(7) + (spill_val(8) + (spill_val(9) + (spill_val(10) +
        (setjmp(env) ? 0L : (spill_jump(&env,
            spill_val(100) + (spill_val(101) + (spill_val(102) + (spill_val(103) +
            (spill_val(104) + (spill_val(105) + (spill_val(106) + (spill_val(107) +
            (spill_val(108) + spill_val(109)))))))))), 0L)))))))))));
    if (s != 175) abort();
}

static void test_copied_live_jmp_buf(void) {
    jmp_buf a, b;
    volatile int seen = 0;
    int r = setjmp(a);
    if (r == 0) {
        seen = 1;
        memcpy(&b, &a, sizeof a);
        longjmp(b, 5);
    }
    if (r != 5 || seen != 1) abort();
}

__attribute__((noinline)) static int loop_tag(int i) { return (i + 1) * 100; }
__attribute__((noinline)) static void loop_jump_to(int idx, int val) { longjmp(g_loop_bufs[idx], val); }
__attribute__((noinline)) static long loop_mk(int i, int k) { return (i + 1) * 1000L + k; }
__attribute__((noinline)) static int loop_observe(int r,
    long a0, long a1, long a2, long a3, long a4,
    long a5, long a6, long a7, long a8, long a9) {
    if (!r) return 0;
    if (a0 != 2000 || a1 != 2001 || a2 != 2002 || a3 != 2003 || a4 != 2004 ||
        a5 != 2005 || a6 != 2006 || a7 != 2007 || a8 != 2008 || a9 != 2009)
        abort();
    return 1;
}
__attribute__((noinline)) static int *loop_pick(int **arr, int i) { return arr[i]; }
__attribute__((noinline)) static int loop_maybe_jump(int i) {
    if (i == 1) longjmp(g_single_buf, 1);
    return 0;
}

// Per-site setjmp overwrites the static site's jump buffer on each loop
// iteration, so distinct jmp_buf variables resume the latest iteration.
static void test_loop_distinct_bufs(void) {
    volatile int i;
    int resumed = 0;
    for (i = 0; i < 2; ++i) {
        int sum = loop_tag(i) + setjmp(g_loop_bufs[i]);
        if (sum > 250 || (sum != 100 && sum != 200)) {
            if (i != 1 || sum != 277) abort();
            resumed = 1;
            break;
        }
        if (i == 1) loop_jump_to(0, 77);
    }
    if (!resumed) abort();
}

static void test_loop_spill_vs_callee(void) {
    volatile int i;
    int resumed = 0;
    for (i = 0; i < 2; ++i) {
        if (loop_observe(setjmp(g_loop_bufs[i]),
                         loop_mk(i, 0), loop_mk(i, 1), loop_mk(i, 2), loop_mk(i, 3), loop_mk(i, 4),
                         loop_mk(i, 5), loop_mk(i, 6), loop_mk(i, 7), loop_mk(i, 8), loop_mk(i, 9))) {
            resumed = 1;
            break;
        }
        if (i == 1) loop_jump_to(0, 1);
    }
    if (!resumed) abort();
}

static void test_loop_ptr_tearing(void) {
    int *a = malloc(16);
    int *b = malloc(16);
    if (!a || !b) abort();
    a[0] = 10; a[1] = 111;
    b[0] = 20; b[1] = 222;
    int *arr[2] = { a, b };
    volatile int i;
    int resumed = 0;
    for (i = 0; i < 2; ++i) {
        int v = loop_pick(arr, i)[setjmp(g_loop_bufs[i])];
        if (v > 100) {
            if (i != 1 || v != 222) abort();
            resumed = 1;
            break;
        }
        if (i == 1) loop_jump_to(0, 1);
    }
    if (!resumed) abort();
    free(a);
    free(b);
}

// Jumping back to a single-buf setjmp after a live pointer SSA value was
// recomputed in a later iteration must restore its frame->lowers capability.
static void test_single_buf_before_setjmp(void) {
    int *a = malloc(16);
    int *b = malloc(16);
    if (!a || !b) abort();
    a[0] = 10; a[1] = 111;
    b[0] = 20; b[1] = 222;
    int *arr[2] = { a, b };
    volatile int i;
    int resumed = 0;
    for (i = 0; i < 2; ++i) {
        int v = loop_pick(arr, i)[loop_maybe_jump(i) ? 0 : setjmp(g_single_buf)];
        if (v > 100) {
            if (i != 1 || v != 111) abort();
            resumed = 1;
            break;
        }
    }
    if (!resumed) abort();
    free(a);
    free(b);
}

__attribute__((noinline)) static int stack_ptr_snapshot_helper(int *caller_stack, int *heap_p) {
    int arr_local[2] = { 30, 333 };
    int *arr[2] = { caller_stack, arr_local };
    volatile int i;
    int resumed = 0;
    for (i = 0; i < 2; ++i) {
        int v = loop_pick(arr, i)[loop_maybe_jump(i) ? 0 : setjmp(g_single_buf)];
        if (v > 100) {
            if (v != 444 || *heap_p != 555) abort();
            resumed = 1;
            break;
        }
    }
    if (!resumed) abort();
    return 0;
}

static void fill_ptr_local(int **out, int *v) {
    *out = v;
}

static void test_promoted_vs_pinned_locals(void) {
    int *before_only = malloc(sizeof *before_only);
    int *via_helper = 0;
    if (!before_only) abort();
    *before_only = 321;
    fill_ptr_local(&via_helper, before_only);
    volatile int after_mod = 10;
    jmp_buf env;
    if (setjmp(env) == 0) {
        after_mod = 20;
        __ftlc_collect();
        longjmp(env, 1);
    }
    if (after_mod != 20 || *before_only != 321 || *via_helper != 321) abort();
    free(before_only);
}

static void test_stack_ptr_snapshot(void) {
    int caller_arr[2] = { 40, 444 };
    int *hp = malloc(sizeof *hp);
    if (!hp) abort();
    *hp = 555;
    stack_ptr_snapshot_helper(caller_arr, hp);
    __ftlc_collect();
    free(hp);
}

typedef struct __attribute__((aligned(64))) {
    int val;
    int *ptr;
} Aligned64;

static void alloca_store_outer_stack(int *outer_p) {
    int local = 91;
    int **slot = alloca(2 * sizeof(int *));
    slot[0] = outer_p;
    slot[1] = &local;
    __ftlc_collect();
    if (*slot[0] != 37 || *slot[1] != 91) abort();
}

static void test_alloca_basic(void) {
    volatile size_t odd = 13;
    char *p = alloca(odd);
    for (size_t i = 0; i < odd; ++i) p[i] = (char)('a' + i);
    if (p[0] != 'a' || p[12] != 'm') abort();

    void *z = alloca(0);
    if (!z) abort();

    void *aligned = __builtin_alloca_with_align(24, 64 * 8);
    if (((uintptr_t)aligned & 63) != 0) abort();

    // Odd-sized alloca carrying pointers exercises aux allocation before narrowing upper.
    volatile size_t odd_ptr_sz = 21;
    char *odd_buf = alloca(odd_ptr_sz);
    int *hp = malloc(sizeof *hp);
    if (!hp) abort();
    *hp = 777;
    *(int **)odd_buf = hp;
    odd_buf[20] = 55;
    __ftlc_collect();
    if (**(int **)odd_buf != 777 || odd_buf[20] != 55) abort();

    int outer = 37;
    alloca_store_outer_stack(&outer);

    int *loop_ptrs[4];
    for (int i = 0; i < 4; ++i) {
        int *arr = alloca((size_t)(i + 2) * sizeof(int));
        arr[0] = 100 + i;
        arr[i + 1] = 200 + i;
        loop_ptrs[i] = arr;
    }
    __ftlc_collect();
    for (int i = 0; i < 4; ++i) {
        if (loop_ptrs[i][0] != 100 + i || loop_ptrs[i][i + 1] != 200 + i) abort();
    }
    free(hp);
}

static void test_vla_aligned(void) {
    volatile int n = 3;
    int *hp = malloc(sizeof *hp);
    if (!hp) abort();
    *hp = 888;
    {
        Aligned64 v[n];
        if (((uintptr_t)v & 63) != 0) abort();
        for (int i = 0; i < n; ++i) {
            v[i].val = i * 10 + 1;
            v[i].ptr = hp;
        }
        __ftlc_collect();
        for (int i = 0; i < n; ++i) {
            if (v[i].val != i * 10 + 1 || *v[i].ptr != 888) abort();
        }
    }
    __ftlc_collect();
    if (*hp != 888) abort();
    free(hp);
}

static void alloca_callee_jump(jmp_buf *target, int leak) {
    volatile size_t n = 32;
    char *tmp = alloca(n);
    tmp[0] = 'Z';
    if (leak) g_alloca_escaped = tmp;
    longjmp(*target, 1);
}

static void test_alloca_setjmp(void) {
    int *hp = malloc(sizeof *hp);
    if (!hp) abort();
    *hp = 412;

    // Pre-setjmp alloca survives longjmp; post-setjmp alloca unwinds cleanly.
    int **before = alloca(sizeof(int *));
    *before = hp;
    jmp_buf env;
    volatile int jumps = 0;
    if (setjmp(env) == 0) {
        char *after = alloca(40);
        after[0] = 'A';
        after[39] = 'B';
        jumps = 1;
        longjmp(env, 1);
    }
    __ftlc_collect();
    if (jumps != 1 || **before != 412) abort();

    // Per-site loop setjmp with alloca before and after setjmp each iteration.
    int *saved[3];
    for (int i = 0; i < 3; ++i) {
        int *pre = alloca(2 * sizeof(int));
        pre[0] = 10 + i;
        pre[1] = 20 + i;
        saved[i] = pre;
        volatile int did_jump = 0;
        if (setjmp(env) == 0) {
            char *post = alloca(24);
            post[0] = (char)i;
            did_jump = 1;
            longjmp(env, 1);
        }
        if (did_jump != 1) abort();
    }
    __ftlc_collect();
    for (int i = 0; i < 3; ++i) {
        if (saved[i][0] != 10 + i || saved[i][1] != 20 + i) abort();
    }
    free(hp);
}

static void test_alloca_callee_longjmp(void) {
    jmp_buf env;
    volatile int hit = 0;
    if (setjmp(env) == 0) {
        alloca_callee_jump(&env, 0);
    } else {
        hit = 1;
    }
    __ftlc_collect();
    if (hit != 1) abort();
}

static char *escape_alloca_on_return(void) {
    volatile size_t n = 32;
    char *p = alloca(n);
    p[0] = 'Q';
    return p;
}

static void store_callee_local_into_caller_alloca(int **dst) {
    int local = 55;
    *dst = &local;
}

int main(int argc, char **argv) {
    (void)argv;
    int fault = argc - 1;
    if (fault == 0) {
        test_rejump_and_roots();
        test_bulk_copy_into_borrowed();
        test_volatile_ptr_and_reclaim();
        test_heap_and_global_jmp_buf();
        test_atoi_roots_pz_string();
        test_ssa_spill_slots_across_setjmp();
        test_copied_live_jmp_buf();
        test_loop_distinct_bufs();
        test_loop_spill_vs_callee();
        test_loop_ptr_tearing();
        test_single_buf_before_setjmp();
        test_promoted_vs_pinned_locals();
        test_stack_ptr_snapshot();
        test_alloca_basic();
        test_vla_aligned();
        test_alloca_setjmp();
        test_alloca_callee_longjmp();
        return 0;
    }

    if (fault == 1) { // stale-global
        save_global_and_return();
        longjmp(g_env, 1);
    }
    if (fault == 2) { // stale-heap
        jmp_buf *hb = malloc(sizeof *hb);
        save_heap_and_return(hb);
        longjmp(*hb, 1);
    }
    if (fault == 3) { // stale-borrowed-jump
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, noop_cb, 0, 1);
        longjmp(st->leaked->env, 1);
    }
    if (fault == 4) { // stale-borrowed-read
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, noop_cb, 0, 1);
        return st->leaked->status;
    }
    if (fault == 5) { // stale-borrowed-write
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, noop_cb, 0, 1);
        st->leaked->status = 9;
        return 0;
    }
    if (fault == 6) { // unwound-borrowed
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, unwind_target, 0, 0);
        return st->leaked->status;
    }
    if (fault == 7) { // unwound-global
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, unwind_target, 0, 0);
        longjmp(g_inner, 1);
    }
    if (fault == 8) { // uninitialized
        jmp_buf env;
        memset(&env, 0, sizeof env);
        longjmp(env, 1);
    }
    if (fault == 9) { // corrupted-serial
        jmp_buf env;
        if (setjmp(env) == 0) {
            ((long *)env)[0] ^= 1;
            longjmp(env, 1);
        }
    }
    if (fault == 10) { // corrupted-padding
        jmp_buf env;
        if (setjmp(env) == 0) {
            ((long *)env)[3] = 1;
            longjmp(env, 1);
        }
    }
    if (fault == 11) { // forged-int-copy
        jmp_buf a, b;
        memset(&b, 0, sizeof b);
        if (setjmp(a) == 0) {
            ((long *)b)[0] = ((long *)a)[0];
            longjmp(b, 1);
        }
    }
    if (fault == 12) { // overwritten-outer
        long saved = 0;
        if (setjmp(g_env) == 0) {
            saved = ((long *)g_env)[0];
            overwrite_global_and_return();
            ((long *)g_env)[0] = saved;
            longjmp(g_env, 1);
        }
    }
    if (fault == 13) { // freed-buf
        jmp_buf *hb = malloc(sizeof *hb);
        if (setjmp(*hb) == 0) {
            free(hb);
            longjmp(*hb, 1);
        }
    }
    if (fault == 14) { // short-buf
        long small[4] = {0};
        if (setjmp(*(jmp_buf *)small) == 0) return 0;
    }
    if (fault == 15) { // readonly-buf
        if (setjmp(*(jmp_buf *)&ro_env) == 0) return 0;
    }
    if (fault == 16) { // misaligned-buf
        char buf[sizeof(jmp_buf) + 16];
        if (setjmp(*(jmp_buf *)(buf + 1)) == 0) return 0;
    }
    if (fault == 17) { // free-borrowed
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, free_borrowed_cb, 0, 0);
    }
    if (fault == 18) { // realloc-borrowed
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, realloc_borrowed_cb, 0, 0);
    }
    if (fault == 19) { // freed-across-jump
        jmp_buf env;
        int *p = malloc(sizeof *p);
        *p = 11;
        if (setjmp(env) == 0) {
            free(p);
            longjmp(env, 1);
        }
        return *p;
    }
    if (fault == 20) { // volatile-oob
        volatile int a[2] = {1, 2};
        volatile int idx = 2;
        return a[idx];
    }
    if (fault == 21) { // volatile-shadow-clear
        int x = 5;
        int *p = &x;
        volatile unsigned char *b = (volatile unsigned char *)&p;
        *b = *b;
        return *p;
    }
    if (fault == 22) { // borrowed-local-escape
        struct State *st = calloc(1, sizeof *st);
        run_protected(st, escape_same_frame_cb, 0, 0);
        return *g_escaped;
    }
    if (fault == 23) { // stale-copied-buf
        save_and_copy_to_global_and_return();
        longjmp(g_copy, 1);
    }
    if (fault == 24) { // freed-collected-across-jump
        jmp_buf env;
        int *p = malloc(sizeof *p);
        *p = 11;
        if (setjmp(env) == 0) {
            free(p);
            __ftlc_collect();
            for (int i = 0; i < 64; ++i) {
                int *q = malloc(sizeof *q);
                if (q) *q = 99;
            }
            __ftlc_collect();
            longjmp(env, 1);
        }
        return *p;
    }
    if (fault == 25) { // jmp-buf-deref
        jmp_buf env;
        if (setjmp(env) == 0) {
            char *p = *(char **)&env[0];
            return *p;
        }
    }
    if (fault == 26) { // alloca-oob
        volatile size_t n = 13;
        char *p = alloca(n);
        p[0] = 'x';
        return p[n];
    }
    if (fault == 27) { // alloca-zero-deref
        volatile size_t n = 0;
        char *p = alloca(n);
        return *p;
    }
    if (fault == 28) { // alloca-free
        volatile size_t n = 32;
        char *p = alloca(n);
        free(p);
    }
    if (fault == 29) { // alloca-realloc
        volatile size_t n = 32;
        char *p = alloca(n);
        p = realloc(p, 64);
        return p != 0;
    }
    if (fault == 30) { // alloca-escape-return
        char *p = escape_alloca_on_return();
        return *p;
    }
    if (fault == 31) { // alloca-escape-longjmp
        jmp_buf env;
        if (setjmp(env) == 0) {
            volatile size_t n = 32;
            char *p = alloca(n);
            p[0] = 'Y';
            g_alloca_escaped = p;
            longjmp(env, 1);
        }
        return *g_alloca_escaped;
    }
    if (fault == 32) { // alloca-callee-escape-longjmp
        jmp_buf env;
        if (setjmp(env) == 0) {
            alloca_callee_jump(&env, 1);
        }
        return *g_alloca_escaped;
    }
    if (fault == 33) { // alloca-stack-escape
        int **slot = alloca(sizeof(int *));
        store_callee_local_into_caller_alloca(slot);
        return **slot;
    }
    if (fault == 34) { // vla-aligned-oob
        volatile int n = 2;
        Aligned64 v[n];
        v[0].val = 1;
        return v[n].val;
    }
    return 1;
}
