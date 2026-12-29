// Four workers race on shared objects. Modes 1 to 3 and 9 are correct programs
// and must finish. The others contain a memory error that depends on timing,
// so each may finish or trap, but may never read reused memory.
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

struct node {
    unsigned long tag;
    struct node *next;
    unsigned long check[6]; // each is ~tag
};

static int mode;
static atomic_int ready, stop;
static _Atomic(struct node *) slots[8];
static struct node *plain[8];
static struct node *victim;
static int *local;

static struct node *fresh(unsigned long tag) {
    struct node *n = malloc(sizeof *n);
    if (!n) abort();
    for (int i = 0; i < 6; ++i) n->check[i] = ~tag;
    n->tag = tag;
    n->next = n;
    return n;
}

// FUGC_SCRIBBLE overwrites reclaimed objects, so a torn node shows reuse. A
// plain pointer can carry another node's capability, but never forged bounds.
static void verify(struct node *n) {
    for (int i = 0; i < 6; ++i) if (n->check[i] != ~n->tag) _exit(9);
    if (n->next->tag != n->tag) _exit(9);
}

static void meet(void) {
    atomic_fetch_add(&ready, 1);
    while (atomic_load(&ready) < 4) {}
}

static void *publish(void *arg) {
    unsigned long id = (unsigned long)arg;
    meet();
    for (unsigned long i = 0; i < 40000; ++i) {
        unsigned k = (i * 7 + id) & 7;
        struct node *n = fresh(i * 4 + id);
        struct node *seen;
        if (mode == 1 || mode == 4) {
            if (mode == 1 && (i & 1)) {
                seen = atomic_exchange(&slots[k], n);
                if (seen) verify(seen);
            } else if (mode == 1 && (i & 2)) {
                seen = atomic_load(&slots[k]);
                while (!atomic_compare_exchange_weak(&slots[k], &seen, n))
                    if (seen) verify(seen);
            } else atomic_store_explicit(&slots[k], n, memory_order_release);
            seen = atomic_load_explicit(&slots[(k + id) & 7], memory_order_acquire);
        } else {
            plain[k] = n;
            seen = plain[(k + id) & 7];
        }
        if (seen) verify(seen);
        if (mode == 4) free(n);
        if (i % 10000 == 0) __ftlc_collect();
    }
    return 0;
}

static void *print(void *arg) {
    meet();
    for (int i = 0; i < 2000; ++i) printf("worker %d line %d\n", (int)(unsigned long)arg, i);
    return 0;
}

// This takes minutes if a worker sleeps every time another one holds the lock.
static void *draw(void *arg) {
    meet();
    for (int i = 0; i < 2000000; ++i) if (rand() < 0) abort();
    return arg;
}

static void *spin(void *arg) {
    meet();
    for (unsigned long i = 0;; ++i) atomic_store(&slots[i & 7], fresh(i));
    return 0;
}

// Everyone starts together so that the frees and the reallocs overlap.
static void *release(void *arg) {
    struct node *n = victim;
    meet();
    if (mode == 6) free(n);
    else if (!realloc(n, (unsigned long)arg * 4096 + 64)) abort();
    return 0;
}

static void *read_local(void *arg) {
    int *p = local;
    atomic_fetch_add(&ready, 1);
    int sum = 0;
    while (!atomic_load(&stop)) sum += *p;
    return p + (sum & 0);
}

__attribute__((noinline)) static void lend(pthread_t *t) {
    int x[4] = {1, 2, 3, 4};
    local = x;
    if (pthread_create(t, 0, read_local, 0)) abort();
    while (!atomic_load(&ready)) {}
}

int main(int argc, char **argv) {
    mode = argc;
    pthread_t t[4];
    if (mode == 8) {
        lend(&t[0]);
        for (int i = 0; i < 100; ++i) __ftlc_collect();
        atomic_store(&stop, 1);
        pthread_join(t[0], 0);
        return 0;
    }
    void *(*run)(void *) = mode == 2 ? print : mode == 3 ? spin : mode == 6 || mode == 7 ? release :
                          mode == 9 ? draw : publish;
    for (int round = 0; round < (mode == 6 || mode == 7 ? 100 : 1); ++round) {
        atomic_store(&ready, 0);
        victim = fresh(round);
        for (unsigned long i = 0; i < 4; ++i) if (pthread_create(&t[i], 0, run, (void *)i)) abort();
        if (mode == 3) {
            while (atomic_load(&ready) < 4) {}
            for (int i = 0; i < 20; ++i) __ftlc_collect();
            return 0; // workers are still allocating
        }
        for (int i = 0; i < 4; ++i) if (pthread_join(t[i], 0)) abort();
    }
    return 0;
}
