// One worker keeps moving a pointer while another checks and reads through it.
// The arithmetic in step uses every register, so FTLC spills q between the
// bounds check and the read. The backend must not load q again from the shared
// box, because the second value may be out of bounds.
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>

struct box { char *q; unsigned long v[32]; };
static struct box *shared;
static unsigned *table;
static atomic_int stop;

static void *flip(void *arg) {
    char *base = (char *)table;
    for (unsigned long i = 0; !atomic_load_explicit(&stop, memory_order_relaxed); ++i)
        shared->q = i & 1 ? base + (1UL << 40) : base + 3;
    return 0;
}

__attribute__((noinline)) static unsigned long step(struct box *b, unsigned *p) {
    char *q = b->q;
    if ((unsigned long)q - (unsigned long)p >= 64) return 1;
    unsigned long a0 = b->v[0];
    unsigned long a1 = b->v[1];
    unsigned long a2 = b->v[2];
    unsigned long a3 = b->v[3];
    unsigned long a4 = b->v[4];
    unsigned long a5 = b->v[5];
    unsigned long a6 = b->v[6];
    unsigned long a7 = b->v[7];
    unsigned long a8 = b->v[8];
    unsigned long a9 = b->v[9];
    unsigned long a10 = b->v[10];
    unsigned long a11 = b->v[11];
    a0 += a1 * 3 + a5;
    a1 ^= a2 * 5 + a6;
    a2 += a3 * 7 + a7;
    a3 ^= a4 * 9 + a8;
    a4 += a5 * 11 + a9;
    a5 ^= a6 * 13 + a10;
    a6 += a7 * 15 + a11;
    a7 ^= a8 * 17 + a0;
    a8 += a9 * 19 + a1;
    a9 ^= a10 * 21 + a2;
    a10 += a11 * 23 + a3;
    a11 ^= a0 * 25 + a4;
    unsigned long s = *q + b->v[30] + b->v[29] + p[1] + p[2];
    return s + (a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ a5 ^ a6 ^ a7 ^ a8 ^ a9 ^ a10 ^ a11);
}

static void *use(void *arg) {
    unsigned long sum = 0;
    for (int n = 0; n < 10000000; ++n) sum += step(shared, table);
    atomic_store(&stop, 1);
    return sum == 42 ? arg : 0;
}

int main(void) {
    shared = calloc(1, sizeof *shared);
    table = calloc(64, sizeof *table);
    shared->q = (char *)table;
    pthread_t t, u;
    if (pthread_create(&t, 0, flip, 0) || pthread_create(&u, 0, use, 0)) return 1;
    if (pthread_join(u, 0) || pthread_join(t, 0)) return 2;
    return 0;
}
