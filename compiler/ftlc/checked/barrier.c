// main() swaps the only references to live objects between heap slots while
// garbage keeps the concurrent collector busy. Without a store barrier the
// collector can miss an object that moves behind its scan.
#include <stdlib.h>
int main(void) {
    enum { N = 1 << 16 };
    long **a = calloc(N, sizeof *a);
    for (long i = 0; i < N; ++i) { a[i] = malloc(sizeof(long)); *a[i] = i; }
    unsigned r = 1;
    for (long k = 0; k < 4000000; ++k) {
        r = r * 1664525u + 1013904223u;
        unsigned i = r >> 16, j = (unsigned)k & (N - 1);
        long *x = a[i], *y = a[j];
        a[i] = y;
        a[j] = x;
        if (!(k & 63)) free(malloc(4096));
    }
    unsigned long sum = 0;
    for (long i = 0; i < N; ++i) sum += *a[i];
    return sum != (unsigned long)N * (N - 1) / 2;
}
