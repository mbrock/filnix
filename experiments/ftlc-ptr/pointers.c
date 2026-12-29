#include <stdarg.h>
#include <stdint.h>
#include <string.h>

int *offset(int *p, long i) { return p + i; }
long scale(long n, long i) { return n + i * 4; }
long distance(int *p, int *q) { return p - q; }
int *roundtrip(int *p) { return (int *)(uintptr_t)p; }
int *choose(int *p, int *q, int c) { return c ? p : q; }

int *walk(int *p, long n) {
    while (n-- > 0) ++p;
    return p;
}

void move_ptr(int **dst, int **src) { *dst = *src; }
void move_word(uintptr_t *dst, uintptr_t *src) { *dst = *src; }
void move_bytes(int **dst, int **src) { memcpy(dst, src, sizeof *dst); }

int *unpack(int tag, ...) {
    va_list ap;
    va_start(ap, tag);
    int *p = va_arg(ap, int *);
    va_end(ap);
    return p;
}

int *pack(int *p) { return unpack(7, p); }

int main(void) {
    int a[] = {11, 22, 33, 44};
    int *src = choose(a, offset(a, 2), 0), *dst = 0;
    move_ptr(&dst, &src);
    if (dst != a + 2 || walk(dst, 1) != a + 3) return 1;
    src = a + 1;
    move_bytes(&dst, &src);
    if (distance(dst, a + 3) != -2 || *pack(dst) != 22) return 2;
    uintptr_t word = 123, copy = 0;
    move_word(&copy, &word);
    return copy != 123 || scale(9, 3) != 21 || roundtrip(dst) != dst;
}
