#include <stdarg.h>

extern void collect(int, int, int);
extern long double from_list(va_list);

long double difference(int scale, long double a, long double b) {
    a -= b;
    return a * scale;
}

long double read_values(int first, ...) {
    // This call overwrites the argument packet before the first va_start.
    collect(9, 10, 11);
    va_list ap, copy;
    va_start(ap, first);
    va_copy(copy, ap);
    long double x = from_list(copy);
    va_end(copy);
    long double y = va_arg(ap, long double);
    double d = va_arg(ap, double);
    int *p = va_arg(ap, int *);
    long n = va_arg(ap, long);
    int i = va_arg(ap, int);
    va_end(ap);
    collect(12, 13, 14);
    if (sizeof(va_list) != 24 || x != y || d != 2.5 || n != -5000000000L || i != -7) return 0.L;
    return difference(*p, y, first);
}

long double invoke(long double (*fn)(int, ...), long double x, int *p) {
    return fn(1, x, 2.5f, p, -5000000000L, -7);
}

int bad_list(int mode, ...) {
    va_list ap;
    va_start(ap, mode);
    if (mode) return *va_arg(ap, int *);
    int n = va_arg(ap, int);
    return n + va_arg(ap, int);
}
