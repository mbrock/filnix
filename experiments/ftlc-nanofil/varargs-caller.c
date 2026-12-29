#include <stdarg.h>
#include <stdfil.h>

long double read_values(int, ...);
long double invoke(long double (*)(int, ...), long double, int *);
int bad_list(int, ...);

void collect(int a, int b, int c) {
    zgc_request_and_wait();
}

long double from_list(va_list ap) {
    return va_arg(ap, long double);
}

static long double callback(int first, ...) {
    va_list ap;
    va_start(ap, first);
    long double x = from_list(ap);
    double d = va_arg(ap, double);
    int *p = va_arg(ap, int *);
    long n = va_arg(ap, long);
    int i = va_arg(ap, int);
    va_end(ap);
    if (d != 2.5 || n != -5000000000L || i != -7) return 0.L;
    return (x - first) * *p;
}

int main(int argc, char **argv) {
    if (argc > 1) return bad_list(argv[1][0] == 'p', 1);
    int scale = 3;
    // Rounding the argument to double anywhere on this path loses the bit.
    long double x = 1.L + 0x1p-63L;
    if (invoke(read_values, x, &scale) != 0x3p-63L) return 1;
    if (invoke(callback, x, &scale) != 0x3p-63L) return 2;
    if (read_values(1, x, 2.5, &scale, -5000000000L, -7) != 0x3p-63L) return 3;
    return 0;
}
