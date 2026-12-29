#include <math.h>
#include <stdio.h>

typedef double (*operation)(float, double, int *);
extern double from_clang(float, double, int *);

static double scale(float x, double y, int *p) {
    return x * y - *p;
}

static operation table[] = {scale, from_clang};

operation lookup(int index) {
    return table[index];
}

double apply(operation fn, float x, double y, int *p) {
    return fn(x, y, p);
}

float rounded(float x, unsigned long n) {
    return (float)(sqrt(x) + (double)n / 4.0);
}

int compare(double x, double y) {
    return (x == y) | (x != y) << 1 | (x < y) << 2 | (x <= y) << 3 | (x > y) << 4 | (x >= y) << 5;
}

// The ninth double spills before the second word of the pointer.
double spill(int a, int b, int c, double d, double e, double f, double g,
             double h, double i, double j, double k, double l, int *p, float m) {
    return a - b + c + d - e + f - g + h - i + j - k + l - *p + m;
}

int report(int (*print)(const char *, ...), float x) {
    return print("%s: %.2f\n", "result", x);
}
