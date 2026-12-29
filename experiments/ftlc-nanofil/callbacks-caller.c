#include <math.h>
#include <stdfil.h>
#include <stdio.h>

typedef double (*operation)(float, double, int *);
operation lookup(int);
double apply(operation, float, double, int *);
float rounded(float, unsigned long);
int compare(double, double);
double spill(int, int, int, double, double, double, double, double, double, double, double, double, int *, float);
int report(int (*)(const char *, ...), float);

double from_clang(float x, double y, int *p) {
    zgc_request_and_wait();
    return x + y * *p;
}

int main(int argc, char **argv) {
    int n = 3;
    operation fn = lookup(0);
    if (argc > 1) {
        if (argv[1][0] == 'n') fn = NULL;
        if (argv[1][0] == 'd') fn = (operation)&n;
        if (argv[1][0] == 'o') fn = (operation)((char *)fn + 1);
        return (int)apply(fn, 2.5f, 4.0, &n);
    }
    if (!fn || lookup(1) != from_clang || fn(2.5f, 4.0, &n) != 7) return 1;
    if (apply(fn, 2.5f, 4.0, &n) != 7 || apply(from_clang, 2.5f, 4.0, &n) != 14.5) return 2;
    if (rounded(6.25f, 7) != 4.25f || rounded(0, 1UL << 63) != 0x1p61f) return 3;
    if (compare(NAN, 1) != 2 || compare(-0.0, 0) != 41 || compare(-1, 1) != 14 || compare(2, 1) != 50) return 4;
    if (spill(1, 2, 4, 1, 2, 3, 4, 5, 6, 7, 8, 9, &n, 0.25f) != 5.25) return 5;
    if (report(printf, 3.5f) != 13) return 6;
    return 0;
}
