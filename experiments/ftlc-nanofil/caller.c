#include <stdlib.h>
#include <stdfil.h>

int sum(int *, int);
int *offset(int *, long);
int *replace(int **, int *);
int relay(int *, int);
int *across_gc(int);

int adjust(int *p, int delta) { return *p + 2 * delta; }

int *make_value(int value) {
    int *p = malloc(sizeof *p);
    *p = value;
    return p;
}

void collect(void) {
    zgc_request_and_wait();
    zgc_request_and_wait();
}

int main(int argc, char **argv) {
    int a[] = {2, 5, 11, 19};
    int *q = a + 3;
    if (argc == 2) {
        switch (argv[1][0]) {
            case 'r': return sum(a, 5);
            case 'p': return *offset(a, 4);
            case 'w': return relay(a + 4, 5);
            case 'f': {
                int *p = malloc(sizeof *p);
                free(p);
                return sum(p, 1);
            }
        }
    }
    if (sum(a, 4) != 37 || sum(NULL, 0) != 0) return 1;
    if (*offset(a + 2, -1) != 5) return 2;
    if (*replace(&q, a + 1) != 19 || *q != 5) return 3;
    if (relay(q, 5) != 18 || a[1] != 8) return 4;
    int *(*volatile call)(int) = across_gc;
    int *p = call(35);
    if (*p != 42) return 5;
    free(p);
    return 0;
}
