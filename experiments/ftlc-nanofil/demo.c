#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    int *p = malloc(4 * sizeof *p);
    p[3] = 42;
    // With one extra argument, the load starts at the allocation's upper bound.
    int value = p[argc + 2];
    free(p);
    if (value != 42) return 1;
    puts("Read the last element.");
    return 0;
}
