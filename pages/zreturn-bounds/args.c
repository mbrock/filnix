#include <stdfil.h>
#include <stdio.h>
#include <stdlib.h>

static long *neighbour;
static long *object;

static void callee(void)
{
    long *a = zargs();
    size_t n = (char *)zgetupper(a) - (char *)a;
    printf("callee sees %zu bytes\n", n);
    for (size_t i = 0; i < n / 8 && i < 16; i++) printf("  word %zu = %lx\n", i, a[i]);
}

int main(void)
{
    neighbour = malloc(32);
    object = malloc(32);
    for (int i = 0; i < 4; i++) { neighbour[i] = 0x5ec4e7000 + i; object[i] = 0x0b1ec7000 + i; }
    zcall(callee, (char *)object - 64);
    return 0;
}
