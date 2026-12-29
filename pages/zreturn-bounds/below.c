#include <stdfil.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long *neighbour;
static long *object;

static void below(void) { zreturn((char *)object - 64); }
static void inside(void) { zreturn(object); }
static void past(void) { zreturn((char *)object + 64); }

int main(int argc, char **argv)
{
    neighbour = malloc(32);
    object = malloc(32);
    for (int i = 0; i < 4; i++) { neighbour[i] = 0x5ec4e7000 + i; object[i] = 0x0b1ec7000 + i; }
    printf("object %p neighbour %p\n", (void *)object, (void *)neighbour);
    void (*f)(void) = argc > 1 && argv[1][0] == 'b' ? below : argc > 1 && argv[1][0] == 'p' ? past : inside;
    long *r = zcall(f, NULL);
    printf("result %s\n", zptr_to_new_string(r));
    size_t n = (char *)zgetupper(r) - (char *)r;
    printf("returned %zu bytes\n", n);
    for (size_t i = 0; i < n / 8 && i < 16; i++) printf("  word %zu = %lx\n", i, r[i]);
    return 0;
}
