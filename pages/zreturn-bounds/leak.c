#include <stdfil.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char   *secret;
static char  **neighbour;
static long    *object;
static long     g_back;

static void below(void) { zreturn((char *)object - g_back); }

int main(void)
{
    secret = malloc(16);
    strcpy(secret, "SECRET");
    neighbour = malloc(32);
    object = malloc(32);
    for (int i = 0; i < 4; i++) neighbour[i] = secret;
    for (int i = 0; i < 4; i++) object[i] = 0xaaaa0000 + i;

    printf("secret    %s\n", zptr_to_new_string(secret));
    printf("neighbour %s\n", zptr_to_new_string((void*)neighbour));
    printf("object    %s\n", zptr_to_new_string((void*)object));

    for (g_back = 16; g_back <= 128; g_back += 16) {
        void **r = zcall((void *)below, 0);
        size_t n = (char *)zgetupper(r) - (char *)r;
        printf("back=%ld  got %zu bytes\n", g_back, n);
        for (size_t i = 0; i < n / 8 && i < 12; i++) {
            void *w = r[i];
            char *s = zptr_to_new_string(w);
            int reachable = 0; char c = 0;
            if (zgetlower(w) && (char*)w >= (char*)zgetlower(w) && (char*)w < (char*)zgetupper(w)) {
                c = *(char *)w; reachable = 1;
            }
            printf("  [%zu] %s  reachable=%d firstbyte=%c\n", i, s, reachable, reachable ? c : '.');
        }
    }
    return 0;
}
