// Collector-agnostic memory-safety and safepoint-reload test suite.
// Uses 16-byte-aligned allocation sizes so bounds traps match identically
// under both the small collector and real FUGC (FILC_MINALIGN = 16).
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

unsigned long __ftlc_collect(void);

struct node { struct node *next; int value; };
static struct node *root;

__attribute__((noinline)) static void build_cycle(void) {
    struct node *a = malloc(sizeof *a), *b = calloc(1, sizeof *b);
    a->next = b;
    b->next = a;
    b->value = 43;
    root = a;
}

static void descend(int n);

__attribute__((noinline)) static void resume(int *inside, int n) {
    descend(n - 1);
    if (*inside != n) abort();
    free(inside - 3);
}

__attribute__((noinline)) static void descend(int n) {
    if (!n) { __ftlc_collect(); return; }
    int *p = malloc(8 * sizeof *p);
    int *inside = p + 3;
    *inside = n;
    resume(inside, n);
}

__attribute__((noinline)) static int walk(int *p, int n, int write) {
    int sum = 0;
    for (int i = 0; i < n; ++i, ++p) {
        if (write) *p = i + 1;
        sum += *p;
    }
    return sum;
}

// Reclaiming after free inside a loop must trap on the next iteration via the
// reloaded root slot rather than a stale capability register.
__attribute__((noinline)) static int revoke_in_loop(int *p, int *alias, int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += *p++;
        if (!i) {
            free(alias);
            __ftlc_collect();
            for (int k = 0; k < 16; ++k) {
                int *fresh = malloc(8 * sizeof *fresh);
                fresh[1] = 99;
            }
        }
    }
    return sum;
}

int main(int argc, char **argv) {
    (void)argv;
    if (argc == 1) {
        build_cycle();
        descend(20);
        if (root->next->value != 43 || root->next->next != root) return 1;
        root = 0;
        __ftlc_collect();
        if (calloc((size_t)-1, 2) || malloc((size_t)-1)) return 2;
        free(NULL);
        free(malloc(0));

        // Verify realloc preserves pointer capabilities across GC.
        char *s = malloc(16);
        memcpy(s, "hello", 6);
        char **arr = malloc(2 * sizeof *arr);
        arr[0] = s;
        arr[1] = s + 2;
        arr = realloc(arr, 8 * sizeof *arr);
        __ftlc_collect();
        if (strcmp(arr[0], "hello") || strcmp(arr[1], "llo")) return 3;
        free(arr);
        free(s);
        __ftlc_collect();
        return 0;
    }

    int *p = calloc(8, sizeof *p); // 32 bytes (exact multiple of 16)
    int **box = malloc(sizeof p);
    *box = p;
    int local = 8;
    switch (argc) {
    case 2: return p[8];                            // OOB read past 32 bytes
    case 3: free(p + 1); break;                     // interior free
    case 4: free(p); free(p); break;                // double free
    case 5: free(&local); break;                    // free stack
    case 6: free((void *)(uintptr_t)p); break;      // free forged
    case 7: *box = &local; return **box;            // stack escape to heap
    case 8: return *(char *)malloc(0);              // zero-size deref
    case 9: free(p); __ftlc_collect(); return **box; // UAF via heap slot
    case 10: return walk(p + 4, 5, 0);              // loop OOB past 32 bytes
    case 11: return walk((int *)"readonly", 1, 1);  // write to readonly
    case 12: {                                      // safepoint reload in register
        free(p);
        __ftlc_collect();
        for (int k = 0; k < 16; ++k) {
            int *fresh = malloc(8 * sizeof *fresh);
            fresh[3] = 71;
        }
        return p[3];
    }
    case 13: return revoke_in_loop(p, *box, 2);     // safepoint reload in loop
    default: return 0;
    }
    return 7;
}
