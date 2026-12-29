#include <stdint.h>
#include <stdlib.h>

unsigned long __ftlc_collect(void);

struct node { struct node *next; int value; };
static struct node *root;

__attribute__((noinline)) static void cycle(void) {
    struct node *a = malloc(sizeof *a), *b = calloc(1, sizeof *b);
    a->next = b;
    b->next = a;
    b->value = 43;
    root = a;
}

static unsigned long descend(int n);

// This function can collect only through its call back into descend.
__attribute__((noinline)) static unsigned long resume(int *inside, int n) {
    unsigned long swept = descend(n - 1);
    if (*inside != n) return 1;
    free(inside - 3);
    return swept;
}

__attribute__((noinline)) static unsigned long descend(int n) {
    if (!n) return __ftlc_collect();
    int *p = malloc(5 * sizeof *p);
    int *inside = p + 3;
    *inside = n;
    return resume(inside, n);
}

__attribute__((noinline)) static int stack_slots(int n) {
    int *slots[3];
    for (int i = 0; i < 3; ++i) {
        slots[i] = malloc(sizeof(int));
        *slots[i] = 100 + i;
    }
    __ftlc_collect();
    return *slots[n];
}

__attribute__((noinline)) static int walk(int *p, int n, int write) {
    int sum = 0;
    for (int i = 0; i < n; ++i, ++p) {
        if (write) *p = i + 1;
        sum += *p;
    }
    return sum;
}

// A call on the backedge can revoke the cursor's bounds through an alias.
__attribute__((noinline)) static int revoke(int *p, int *alias, int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += *p++;
        if (!i) free(alias);
    }
    return sum;
}

// Reclaiming and reusing the freed address inside a loop must still trap via
// the reloaded root slot rather than a stale capability register.
__attribute__((noinline)) static int revoke_reuse(int *p, int *alias, int n) {
    int sum = 0;
    uintptr_t old = (uintptr_t)alias;
    for (int i = 0; i < n; ++i) {
        sum += *p++;
        if (!i) {
            free(alias);
            __ftlc_collect();
            int *fresh = malloc(7 * sizeof *fresh);
            if ((uintptr_t)fresh != old) return 6;
            fresh[1] = 99;
        }
    }
    return sum;
}

__attribute__((noinline)) static void store_local(int **box) {
    int local = 8;
    *box = &local;
}

int main(int argc, char **argv) {
    if (argc == 1) {
        cycle();
        if (descend(20) || root->next->value != 43 || root->next->next != root) return 1;
        root = 0;
        if (__ftlc_collect() != 2 * sizeof(struct node) || __ftlc_collect()) return 2;
        if (stack_slots(argc) != 101 || __ftlc_collect() != 3 * sizeof(int)) return 3;
        if (calloc((size_t)-1, 2) || malloc((size_t)-1)) return 4;
        free(NULL);
        free(malloc(0));
    }
    int *p = calloc(7, sizeof *p);
    if (p[6]) return 5;
    int **box = malloc(sizeof p);
    *box = p;
    int local = 8;
    switch (argc) {
    case 2: return p[7];
    case 3: free(p + 1); break;
    case 4: free(p); free(p); break;
    case 5: free(&local); break;
    case 6: free((void *)(uintptr_t)p); break;
    case 7: store_local(box); return **box;
    case 8: return *(char *)malloc(0);
    case 9: free(p); return **box;
    case 11: return walk(p + 2, 6, 0);
    case 12: return walk(malloc(sizeof(int) - 1), 1, 1);
    case 13: return walk((int *)"readonly", 1, 1);
    case 14: return revoke(p, *box, 2);
    case 15: return walk((int *)(uintptr_t)p, 1, 0);
    case 16: {
        uintptr_t old = (uintptr_t)p;
        free(p);
        __ftlc_collect();
        int *fresh = malloc(7 * sizeof *fresh);
        if ((uintptr_t)fresh != old) return 6;
        fresh[3] = 71;
        return p[3];
    }
    case 17: return revoke_reuse(p, *box, 2);
    default: {
        if (walk(NULL, 0, 1) || walk(p + 2, 5, 1) != 15 || walk(p + 4, 3, 0) != 12) return 8;
        uintptr_t old = (uintptr_t)p;
        free(p);
        __ftlc_collect();
        int *fresh = malloc(7 * sizeof *fresh);
        if ((uintptr_t)fresh != old) return 6;
        fresh[3] = 71;
        __ftlc_collect();
        if (argc > 1) return (*box)[3];
        return fresh[3] != 71;
    }
    }
    return 7;
}
