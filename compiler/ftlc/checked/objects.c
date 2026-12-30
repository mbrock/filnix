#include <emmintrin.h>
#include <stdint.h>
#include <string.h>

struct node { int *p; struct node *next; };
static int table[] = {17, 41, 73};
static struct node root = {table + 1, &root};
static int other[] = {29, 53};
static int *const last = other + 1;
static const char *label = "abc";

__attribute__((noinline)) static int *walk(struct node *n, int steps) {
    return steps ? walk(n->next, steps - 1) : n->p;
}

__attribute__((noinline)) static struct node pair(int *a, int *b, int *c, int *d, int *e, int *f,
                                                  struct node *next, int index) {
    int *choices[] = {a, b, c, d, e, f};
    struct node result = {choices[index], next};
    return result;
}

__attribute__((noinline)) static int *escape(int **out, int how) {
    int x = 39, *p = &x;
    if (how == 1) *out = p;
    if (how == 2) memcpy(out, &p, sizeof p);
    return p;
}

__attribute__((noinline)) static void rewrite(unsigned char *p) {
    unsigned char same = *p;
    *p = same;
}

// Early inlining must not turn this local into storage owned by the caller.
static void save_local(int **out) {
    int x = 39;
    *out = &x;
}

__attribute__((noinline)) static void save_global(void) {
    int x = 39;
    root.p = &x;
}

int main(int argc, char **argv) {
    int a[] = {3, 9}, b[] = {5, 7, 11, 13};
    struct node tail = {a, &root};
    struct node head = pair(a, b, table, a + 1, table + 2, b + 2, &tail, 5);
    int *v[] = {a, b, table, a, b, table};
    switch (argc) {
    case 1: {
        unsigned __int128 x = 3;
        unsigned __int128 y = x << (62 + argc);
        if ((uint64_t)y != (1ULL << 63) || (uint64_t)(y >> 64) != 1) return 9;
        if ((uint64_t)((x << (64 + argc)) >> 64) != 6) return 10;
        unsigned __int128 z = (x << 64) - x;
        if ((uint64_t)z != UINT64_MAX - 2 || (uint64_t)(z >> 64) != 2) return 11;
        if (z <= y || ((z | x) ^ z) != 2 || ~z != -z - 1) return 12;
        if ((__int128)-z >= 0 || ((__int128)-z >> 64) != -3) return 13;
        if (z / y != 1 || z % y != y - 3) return 14;
        long double n = -1.25L * argc;
        if (!__builtin_isfinite(n) || !__builtin_signbit(n) || __builtin_isnan(n) || (float)n != -1.25f) return 15;
        unsigned char bytes[17] = {0};
        _mm_storeu_si128(bytes + 1, _mm_set1_epi8(37));
        if (bytes[0] || bytes[1] != 37 || bytes[16] != 37) return 8;
        if (*walk(&head, 0) != 11 || *walk(&head, 1) != 3 || walk(&head, 9)[-1] != 17) return 1;
        if (label[2] != 'c' || label[3]) return 2;
        *walk(&head, 2) = 23;
        if (table[1] != 23) return 3;
        // The source has a constant shadow. The destination must take its new value.
        memcpy(&root.p, &last, sizeof last);
        if (walk(&root, 0)[-1] != 29 || *root.p != 53) return 7;
        struct node copy;
        copy = head;
        if (walk(&copy, 0)[1] != 13 || walk(&copy, 1)[1] != 9) return 4;
        int **r = memmove(v + 1, v, 3 * sizeof *v);
        if (*r[0] != 3 || *r[1] != 5 || *r[2] != 17) return 5;
        memmove(v, v + 1, 3 * sizeof *v);
        if (*v[0] != 3 || *v[1] != 5 || *v[2] != 17) return 6;
        memcpy(v, v + 1, 0);
        memset(v + 1, 0, sizeof *v);
        return *v[0] != 3 || v[1] || *v[2] != 17;
    }
    case 2: return walk(&head, 0)[2];
    case 3: return walk(&head, 1)[-1];
    case 4: return walk(&head, 7)[2];
    case 5: return label[4];
    case 6: ((char *)label)[0] = 'x'; return 0;
    case 7: return *escape(v, 0);
    case 8: escape(v, 1); return *v[0];
    case 9: escape(v, 2); return *v[0];
    case 10: rewrite((unsigned char *)v + 7); return *v[0];
    case 11: memcpy(v, v + 3, 7); return *v[0];
    case 12: memcpy(v + 1, v + 5, 9); return 0;
    case 13: memset(v + 5, 0, 9); return 0;
    case 14: v[0] = (int *)(uintptr_t)a; return *v[0];
    case 15: save_global(); return *root.p;
    case 16: return **(int **)((char *)v + 1);
    case 17: memcpy(v, v + 1, 16); return 0;
    case 18: return argv[argc + 1] != 0;
    case 19: return argv[1][2];
    case 20: {
        unsigned char byte;
        memcpy(&byte, &root.p, 1);
        memcpy(&root.p, &byte, 1);
        return *root.p;
    }
    case 21: {
        int *p;
        save_local(&p);
        return *p;
    }
    case 22: return _mm_movemask_epi8(_mm_loadu_si128((char *)v + sizeof v - 15));
    case 23: _mm_storeu_si128((char *)v + sizeof v - 15, _mm_set1_epi8(0)); return 0;
    case 24: return __builtin_isfinite(*(long double *)((char *)v + sizeof v - 15));
    case 25: return *(unsigned __int128 *)((char *)v + sizeof v - 15) % argc;
    default: {
        // Writing the same bytes must still clear the last partially covered slot.
        char *p = (char *)v + 1;
        _mm_storeu_si128(p, _mm_loadu_si128(p));
        return *v[2];
    }
    }
}
