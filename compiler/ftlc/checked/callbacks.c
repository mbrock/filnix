#include <search.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

unsigned long __ftlc_collect(void);
typedef int *(*action)(int *, int);

__attribute__((weak)) int *missing(int *, int);
__attribute__((weak)) int *advance(int *p, int n) { return p + n; }
static action optional = missing;
static int *retreat(int *p, int n) { return p - n; }
static int *stay(int *p, int n) { return p; }
static int *twice(int *p, int n) { return p + 2 * n; }
static int *copy(int *p, int n) {
    int *q = malloc(sizeof *q);
    *q = p[n];
    return q;
}
static int *wrong(int *p, long n) { return p; }
static action table[] = {advance, retreat, stay, twice, copy};
static void increment(int *p) { ++*p; }
static int *second(int *p) { return p + 1; }
typedef void (*eraser)(void *);

__attribute__((noinline)) static void each(void **items, int n, eraser fn) {
    for (int i = 0; i < n; ++i) fn(items[i]);
}

__attribute__((noinline)) static int *apply(action fn, int *p) {
    return fn(p, 1);
}

__attribute__((noinline)) static int *walk(action fn, action *next, int *p, int count) {
    for (int i = 0; i < count; ++i) {
        p = fn(p, 1);
        fn = next[i];
    }
    return p;
}

struct row { int *key; char padding[64]; int *value; };

static int compare(const void *a, const void *b) {
    const struct row *x = a, *y = b;
    __ftlc_collect();
    return *x->key - *y->key;
}

static int order(const void *a, const void *b, void *direction) {
    return *(int *)direction * compare(a, b);
}

static int by_number(const void *a, const void *b) {
    return *(const int *)a - *(const int *)b;
}

static void last(void) { puts("last"); }
static void first(void) {
    __ftlc_collect();
    puts("first");
}

int main(int argc, char **argv) {
    if (missing || optional || !advance || table[0] != advance) return 7;
    int count = 0;
    void (*update)(int *) = argc == 14 ? NULL : increment;
    update(&count);
    if (count != 1) return 6;
    // Pointers of any type cross such a call with their own bounds.
    void *items[] = {&count, &count};
    each(items, 2, (eraser)update);
    char *(*erased)(const void *) = (char *(*)(const void *))second;
    int pair[] = {5, 8};
    if (count != 3 || *(int *)erased(pair) != 8) return 6;
    int *v = malloc(4 * sizeof *v);
    for (int i = 0; i < 4; i++) v[i] = 11 + i;
    action *saved = malloc(sizeof table);
    memcpy(saved, table, sizeof table);
    int keys[] = {2, 3, 1};
    struct row rows[] = {{keys, {0}, v + 1}, {keys + 1, {0}, v + 2}, {keys + 2, {0}, v}};
    switch (argc) {
    case 1: {
        if (atexit(last) || atexit(first)) return 12;
        int expected[] = {13, 11, 12, 14, 13};
        for (int i = 0; i < 5; i++) {
            int *result = apply(saved[i], v + 1);
            __ftlc_collect();
            if (*result != expected[i]) return 1;
        }
        if (walk(NULL, saved, v, 0) != v || walk(twice, saved, v, 3) != v + 2) return 9;
        qsort(v, 1, sizeof *v, (int (*)(const void *, const void *))v);
        qsort(rows, 3, sizeof *rows, compare);
        struct row *hit = bsearch(rows + 1, rows, 3, sizeof *rows, compare);
        if (hit != rows + 1 || *hit[-1].value != 11 || *hit[1].value != 13) return 2;
        int reverse = -1;
        qsort_r(rows, 3, sizeof *rows, order, &reverse);
        for (int i = 0; i < 3; ++i)
            if (*rows[i].key != 3 - i || *rows[i].value != 13 - i) return 3;
        qsort(keys, 3, sizeof *keys, by_number);
        if (keys[0] != 1 || keys[1] != 2 || keys[2] != 3 || bsearch(&reverse, keys, 3, sizeof *keys, by_number))
            return 8;
        if (bsearch(keys, keys, 0, sizeof *keys, (int (*)(const void *, const void *))wrong)) return 11;
        void *tree = NULL;
        for (int i = 0; i < 3; ++i)
            if (*(int **)tsearch(keys + i, &tree, by_number) != keys + i) return 12;
        __ftlc_collect();
        int two = 2;
        if (*(int **)tfind(&two, &tree, by_number) != keys + 1) return 13;
        tdelete(&two, &tree, by_number);
        if (tfind(&two, &tree, by_number) || *(int **)tfind(keys + 2, &tree, by_number) != keys + 2) return 14;
        return saved[0] != advance || saved[1] == advance;
    }
    case 2: return *apply(NULL, v);
    case 3: return *apply((action)(uintptr_t)saved[0], v);
    case 4: return *apply((action)v, v);
    case 5: {
        int *(*other)(int *, long) = wrong;
        memcpy(saved, &other, sizeof other);
        return *apply(saved[0], v);
    }
    case 6: return *apply((action)((char *)saved[0] + 1), v);
    case 7: return *(unsigned char *)advance;
    case 8: return *(unsigned char *)saved[1];
    case 9: return *apply(saved[0], v + 3);
    case 10: qsort(rows, 4, sizeof *rows, compare); return 4;
    case 11: qsort(rows, (size_t)-1, sizeof *rows, compare); return 5;
    case 12: return bsearch(rows, rows, (size_t)-1, sizeof *rows, compare) != NULL;
    case 13: {
        unsigned char *byte = (unsigned char *)saved;
        unsigned char same = *byte;
        *byte = same;
        return *apply(saved[0], v);
    }
    case 15:
        saved[1] = (action)(uintptr_t)saved[1];
        walk(stay, saved, v, 3);
        return 10;
    case 16:
        return bsearch(keys, keys, 3, sizeof *keys, (int (*)(const void *, const void *))wrong) != NULL;
    case 17: {
        // The first probe is one past the table, even after the comparator is inlined.
        static const int sorted[] = {2, 7};
        return bsearch(keys, sorted, 4, sizeof *sorted, by_number) != NULL;
    }
    case 18: return atexit((void (*)(void))(uintptr_t)last);
    case 21:
        if (atexit(last)) return 13;
        exit(0);
    case 19: ((void (*)(unsigned long))update)((unsigned long)&count); return 14;
    case 20: return ((int *)erased(pair))[1];
    default: return 7;
    }
}
