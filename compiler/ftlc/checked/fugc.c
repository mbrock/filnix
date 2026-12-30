// Collector-agnostic memory-safety and safepoint-reload test suite.
// Uses 16-byte-aligned allocation sizes so bounds traps match identically
// under both the small collector and real FUGC (FILC_MINALIGN = 16).
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

unsigned long __ftlc_collect(void);

struct node { struct node *next; int value; };
static struct node *root;
static _Atomic(int *) published;

__attribute__((noinline)) static void publish(void) {
    int *p = malloc(16);
    p[1] = 71;
    atomic_store_explicit(&published, p + 1, memory_order_release);
}

static void check_boxes(void) {
    publish();
    __ftlc_collect();
    int *first = atomic_exchange(&published, NULL);
    __ftlc_collect();
    if (*first != 71) abort();
    atomic_store(&published, first);
    _Atomic(int *) local;
    atomic_store(&local, first);
    _Atomic(int *) *slots = calloc(4, sizeof *slots);
    if (atomic_load(slots)) abort();
    atomic_store(slots + 1, first);
    int *second = malloc(16);
    second[2] = 93;
    int *expected = NULL;
    if (atomic_compare_exchange_strong(&published, &expected, second + 2)) abort();
    __ftlc_collect();
    if (*expected != 71 || !atomic_compare_exchange_strong(&published, &expected, second + 2)) abort();
    if (*atomic_exchange(&published, first) != 93 || *expected != 71) abort();
    if (*atomic_exchange(&local, second + 2) != 71) abort();
    expected = second + 2;
    if (!atomic_compare_exchange_strong(&local, &expected, first)) abort();
    atomic_store(slots + 2, second + 2);
    __ftlc_collect();
    if (*atomic_load(&local) != 71) abort();
    int *copy;
    memcpy(&copy, slots + 1, sizeof copy);
    memmove(slots, slots + 1, 2 * sizeof *slots);
    atomic_store(slots + 2, first);
    slots = realloc(slots, 64);
    atomic_store(&published, NULL);
    __ftlc_collect();
    if (atomic_load(&published) || *copy != 71 || *atomic_load(slots) != 71 ||
        *atomic_load(slots + 1) != 93 || *atomic_load(slots + 2) != 71) abort();
    free(first - 1);
    free(second);
    free(slots);
}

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

__attribute__((noinline)) static unsigned read_word(const void *p) {
    unsigned value;
    memcpy(&value, p, sizeof value);
    return value;
}

__attribute__((noinline)) static void write_word(void *p, unsigned value) {
    memcpy(p, &value, sizeof value);
}

__attribute__((noinline)) static uintptr_t read_bits(const void *p) {
    uintptr_t value;
    memcpy(&value, p, sizeof value);
    return value;
}

__attribute__((noinline)) static void write_bits(void *p, uintptr_t value) {
    memcpy(p, &value, sizeof value);
}

__attribute__((noinline)) static void install(int **slot, int *p) { *slot = p; }
__attribute__((noinline)) static void forward(int **slots, int *p) { install(slots + 1, p); }

__attribute__((noinline)) static void release(int *p) { free(p); }
__attribute__((noinline)) static void maybe_release(int *p, int i) { if (!i) release(p); }

__attribute__((noinline)) static int read_twice(int *p, int *alias) {
    int sum = 0;
    for (int i = 0; i < 2; ++i) {
        sum += p[i];
        maybe_release(alias, i);
    }
    return sum;
}

__attribute__((noinline)) static void store_local(int **box) {
    int local = 8;
    *box = &local;
}

__attribute__((noinline)) static int borrow_live(int **box) {
    int local = 42;
    *box = &local;
    return **box;
}

__attribute__((noinline)) static int check_borrowed_locals(void) {
    _Alignas(64) int a[] = {17, 42}, b[] = {5, 9};
    unsigned char bytes[10001];
    int *target = malloc(sizeof *target);
    *target = 123;
    int **slot = malloc(sizeof *slot);
    *slot = target;
    int *volatile *aligned_box = malloc(2 * sizeof *aligned_box);
    aligned_box[0] = a;
    aligned_box[1] = b;
    if (((uintptr_t)aligned_box[0] & 63) || ((uintptr_t)aligned_box[1] & 63)) return 1;
    memset(bytes, 0x5a, sizeof bytes);
    memcpy(bytes + 10000 - 8, slot, sizeof *slot);
    __ftlc_collect();
    int *recovered = 0;
    memcpy(&recovered, bytes + 10000 - 8, sizeof recovered);
    if (*recovered != 123 || aligned_box[0][1] != 42 || aligned_box[1][0] != 5) return 2;
    free(target);
    free(slot);
    free((void *)aligned_box);
    return 0;
}

// A guard at each end leaves the header and shadow reachable. The second page
// is the only reference to an object until the program unmaps it.
__attribute__((noinline)) static int *map_pages(void) {
    char *map = mmap(NULL, 3 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || mprotect(map, 4096, PROT_NONE) || mprotect(map + 8192, 4096, PROT_NONE)) abort();
    int **slot = (int **)(map + 4096);
    *slot = malloc(16);
    **slot = 57;
    __ftlc_collect();
    int *kept = *slot;
    if (*kept != 57 || munmap(map, 3 * 4096)) abort();
    __ftlc_collect();
    if (*kept != 57 || munmap(map, 3 * 4096) != -1) abort();
    return (int *)slot;
}

int main(int argc, char **argv) {
    (void)argv;
    if (argc == 1) {
        _Atomic(uintptr_t) flags = 5;
        if (atomic_fetch_or(&flags, 10) != 5 || atomic_fetch_and(&flags, 6) != 15 ||
            atomic_fetch_xor(&flags, 3) != 6 || atomic_load(&flags) != 5) abort();
        atomic_thread_fence(memory_order_seq_cst);
        check_boxes();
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
        int *live = 0;
        if (borrow_live(&live) != 42) return 4;
        if (check_borrowed_locals()) return 5;
        unsigned char bytes[9];
        write_word(bytes + 5, 0x12345678);
        if (read_word(bytes + 5) != 0x12345678) return 6;
        int *slots[2];
        forward(slots, calloc(4, sizeof(int)));
        __ftlc_collect();
        if (*slots[1] != 0) return 7;
        map_pages();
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
    case 7: store_local(box); return **box;         // use-after-return via heap slot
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
    case 14: *box = &local; return (*box)[1];       // padding is outside the local
    case 15:
        atomic_store(&published, p + 1);
        free(p);
        __ftlc_collect();
        return *atomic_load(&published);
    case 16: {
        atomic_store(&published, p);
        volatile unsigned char *bytes = (volatile unsigned char *)&published;
        bytes[3] = bytes[3]; // Even an unchanged byte must revoke the lower.
        return *atomic_load(&published);
    }
    case 17: atomic_store(&published, p + 7); return atomic_load(&published)[1];
    case 18: return *map_pages();                   // read after munmap
    case 19: return read_word((char *)p + 29);
    case 20: write_word((char *)p + 29, 0); break;
    case 21: free(p); return read_word(p);
    case 22: write_word(box, read_word(box)); return **box;
    case 23: return read_twice(p, *box);
    case 24: {
        unsigned char bytes[9];
        write_word(bytes + 6, 42);
        break;
    }
    case 25: write_bits(box, read_bits(box)); return **box;
    default: return 0;
    }
    return 7;
}
