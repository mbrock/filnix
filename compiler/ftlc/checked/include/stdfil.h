#ifndef FTLC_STDFIL_H
#define FTLC_STDFIL_H

#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
typedef bool filc_bool;
#else
typedef _Bool filc_bool;
#endif

void *__ftlc_bound(void *, unsigned long, int);
int __ftlc_flags(void *);
unsigned long __ftlc_collect(void);

static inline void zerror(const char *message) { (void)message; __builtin_trap(); }
#define ZASSERT(test) do { if (!(test)) zerror(#test); } while (0)
#define ZSAFETY_CHECK(test) ZASSERT(test)

static inline void *zgc_alloc(size_t n) { return malloc(n); }
static inline void *zgc_aligned_alloc(size_t a, size_t n) { return aligned_alloc(a, n); }
static inline void *zgc_realloc(void *p, size_t n) { return realloc(p, n); }
static inline void zgc_free(void *p) { free(p); }
static inline void zgc_request_and_wait(void) { __ftlc_collect(); }

static inline void *zgetlower(void *p) { return __ftlc_bound(p, 0, -1); }
static inline void *zgetupper(void *p) { return __ftlc_bound(p, 0, 1); }
static inline filc_bool zhasvalidcap(void *p) { return __ftlc_flags(p) & 1; }
static inline filc_bool zis_readonly(void *p) { return (__ftlc_flags(p) & 2) != 0; }
#define zlength(p) ({ __typeof__((p) + 0) __z_p = (p); \
    (size_t)((__typeof__(__z_p))zgetupper(__z_p) - __z_p); })

static inline void *zgc_aligned_realloc(void *p, size_t alignment, size_t n) {
    if (!p) return zgc_aligned_alloc(alignment, n);
    ZASSERT(zhasvalidcap(p) && p == zgetlower(p));
    if (!n) return zgc_realloc(p, 0);
    void *fresh = zgc_aligned_alloc(alignment, n);
    if (!fresh) return NULL;
    size_t old = zlength((char *)p);
    memcpy(fresh, p, old < n ? old : n);
    zgc_free(p);
    return fresh;
}

static inline filc_bool zvalinbounds(void *p, size_t n) {
    if (!n) return 1;
    unsigned long upper = (unsigned long)zgetupper(p);
    return (unsigned long)p >= (unsigned long)zgetlower(p) &&
           (unsigned long)p < upper && n <= upper - (unsigned long)p;
}
static inline filc_bool zinbounds(void *p) { return zvalinbounds(p, 1); }
static inline void zcheck_readonly(const void *p, size_t n) { ZASSERT(zvalinbounds((void *)p, n)); }
static inline void zcheck(void *p, size_t n) {
    zcheck_readonly(p, n);
    ZASSERT(!n || !zis_readonly(p));
}
static inline size_t zchecked_add(size_t a, size_t b) {
    ZASSERT(b <= (size_t)-1 - a);
    return a + b;
}
static inline size_t zchecked_mul(size_t a, size_t b) {
    ZASSERT(!a || b <= (size_t)-1 / a);
    return a * b;
}

static inline void *zmkptr(void *p, unsigned long a) { return __ftlc_bound(p, a, 0); }
static inline void *zorptr(void *p, unsigned long bits) { return zmkptr(p, (unsigned long)p | bits); }
static inline void *zandptr(void *p, unsigned long bits) { return zmkptr(p, (unsigned long)p & bits); }
static inline void *zxorptr(void *p, unsigned long bits) { return zmkptr(p, (unsigned long)p ^ bits); }
static inline void *zretagptr(void *p, void *old, unsigned long mask) {
    ZASSERT(!((unsigned long)p & ~mask));
    return zorptr(p, (unsigned long)old & ~mask);
}

static inline void zmemset(void *dst, unsigned value, size_t n) {
    zcheck(dst, n);
    volatile unsigned char *p = (volatile unsigned char *)dst;
    while (n--) *p++ = value;
}
// Keep the checked bulk move so aligned pointer shadows move with the data.
static __attribute__((noinline)) void zmemmove(void *dst, void *src, size_t n) { memmove(dst, src, n); }

// Ordinary checked pointer stores keep the entries strong on either collector.
// Never turn a table index or a missing exact address into a capability.
typedef struct zptrtable {
    int lock;
    size_t count;
    void **entries;
} zptrtable;
typedef struct zexact_ptrtable { zptrtable table; } zexact_ptrtable;

// An interior handle makes free(table) trap, as required by stdfil.h.
static inline zptrtable *zptrtable_new(void) {
    return (zptrtable *)((char *)zgc_alloc(16 + sizeof(zptrtable)) + 16);
}
static inline zexact_ptrtable *zexact_ptrtable_new(void) {
    return (zexact_ptrtable *)zptrtable_new();
}
static inline filc_bool zexact_ptrtable_is_weak(zexact_ptrtable *t) { (void)t; return 0; }

static inline void __z_lock(zptrtable *t) {
    while (__atomic_exchange_n(&t->lock, 1, __ATOMIC_ACQUIRE)) {}
}
static inline void __z_unlock(zptrtable *t) {
    __atomic_store_n(&t->lock, 0, __ATOMIC_RELEASE);
}
static inline size_t __z_insert(zptrtable *t, void *p, int exact) {
    if (!zhasvalidcap(p)) return 0;
    __z_lock(t);
    size_t slot = t->count;
    for (size_t i = 0; i < t->count; ++i) {
        void *old = t->entries[i];
        if (!zhasvalidcap(old)) slot = i;
        else if (old == p && (exact || zgetlower(old) == zgetlower(p))) {
            slot = i;
            break;
        }
    }
    if (slot == t->count) {
        if (!slot || slot == zlength(t->entries)) {
            size_t bytes = zchecked_mul(slot ? slot : 8, 2 * sizeof(void *));
            t->entries = (void **)zgc_realloc(t->entries, bytes);
            ZASSERT(t->entries);
        }
        ++t->count;
    }
    t->entries[slot] = p;
    __z_unlock(t);
    return 16384 + 16 * slot;
}
static inline size_t zptrtable_encode(zptrtable *t, void *p) { return __z_insert(t, p, 0); }
static inline void *zptrtable_decode(zptrtable *t, size_t id) {
    if (id < 16384 || (id & 15)) return NULL;
    size_t slot = (id - 16384) / 16;
    __z_lock(t);
    void *p = slot < t->count ? t->entries[slot] : NULL;
    __z_unlock(t);
    return zhasvalidcap(p) ? p : NULL;
}
static inline size_t zexact_ptrtable_encode(zexact_ptrtable *t, void *p) {
    __z_insert(&t->table, p, 1);
    return (size_t)p;
}
static inline void *zexact_ptrtable_decode(zexact_ptrtable *t, size_t address) {
    void *p = (void *)address;
    __z_lock(&t->table);
    for (size_t i = 0; i < t->table.count; ++i) {
        void *entry = t->table.entries[i];
        if ((size_t)entry == address && zhasvalidcap(entry)) {
            p = entry;
            break;
        }
    }
    __z_unlock(&t->table);
    return p;
}

#ifdef __cplusplus
}
#endif
#endif
