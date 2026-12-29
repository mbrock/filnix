#include <stdfil.h>

static int *interior(void) {
    int *base = zgc_alloc(2 * sizeof(int));
    base[1] = 71;
    return zmkptr(base, (unsigned long)(base + 1));
}

int main(int argc, char **argv) {
    int *only = interior();
    zgc_request_and_wait();
    ZASSERT(*only == 71);
    int **box = zgc_alloc(sizeof *box);
    *box = only;
    int **grown = zgc_aligned_realloc(box, 128, 3 * sizeof *box);
    ZASSERT(!zhasvalidcap(box) && !((unsigned long)grown & 127));
    ZASSERT(**grown == 71 && !grown[2]);
    int *p = zgc_aligned_alloc(64, 16);
    ZASSERT(p && !((unsigned long)p & 63) && !p[3]);
    p[2] = 47;
    int *q = p + 2;
    ZASSERT(zgetlower(q) == p && zgetupper(q) == p + 4 && zlength(q) == 2);
    ZASSERT(zvalinbounds(q, 8) && !zvalinbounds(q, 9) && !zvalinbounds(q, (size_t)-1));
    ZASSERT(zhasvalidcap(p + 4) && !zinbounds(p + 4) && !zinbounds(p - 1));
    ZASSERT(!zhasvalidcap((void *)17) && !zinbounds(NULL) && zvalinbounds(NULL, 0));
    ZASSERT(zis_readonly("abc") && !zis_readonly(p));
    int local = 13;
    void *tag = zretagptr(q, zorptr(&local, 3), ~3UL);
    ZASSERT(*(int *)zandptr(tag, ~3UL) == 47 && *(int *)zxorptr(tag, 3) == 47);
    if (argc == 2) return *(int *)zgetupper(q);
    if (argc == 3) return *(int *)zmkptr(p, (unsigned long)&local);
    if (argc == 4) zcheck("abc", 1);
    if (argc == 5) zchecked_mul((size_t)-1, 2);
    int *slots[2] = { q, NULL };
    zmemmove(slots + 1, slots, sizeof q);
    ZASSERT(*slots[1] == 47);
    zmemset(slots, 0, sizeof q);
    ZASSERT(!zhasvalidcap(slots[0]));
    zptrtable *table = zptrtable_new();
    zexact_ptrtable *exact = zexact_ptrtable_new();
    size_t id = zptrtable_encode(table, q);
    ZASSERT(id >= 16384 && !(id & 15) && !zptrtable_decode(table, id + 1));
    ZASSERT(zexact_ptrtable_encode(exact, q) == (size_t)q);
    ZASSERT(!zhasvalidcap(zexact_ptrtable_decode(exact, (size_t)p)));
    size_t ids[33];
    for (int i = 0; i < 33; ++i) {
        int *v = zgc_alloc(sizeof *v);
        *v = i + 37;
        ids[i] = zptrtable_encode(table, v);
    }
    zgc_request_and_wait();
    for (int i = 0; i < 33; ++i) ZASSERT(*(int *)zptrtable_decode(table, ids[i]) == i + 37);
    ZASSERT(*(int *)zptrtable_decode(table, id) == 47);
    ZASSERT(*(int *)zexact_ptrtable_decode(exact, (size_t)q) == 47);
    zgc_free(p);
    zgc_request_and_wait();
    ZASSERT(!zhasvalidcap(q) && !zinbounds(q));
    ZASSERT(!zptrtable_encode(table, q) && !zptrtable_decode(table, id));
    void *dead = zexact_ptrtable_decode(exact, (size_t)q);
    ZASSERT(dead == q && !zhasvalidcap(dead));
    if (argc == 6) return *q;
    if (argc == 7) zgc_free(table);
    return 0;
}
