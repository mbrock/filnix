/* The C half of the C ABI check in ../../rust.nix (rustc.tests.c-abi).
   The struct definitions match abi.rs. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t n; } Seg;
typedef struct { Seg *p; bool ok; } Pair;
typedef union { Seg *p; int32_t e; } U;
typedef struct { union { Seg *ok; int32_t err; }; bool is_ok; } Res;
typedef struct { const uint8_t *p; size_t len; } Slice;
typedef struct { double x; const uint64_t *p; } FloatPtr;
typedef struct { const uint64_t *a; const uint64_t *b; } TwoPtrs;
typedef union { struct { uint64_t n; const uint64_t *p; } s; uint8_t b[16]; } Hidden;

Pair rs_pair(void);
U rs_union(void);
Res rs_res(void);
Slice rs_slice(void);
FloatPtr rs_float_ptr(void);
uint64_t rs_sum_slice(Slice);
uint64_t rs_read_pair(Pair);
uint64_t rs_read_union(U);
uint64_t rs_read_two(TwoPtrs, FloatPtr);
uint64_t rs_calls_c(void);
Hidden rs_hidden(void);
uint64_t rs_read_hidden(Hidden);
uint64_t rs_stack(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, Slice);

static Seg *seg(uint64_t n)
{
    Seg *s = malloc(sizeof(Seg));
    s->n = n;
    return s;
}

Pair c_pair(uint64_t n) { return (Pair){ seg(n), true }; }
U c_union(uint64_t n) { U u; u.p = seg(n); return u; }
uint64_t c_sum_slice(Slice s)
{
    uint64_t t = 0;
    for (size_t i = 0; i < s.len; i++)
        t += s.p[i];
    return t;
}
uint64_t c_read_pair(Pair s) { return s.ok ? s.p->n : 0; }

int main(void)
{
    static const uint8_t bytes[3] = { 1, 2, 3 };
    static const uint64_t a = 100, b = 200, c = 300;

    printf("rust returns pair %lu\n", (unsigned long)rs_pair().p->n);
    printf("rust returns union %lu\n", (unsigned long)rs_union().p->n);
    printf("rust returns result %lu\n", (unsigned long)rs_res().ok->n);
    Slice s = rs_slice();
    printf("rust returns slice %u\n", s.p[0] + s.p[1] + s.p[2]);
    FloatPtr f = rs_float_ptr();
    printf("rust returns float ptr %lu\n", (unsigned long)(*f.p + (uint64_t)(f.x * 2)));

    printf("c passes slice %lu\n", (unsigned long)rs_sum_slice((Slice){ bytes, 3 }));
    printf("c passes pair %lu\n", (unsigned long)rs_read_pair((Pair){ seg(40), true }));
    U u;
    u.p = seg(50);
    printf("c passes union %lu\n", (unsigned long)rs_read_union(u));
    printf("c passes two %lu\n",
           (unsigned long)rs_read_two((TwoPtrs){ &a, &b }, (FloatPtr){ 1.0, &c }));

    Hidden h = rs_hidden();
    const uint64_t *hp;
    memcpy(&hp, h.b, sizeof hp);
    printf("rust returns hidden %lu\n", (unsigned long)*hp);
    const uint64_t *cp = &c;
    memcpy(h.b, &cp, sizeof cp);
    h.s.p = &a;
    printf("c passes hidden %lu\n", (unsigned long)rs_read_hidden(h));
    printf("c passes on stack %lu\n",
           (unsigned long)rs_stack(1, 2, 3, 4, 5, 6, (Slice){ bytes, 3 }));

    printf("rust calls c %lu\n", (unsigned long)rs_calls_c());
    return 0;
}
