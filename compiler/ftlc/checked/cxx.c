// FTLC's native string helpers also serve libc's private formatting buffers.
// The checked copies use the same 24-byte layout, but never read past a
// substring, inspect malloc headers or round up the collector's allocation.
char *__pz_checked___ftl_sdata(struct __ftl_string *s) {
    return s->cap < 0 ? s->p : (char *)s;
}
long __pz_checked___ftl_slen(struct __ftl_string *s) {
    return s->cap < 0 ? s->n : ((unsigned char *)s)[23];
}
void __pz_checked___ftl_ssetlen(struct __ftl_string *s, long n) {
    if (s->cap < 0) {
        s->n = n;
        s->p[n] = 0;
    } else {
        if ((unsigned long)n > 22) __builtin_trap();
        memset((char *)s + n, 0, 23 - n);
        ((unsigned char *)s)[23] = n;
    }
}
void __pz_checked___ftl_str_free(struct __ftl_string *s) {
    if (s->cap < 0) free(s->p);
    memset(s, 0, sizeof *s);
}
long __pz_checked___ftl_scap(struct __ftl_string *s) {
    return s->cap < 0 ? (s->cap & 0x7fffffffffffffffL) - 1 : 22;
}
void __pz_checked___ftl_str_set(struct __ftl_string *s, const char *p, long n) {
    if (n > __ftl_scap(s)) {
        char *q = __ftl_alloc(n + 1);
        memcpy(q, p, n);
        if (s->cap < 0) free(s->p);
        s->p = q;
        s->cap = (n + 1) | (long)0x8000000000000000UL;
    } else memmove(__ftl_sdata(s), p, n);
    __ftl_ssetlen(s, n);
}
void __pz_checked___ftl_str_cat(struct __ftl_string *s, const char *a, long na, const char *b, long nb) {
    struct __ftl_string tmp = {0};
    __ftl_str_set(&tmp, a, na);
    __ftl_str_append_raw(&tmp, b, nb);
    __ftl_str_free(s);
    memcpy(s, &tmp, sizeof tmp);
}
void __pz_checked___ftl_str_copy(struct __ftl_string *d, struct __ftl_string *s) {
    if (s != d) __ftl_str_set(d, __ftl_sdata(s), __ftl_slen(s));
}
void __pz_checked___ftl_str_append_raw(struct __ftl_string *s, const char *p, long n) {
    long len = __ftl_slen(s);
    if ((unsigned long)n > 0x7ffffffffffeUL - len) __builtin_trap();
    // The source can be a slice of the old allocation.
    if (len + n > __ftl_scap(s)) {
        long cap = 2 * (__ftl_scap(s) + 1);
        if (cap <= len + n) cap = len + n + 1;
        char *q = __ftl_alloc(cap);
        memcpy(q, __ftl_sdata(s), len);
        memcpy(q + len, p, n);
        if (s->cap < 0) free(s->p);
        s->p = q;
        s->cap = cap | (long)0x8000000000000000UL;
    } else memmove(__ftl_sdata(s) + len, p, n);
    __ftl_ssetlen(s, len + n);
}
void __pz_checked___ftl_str_push(struct __ftl_string *s, int c) {
    char ch = c;
    __ftl_str_append_raw(s, &ch, 1);
}
void __pz_checked___ftl_str_substr(struct __ftl_string *d, struct __ftl_string *s, long pos, long n) {
    long len = __ftl_slen(s);
    if (pos > len) pos = len;
    if ((unsigned long)n > (unsigned long)(len - pos)) n = len - pos;
    __ftl_str_set(d, __ftl_sdata(s) + pos, n);
}
int __pz_checked___ftl_cmp_bytes(const char *a, long an, const char *b, long bn) {
    int cmp = memcmp(a, b, an < bn ? an : bn);
    return cmp ? cmp : (an > bn) - (an < bn);
}
int __pz_checked___ftl_str_lt(struct __ftl_string *a, struct __ftl_string *b) {
    return __ftl_cmp_bytes(__ftl_sdata(a), __ftl_slen(a), __ftl_sdata(b), __ftl_slen(b)) < 0;
}
int __pz_checked___ftl_str_eq(struct __ftl_string *a, struct __ftl_string *b) {
    return __ftl_slen(a) == __ftl_slen(b) && !memcmp(__ftl_sdata(a), __ftl_sdata(b), __ftl_slen(a));
}
int __pz_checked___ftl_memeq(const char *a, const char *b, long n) { return !memcmp(a, b, n); }
long __pz_checked___ftl_find_raw(const char *s, long len, const char *p, long n, long from) {
    if (from < 0 || from > len || n < 0 || n > len - from) return -1;
    if (!n) return from;
    for (long i = from; i <= len - n; ++i)
        if (!memcmp(s + i, p, n)) return i;
    return -1;
}
long __pz_checked___ftl_str_find_raw(struct __ftl_string *s, const char *p, long n, long from) {
    return __pz_checked___ftl_find_raw(__ftl_sdata(s), __ftl_slen(s), p, n, from);
}
long __pz_checked___ftl_index_of(const char *p, long from, long n, int c) {
    if (from < 0) return -1;
    for (long i = from; i < n; ++i)
        if ((unsigned char)p[i] == (unsigned char)c) return i;
    return -1;
}
long __pz_checked___ftl_str_find_char(struct __ftl_string *s, int c, long from) {
    return __pz_checked___ftl_index_of(__ftl_sdata(s), from, __ftl_slen(s), c);
}
unsigned long __pz_checked___ftl_hash_str(const char *p, long n) {
    unsigned long h = 14695981039346656037UL;
    for (long i = 0; i < n; ++i) h = (h ^ (unsigned char)p[i]) * 1099511628211UL;
    return h;
}
unsigned long __pz_checked___ftl_str_hash(struct __ftl_string *s) {
    return __pz_checked___ftl_hash_str(__ftl_sdata(s), __ftl_slen(s));
}

// Copy pointer-bearing elements with their shadow slots, including when a
// vector moves between allocations or reverses its contents.
char *__pz_checked___ftl_vec_alloc(long bytes, long esz) {
    long al = esz & -esz;
    return al > 16 ? (char *)aligned_alloc(al, bytes) : __ftl_alloc(bytes);
}
int __pz_checked___ftl_vec_set_capacity(struct __ftl_vec *v, long c, long esz) {
    if (esz <= 0 || c < v->n || (unsigned long)c > 0x7fffffffffffUL / esz) __builtin_trap();
    char *p = __ftl_vec_alloc(c * esz, esz);
    if (!p) __builtin_trap();
    memcpy(p, v->p, v->n * esz);
    free(v->p);
    v->p = p;
    v->cap = c;
    return 0;
}
void __pz_checked___ftl_reverse(char *p, long n, long esz) {
    if (n < 2) return;
    char *tmp = __ftl_alloc(esz);
    for (long i = 0, j = n - 1; i < j; ++i, --j) {
        memcpy(tmp, p + i * esz, esz);
        memcpy(p + i * esz, p + j * esz, esz);
        memcpy(p + j * esz, tmp, esz);
    }
    free(tmp);
}
void __pz_checked___ftl_node_free(char *p, long n) { (void)n; free(p); }
void __pz_checked___ftl_free_later(char *p) { free(p); }
void *__pz_aligned(unsigned long align, unsigned long size, struct __pz_thread *t, int stress) {
    if (!align || (align & (align - 1)) || align > 0x40000000UL) return 0;
    if (stress) __pz_gc_collect(t);
    struct __pz_header *h = __pz_gc_alloc_aligned(t, size, align < 16 ? 16 : align);
    return h ? (void *)(h + 1) : 0;
}

int __pz_checked___ftl_fmt_u64(char *b, unsigned long v) {
    int i = 24;
    do { b[--i] = '0' + v % 10; v /= 10; } while (v);
    return i;
}
// from_chars must consume the rest of the digits even after overflow.
long __pz_checked___ftl_parse_u64(const char *first, const char *end, int base, unsigned long *out, int *overflow) {
    unsigned long v = 0;
    const char *p = first;
    *overflow = 0;
    if (base < 2 || base > 36) __builtin_trap();
    for (; p < end; ++p) {
        unsigned c = (unsigned char)*p;
        unsigned d = c - '0';
        if (d >= 10) {
            unsigned letter = (c | 32) - 'a';
            if (letter >= 26) break;
            d = letter + 10;
        }
        if (d >= (unsigned)base) break;
        if (v > (~0UL - d) / base) *overflow = 1;
        v = v * base + d;
    }
    *out = v;
    return p - first;
}
int __pz_checked___ftl_u64_dec_fast(unsigned long v, char *p) {
    char b[24];
    int i = __pz_checked___ftl_fmt_u64(b, v);
    memcpy(p, b + i, 24 - i);
    return 24 - i;
}
char *__pz_checked___ftl_msg_put(char *p, const char *s, unsigned long v, int num) {
    while (*s) *p++ = *s++;
    if (num) {
        if (num == 2 && (long)v < 0) *p++ = '-', v = -v;
        p += __pz_checked___ftl_u64_dec_fast(v, p);
    }
    *p = 0;
    return p;
}
// Decimal integers always fit in a fresh inline string, including the sign.
void __pz_checked___ftl_str_from_i64(struct __ftl_string *s, long v) {
    memset(s, 0, sizeof *s);
    char *end = __pz_checked___ftl_msg_put((char *)s, "", v, 2);
    __ftl_ssetlen(s, end - (char *)s);
}
void __pz_checked___ftl_str_from_u64(struct __ftl_string *s, unsigned long v) {
    memset(s, 0, sizeof *s);
    char *end = __pz_checked___ftl_msg_put((char *)s, "", v, 1);
    __ftl_ssetlen(s, end - (char *)s);
}
void __pz_checked___ftl_terminate_msg(const char *name, const char *what) {
    fputs("terminate called", stderr);
    if (name) { fputs(" after throwing ", stderr); fputs(name, stderr); }
    if (what) { fputs(": ", stderr); fputs(what, stderr); }
    fputc('\n', stderr);
}

int __pz_checked___ftl_guard_acquire(long *g) {
    for (;;) {
        long expected = 0;
        if (__atomic_compare_exchange_n(g, &expected, -1L, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return 1;
        if (expected > 0) return 0;
    }
}
void __pz_checked___ftl_guard_release(long *g, long *seq) {
    long n = __atomic_fetch_add(seq, 1L, __ATOMIC_RELAXED) + 1;
    __atomic_store_n(g, n, __ATOMIC_RELEASE);
}
void __pz_checked___ftl_guard_abort(long *g) {
    __atomic_store_n(g, 0L, __ATOMIC_RELEASE);
}
