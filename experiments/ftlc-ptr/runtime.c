// FTLC embeds this file after its own libc. Only the Pizlonator supplies
// the hidden arguments to the allocator and the I/O boundary.
struct __pz_desc {
    void *base;
    unsigned long size;
    unsigned long owner; // 0: read-only, 1: heap, 2: global, 3 and up: stack depth
    struct __pz_desc **shadow;
};

struct __pz_object {
    struct __pz_desc d;
    struct __pz_object *next, *pending;
    int marked;
};

struct __pz_frame {
    struct __pz_frame *caller;
    unsigned long count;
    struct __pz_desc *roots[];
};

static struct __pz_object *__pz_objects;
static unsigned long __pz_budget = 65536;

// Linux supplies distinct writable strings. The vector can change, so keep
// the original bounds and descriptor identities outside the program's reach.
static struct __pz_desc *__pz_args;
static unsigned long __pz_arg_count;

struct __pz_desc *__pz_start(int argc, char **argv) {
    if (__pz_args || argc < 0) __builtin_trap();
    __pz_arg_count = (unsigned long)argc + 1;
    __pz_args = calloc(__pz_arg_count, sizeof *__pz_args);
    if (!__pz_args) __builtin_trap();
    __pz_args->base = argv;
    __pz_args->size = __pz_arg_count * sizeof *argv;
    __pz_args->owner = 2;
    __pz_args->shadow = calloc(__pz_arg_count, sizeof *__pz_args->shadow);
    if (!__pz_args->shadow) __builtin_trap();
    for (int i = 0; i < argc; ++i) {
        struct __pz_desc *d = &__pz_args[i + 1];
        d->base = argv[i];
        d->size = strlen(argv[i]) + 1;
        d->owner = 2;
        __pz_args->shadow[i] = d;
    }
    return __pz_args;
}

static void __pz_mark(struct __pz_desc *d, struct __pz_object **work) {
    if (!d || d->owner != 1) return;
    struct __pz_object *o = (struct __pz_object *)d;
    if (o->marked) return;
    o->marked = 1;
    o->pending = *work;
    *work = o;
}

static void __pz_scan(struct __pz_desc *d, struct __pz_object **work) {
    if (d->shadow)
        for (unsigned long i = 0; i < d->size / 8; i++) __pz_mark(d->shadow[i], work);
}

static void __pz_release(struct __pz_desc *d) {
    free(d->shadow);
    free(d->base);
    d->shadow = 0;
    d->base = 0;
    d->size = 0;
}

// Scan every stack aggregate and global directly. Their shadows can point
// back to themselves, so only heap descriptors enter the worklist.
__attribute__((noinline)) unsigned long __pz_collect(struct __pz_frame *frame) {
    struct __pz_object *work = 0;
    for (unsigned long i = 0; i < __pz_arg_count; ++i) __pz_scan(&__pz_args[i], &work);
    for (; frame; frame = frame->caller) {
        for (unsigned long i = 0; i < frame->count; i++) {
            struct __pz_desc *d = frame->roots[i];
            if (!d) continue;
            if (d->owner == 1) __pz_mark(d, &work);
            else __pz_scan(d, &work);
        }
    }
    while (work) {
        struct __pz_object *o = work;
        work = o->pending;
        __pz_scan(&o->d, &work);
    }
    unsigned long reclaimed = 0;
    __pz_budget = 65536;
    struct __pz_object **link = &__pz_objects;
    while (*link) {
        struct __pz_object *o = *link;
        if (o->marked) {
            __pz_budget += sizeof *o + o->d.size * (o->d.shadow ? 2 : 1);
            o->marked = 0;
            link = &o->next;
        } else {
            *link = o->next;
            if (o->d.base) {
                reclaimed += o->d.size;
                __pz_release(&o->d);
            }
            free(o);
        }
    }
    return reclaimed;
}

// This can run in the middle of a store, where roots are not published.
// Charge the next collection budget, but never collect from here.
static int __pz_shadow(struct __pz_desc *d) {
    unsigned long words = (d->size + 7) / 8;
    d->shadow = calloc(words, 8);
    if (!d->shadow) return 0;
    __pz_budget = words * 8 < __pz_budget ? __pz_budget - words * 8 : 0;
    return 1;
}

__attribute__((noinline)) void __pz_first_store(struct __pz_desc *d, unsigned long offset, struct __pz_desc *value) {
    if (!value) return;
    if (!__pz_shadow(d)) __builtin_trap();
    d->shadow[offset / 8] = value;
}

__attribute__((noinline)) void *__pz_alloc(unsigned long count, unsigned long width,
        struct __pz_frame *frame, struct __pz_desc **result, int stress) {
    *result = 0;
    if (width && count > 0x7fffffffffffUL / width) return 0;
    unsigned long size = count * width;
    unsigned long cost = sizeof(struct __pz_object) + size;
    if (stress || cost > __pz_budget) __pz_collect(frame);
    __pz_budget = cost < __pz_budget ? __pz_budget - cost : 0;
    // Zero the payload, including recycled storage. Even a zero-size object
    // gets a distinct base that free can check, but admits no byte access.
    void *p = calloc(1, size ? size : 1);
    if (!p) return 0;
    struct __pz_object *o = calloc(1, sizeof *o);
    if (!o) { free(p); return 0; }
    o->d.base = p;
    o->d.size = size;
    o->d.owner = 1;
    o->next = __pz_objects;
    __pz_objects = o;
    *result = &o->d;
    return p;
}

void __pz_free(void *p, struct __pz_desc *d) {
    if (!p && !d) return;
    if (!d || d->owner != 1 || !p || d->base != p) __builtin_trap();
    __pz_release(d);
}

void *__pz_realloc(void *p, unsigned long n, struct __pz_desc *old,
        struct __pz_frame *frame, struct __pz_desc **result, int stress) {
    if (!p && !old) return __pz_alloc(1, n, frame, result, stress);
    if (!p || !old || old->owner != 1 || old->base != p) __builtin_trap();
    *result = 0;
    if (!n) { __pz_release(old); return 0; }
    // The caller roots old across the collection inside __pz_alloc.
    void *q = __pz_alloc(1, n, frame, result, stress);
    if (!q) return 0;
    unsigned long kept = n < old->size ? n : old->size;
    memcpy(q, p, kept);
    if (old->shadow && kept >= 8) {
        if (!__pz_shadow(*result)) {
            __pz_release(*result);
            *result = 0;
            return 0;
        }
        memcpy((*result)->shadow, old->shadow, kept & ~7UL);
    }
    __pz_release(old);
    return q;
}

// Checked calls acquire a hidden frame and target __pz_collect instead.
unsigned long __ftlc_collect(void) { return 0; }

// A short read invalidates only the slots it actually overwrote. The pass
// has already checked that the entire requested range is writable.
long __pz_read(int fd, void *p, unsigned long n, struct __pz_desc *d) {
    long got = read(fd, p, n);
    if (got > 0 && d->shadow) {
        unsigned long start = (unsigned long)p - (unsigned long)d->base;
        for (unsigned long i = start / 8; i < (start + got + 7) / 8; ++i) d->shadow[i] = 0;
    }
    return got;
}

// These scalar routines go through the same IR pass as application code.
// They need no knowledge of descriptors and never read past a terminator.
unsigned long __pz_checked_strlen(const char *s) {
    unsigned long n = 0;
    while (s[n]) ++n;
    return n;
}

int __pz_checked_strcmp(const char *a, const char *b) {
    while (*a && *a == *b) { ++a; ++b; }
    return (unsigned char)*a - (unsigned char)*b;
}

int __pz_checked_strncmp(const char *a, const char *b, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i)
        if (!a[i] || a[i] != b[i]) return (unsigned char)a[i] - (unsigned char)b[i];
    return 0;
}

unsigned long __pz_checked_strnlen(const char *s, unsigned long n) {
    unsigned long i = 0;
    while (i < n && s[i]) ++i;
    return i;
}

void *__pz_checked_memchr(const void *p, int c, unsigned long n) {
    const unsigned char *s = p;
    for (unsigned long i = 0; i < n; ++i)
        if (s[i] == (unsigned char)c) return (void *)(s + i);
    return 0;
}

char *__pz_checked_strchr(const char *s, int c) {
    while (*s && *s != (char)c) ++s;
    return *s == (char)c ? (char *)s : 0;
}

char *__pz_checked_strrchr(const char *s, int c) {
    char *last = 0;
    do {
        if (*s == (char)c) last = (char *)s;
    } while (*s++);
    return last;
}

char *__pz_checked_strstr(const char *s, const char *needle) {
    unsigned long n = __pz_checked_strlen(needle);
    if (!n) return (char *)s;
    while (*s) {
        if (!__pz_checked_strncmp(s, needle, n)) return (char *)s;
        ++s;
    }
    return 0;
}

unsigned long __pz_checked_strspn(const char *s, const char *set) {
    unsigned long i = 0;
    while (s[i] && __pz_checked_strchr(set, s[i])) ++i;
    return i;
}

unsigned long __pz_checked_strcspn(const char *s, const char *set) {
    unsigned long i = 0;
    while (s[i] && !__pz_checked_strchr(set, s[i])) ++i;
    return i;
}

char *__pz_checked_strpbrk(const char *s, const char *set) {
    s += __pz_checked_strcspn(s, set);
    return *s ? (char *)s : 0;
}

char *__pz_checked_strcpy(char *d, const char *s) {
    char *p = d;
    while ((*p++ = *s++)) {}
    return d;
}

char *__pz_checked_strcat(char *d, const char *s) {
    __pz_checked_strcpy(d + __pz_checked_strlen(d), s);
    return d;
}

char *__pz_checked_strncpy(char *d, const char *s, unsigned long n) {
    unsigned long i = 0;
    for (; i < n && s[i]; ++i) d[i] = s[i];
    for (; i < n; ++i) d[i] = 0;
    return d;
}

char *__pz_checked_strncat(char *d, const char *s, unsigned long n) {
    char *p = d + __pz_checked_strlen(d);
    while (n-- && *s) *p++ = *s++;
    *p = 0;
    return d;
}

char *__pz_checked_strndup(const char *s, unsigned long n) {
    n = __pz_checked_strnlen(s, n);
    char *p = malloc(n + 1);
    if (p) {
        __pz_checked_strncpy(p, s, n);
        p[n] = 0;
    }
    return p;
}

char *__pz_checked_strdup(const char *s) {
    return __pz_checked_strndup(s, ~0UL);
}

char *__pz_checked_strtok_r(char *s, const char *delim, char **save) {
    if (!s) s = *save;
    if (!s) return 0;
    s += __pz_checked_strspn(s, delim);
    char *end = s + __pz_checked_strcspn(s, delim);
    if (*end) *end++ = 0;
    *save = end;
    return *s ? s : 0;
}

static char *__pz_token;
char *__pz_checked_strtok(char *s, const char *delim) {
    return __pz_checked_strtok_r(s, delim, &__pz_token);
}

int __pz_checked_puts(const char *s) {
    unsigned long n = __pz_checked_strlen(s);
    __ftl_put_str(s, n);
    __ftl_put_char('\n');
    return n < 0x7fffffffUL ? (int)n + 1 : 0x7fffffff;
}

void __pz_checked_format(const char *s) {
    if (!s) s = "(null)";
    __ftl_put_str(s, __pz_checked_strlen(s));
}
