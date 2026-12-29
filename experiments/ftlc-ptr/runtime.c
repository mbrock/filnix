// FTLC embeds this file after its own libc. Only the Pizlonator supplies
// the hidden arguments to the allocator and the I/O boundary.
struct __pz_desc {
    void *base;
    unsigned long size;
    unsigned long owner; // 0: read-only, 1: heap, 2: global, 3: code, 4+: stack depth; bit 63: borrowed handler
    struct __pz_desc **shadow;
};

// A caller can decode an unused argument. Zero selects the dispatcher's
// trap arm only if the program actually calls through the pointer.
long __pz_target(void *p, struct __pz_desc *d) {
    if (!d || d->owner != 3 || p != d->base) return 0;
    return *(const long *)p;
}

// A heap temporary cannot retain pointers into the caller's stack. Swap
// whole shadow slots through a small stack buffer, even for large records.
static void __pz_checked_swap(char *a, char *b, unsigned long width) {
    // A partial slot cannot carry a capability. Scalar stores clear the
    // affected slots without copying shadow words through the scratch space.
    if (width < sizeof(void *)) {
        for (unsigned long i = 0; i < width; ++i) {
            char x = a[i];
            a[i] = b[i];
            b[i] = x;
        }
        return;
    }
    unsigned long tmp[8];
    while (width) {
        unsigned long n = width < sizeof tmp ? width : sizeof tmp;
        memcpy(tmp, a, n);
        memcpy(a, b, n);
        memcpy(b, tmp, n);
        a += n;
        b += n;
        width -= n;
    }
}

// Build a max heap from the last parent up, then move each maximum to
// the end. The comparator always sees elements in the original array.
static void __pz_checked_sort(char *base, unsigned long n, unsigned long width,
        __compar_fn_t cmp, __compar_d_fn_t cmp_r, void *context) {
    if (n < 2) return;
    if (!width || n > ~0UL / width) __builtin_trap();
    unsigned long start = n / 2;
    while (n > 1) {
        unsigned long root = 0;
        if (start) root = --start;
        else __pz_checked_swap(base, base + --n * width, width);
        while (root < n / 2) {
            unsigned long child = 2 * root + 1;
            char *p = base + root * width, *q = base + child * width;
            if (child + 1 < n && (cmp ? cmp(q, q + width) : cmp_r(q, q + width, context)) < 0) {
                ++child;
                q += width;
            }
            if ((cmp ? cmp(p, q) : cmp_r(p, q, context)) >= 0) break;
            __pz_checked_swap(p, q, width);
            root = child;
        }
    }
}

void __pz_checked_qsort(void *base, unsigned long n, unsigned long width, __compar_fn_t cmp) {
    __pz_checked_sort(base, n, width, cmp, 0, 0);
}

void __pz_checked_qsort_r(void *base, unsigned long n, unsigned long width, __compar_d_fn_t cmp, void *context) {
    __pz_checked_sort(base, n, width, 0, cmp, context);
}

void *__pz_checked_bsearch(const void *key, const void *base, unsigned long n, unsigned long width, __compar_fn_t cmp) {
    if (n && (!width || n > ~0UL / width)) __builtin_trap();
    unsigned long lo = 0;
    while (lo < n) {
        unsigned long mid = lo + (n - lo) / 2;
        const char *p = (const char *)base + mid * width;
        int order = cmp(key, p);
        if (!order) return (void *)p;
        if (order < 0) n = mid;
        else lo = mid + 1;
    }
    return 0;
}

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

struct __pz_handler {
    struct __pz_object o;
    struct __pz_handler *next;
};

struct __pz_jump {
    jmp_buf state;
    void *env;
    struct __pz_desc *desc;
    unsigned long serial;
    unsigned long count;
    struct __pz_desc **roots;
    struct __pz_jump *next;
};

struct __pz_scope {
    struct __pz_scope *prev;
    struct __pz_jump *jumps;
    struct __pz_handler *handlers;
};
_Static_assert(sizeof(struct __pz_scope) == 24, "update the scope slot in pizlo.cpp");

static struct __pz_object *__pz_objects;
static unsigned long __pz_budget = 65536;
static struct __pz_scope *__pz_top;
static unsigned long __pz_serial;

// Linux supplies distinct writable strings. The vector can change, so keep
// the original bounds and descriptor identities outside the program's reach.
static struct __pz_desc *__pz_args;
static unsigned long __pz_arg_count;
// The caller can store heap pointers in the shared localtime/gmtime result.
static struct tm __pz_calendar;
static struct __pz_desc __pz_calendar_desc = {&__pz_calendar, sizeof(struct tm), 2};
static char __pz_tmpnam_buf[20];
static struct __pz_desc __pz_tmpnam_desc = {__pz_tmpnam_buf, sizeof __pz_tmpnam_buf, 2};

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

static int __pz_is_object(const struct __pz_desc *d) {
    return d->owner == 1 || (d->owner & (1UL << 63));
}

static void __pz_mark(struct __pz_desc *d, struct __pz_object **work) {
    if (!d || !__pz_is_object(d)) return;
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

static void __pz_root(struct __pz_desc *d, struct __pz_object **work) {
    if (!d) return;
    if (__pz_is_object(d)) __pz_mark(d, work);
    else __pz_scan(d, work);
}

// Scan every stack aggregate and global directly. Their shadows can point
// back to themselves, so only heap descriptors enter the worklist.
__attribute__((noinline)) unsigned long __pz_collect(struct __pz_frame *frame) {
    struct __pz_object *work = 0;
    __pz_scan(&__pz_calendar_desc, &work);
    __pz_scan(&__pz_tmpnam_desc, &work);
    for (unsigned long i = 0; i < __pz_arg_count; ++i) __pz_scan(&__pz_args[i], &work);
    for (struct __pz_scope *s = __pz_top; s; s = s->prev) {
        for (struct __pz_handler *h = s->handlers; h; h = h->next)
            __pz_mark(&h->o.d, &work);
        for (struct __pz_jump *j = s->jumps; j; j = j->next) {
            __pz_root(j->desc, &work);
            for (unsigned long i = 0; i < j->count; ++i) __pz_root(j->roots[i], &work);
        }
    }
    for (; frame; frame = frame->caller)
        for (unsigned long i = 0; i < frame->count; i++) __pz_root(frame->roots[i], &work);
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

// A short read invalidates only the slots it actually overwrote.
static void __pz_clear(struct __pz_desc *d, void *p, unsigned long n) {
    if (!n || !d->shadow) return;
    unsigned long start = (unsigned long)p - (unsigned long)d->base;
    for (unsigned long i = start / 8; i < (start + n + 7) / 8; ++i) d->shadow[i] = 0;
}

long __pz_read(int fd, void *p, unsigned long n, struct __pz_desc *d) {
    long got = read(fd, p, n);
    if (got > 0) __pz_clear(d, p, got);
    return got;
}

static unsigned long __pz_room(struct __pz_desc *d, const void *p, int writing) {
    if (!d || !d->size || (writing && !d->owner)) __builtin_trap();
    unsigned long off = (unsigned long)p - (unsigned long)d->base;
    if (off >= d->size) __builtin_trap();
    return d->size - off;
}

unsigned long __pz_string(struct __pz_desc *d, const char *p) {
    unsigned long n = __pz_room(d, p, 0);
    for (unsigned long i = 0; i < n; ++i) if (!p[i]) return i;
    __builtin_trap();
}

__attribute__((noinline)) void __pz_enter(struct __pz_scope *s, struct __pz_frame *caller,
                                          unsigned long handlers, int stress) {
    unsigned long cost = handlers * sizeof(struct __pz_handler);
    if (handlers && (stress || cost > __pz_budget)) __pz_collect(caller);
    s->prev = __pz_top;
    s->jumps = 0;
    s->handlers = 0;
    __pz_top = s;
}

__attribute__((noinline)) struct __pz_desc *__pz_borrow(void *p, unsigned long size,
                                                        unsigned long depth, struct __pz_scope *s) {
    struct __pz_handler *h = calloc(1, sizeof *h);
    if (!h) __builtin_trap();
    __pz_budget = sizeof *h < __pz_budget ? __pz_budget - sizeof *h : 0;
    h->o.d.base = p;
    h->o.d.size = size;
    h->o.d.owner = (1UL << 63) | depth;
    h->o.next = __pz_objects;
    __pz_objects = &h->o;
    h->next = s->handlers;
    s->handlers = h;
    return &h->o.d;
}

__attribute__((noinline)) void __pz_leave(struct __pz_scope *s) {
    if (__pz_top != s) __builtin_trap();
    __pz_top = s->prev;
    while (s->handlers) {
        struct __pz_handler *h = s->handlers;
        s->handlers = h->next;
        free(h->o.d.shadow);
        h->o.d.shadow = 0;
        h->o.d.base = 0;
        h->o.d.size = 0;
        h->o.d.owner = 1;
    }
    while (s->jumps) {
        struct __pz_jump *j = s->jumps;
        s->jumps = j->next;
        free(j->roots);
        free(j);
    }
}

// Keep machine state outside C memory. A jmp_buf holds only a monotonic serial
// and zero padding; longjmp validates the active scope and unwinds inner ones.
__attribute__((noinline)) long *__pz_jump_buffer(long *env, struct __pz_desc *d, struct __pz_frame *save) {
    if (((unsigned long)env & 7) != 0) __builtin_trap();
    if (__pz_room(d, env, save != 0) < sizeof(jmp_buf)) __builtin_trap();
    unsigned long words = sizeof(jmp_buf) / sizeof(long);
    if (save) {
        struct __pz_scope *s = __pz_top;
        if (!s) __builtin_trap();
        for (struct __pz_scope *o = s->prev; o; o = o->prev)
            for (struct __pz_jump *k = o->jumps; k; k = k->next)
                if (k->env == env && k->desc == d) k->serial = 0;
        struct __pz_jump *j = s->jumps;
        while (j && (j->env != env || j->desc != d)) j = j->next;
        if (!j) {
            j = calloc(1, sizeof *j);
            if (!j) __builtin_trap();
            j->env = env;
            j->desc = d;
            j->next = s->jumps;
            s->jumps = j;
        }
        struct __pz_desc **roots = 0;
        if (save->count) {
            roots = malloc(save->count * sizeof *roots);
            if (!roots) __builtin_trap();
            memcpy(roots, save->roots, save->count * sizeof *roots);
        }
        free(j->roots);
        j->roots = roots;
        j->count = save->count;
        if (!++__pz_serial) __builtin_trap();
        j->serial = __pz_serial;
        __pz_clear(d, env, sizeof(jmp_buf));
        env[0] = (long)j->serial;
        for (unsigned long i = 1; i < words; ++i) env[i] = 0;
        return j->state;
    }
    unsigned long serial = (unsigned long)env[0];
    if (!serial) __builtin_trap();
    for (unsigned long i = 1; i < words; ++i)
        if (env[i]) __builtin_trap();
    for (struct __pz_scope *s = __pz_top; s; s = s->prev) {
        for (struct __pz_jump *j = s->jumps; j; j = j->next) {
            if (j->serial != serial || j->env != env || j->desc != d) continue;
            while (__pz_top != s) __pz_leave(__pz_top);
            return j->state;
        }
    }
    __builtin_trap();
}

static int __pz_int_arg(va_list ap, struct __pz_desc *ad) {
    int arg;
    if (__pz_room(ad, ap, 0) < sizeof arg) __builtin_trap();
    memcpy(&arg, ap, sizeof arg);
    return arg;
}

int __pz_os_openat(int fd, const char *path, int flags, va_list ap, struct __pz_desc *pd, struct __pz_desc *ad) {
    __pz_string(pd, path);
    int mode = 0, tmp = 020000000 | __FTL_O_DIRECTORY;
    if ((flags & 64) || (flags & tmp) == tmp) mode = __pz_int_arg(ap, ad);
    return openat(fd, path, flags, mode);
}

int __pz_os_open(const char *path, int flags, va_list ap, struct __pz_desc *pd, struct __pz_desc *ad) {
    return __pz_os_openat(-100, path, flags, ap, pd, ad);
}

long __pz_os_pread(int fd, void *buf, unsigned long n, long off, struct __pz_desc *d) {
    if (n && __pz_room(d, buf, 1) < n) __builtin_trap();
    long got = pread(fd, buf, n, off);
    if (got > 0) __pz_clear(d, buf, got);
    return got;
}

long __pz_os_pwrite(int fd, const void *buf, unsigned long n, long off, struct __pz_desc *d) {
    if (n && __pz_room(d, buf, 0) < n) __builtin_trap();
    return pwrite(fd, buf, n, off);
}

int __pz_os_fcntl(int fd, int cmd, va_list ap, struct __pz_desc *ad) {
    // Linux F_GETFD/F_GETFL take no argument. Only F_SETFD/F_SETFL,
    // F_DUPFD and F_DUPFD_CLOEXEC can consume an integer here.
    if (cmd == 1 || cmd == 3) return fcntl(fd, cmd, 0L);
    if (cmd == 0 || cmd == 2 || cmd == 4 || cmd == 1030)
        return fcntl(fd, cmd, (long)__pz_int_arg(ap, ad));
    errno = 95;
    return -1;
}

int __pz_os___ftl_assert_fail(const char *expr, const char *file, int line,
                              struct __pz_desc *ed, struct __pz_desc *fd) {
    __pz_string(ed, expr);
    __pz_string(fd, file);
    return __ftl_assert_fail(expr, file, line);
}

// FTLC returns a literal from its 134-entry table or reuses one buffer
// for unknown errors. Each distinct allocation keeps its own read-only bounds.
char *__pz_os_strerror(int error, struct __pz_desc **result) {
    static struct __pz_desc messages[134], unknown;
    static char buffer[sizeof __ftl_strerror_buf];
    char *s = strerror(error);
    unsigned long size = strlen(s) + 1;
    struct __pz_desc *d = &unknown;
    if (s == __ftl_strerror_buf) {
        // Native perror reuses its buffer without updating our bounds.
        s = memcpy(buffer, s, size);
    } else {
        if ((unsigned)error >= sizeof messages / sizeof *messages) __builtin_trap();
        d = &messages[error];
    }
    d->base = s;
    d->size = size;
    *result = d;
    return s;
}

void __pz_os_perror(const char *s, struct __pz_desc *d) {
    unsigned long n = s ? __pz_string(d, s) : 0;
    if (n) {
        int saved = errno;
        __ftl_before_stderr();
        write(2, s, n);
        write(2, ": ", 2);
        errno = saved;
    }
    perror(0);
}

// The target-specific part of FTLC's runtime follows this file.
int mkfifo(const char *, unsigned);
int symlink(const char *, const char *);
int rename(const char *, const char *);
int chdir(const char *);
int chmod(const char *, unsigned);
long readlink(const char *, char *, unsigned long);
char *getcwd(char *, unsigned long);
char *realpath(const char *, char *);
int fstatat(int, const char *, struct stat *, int);
int faccessat(int, const char *, int, int);
int unlinkat(int, const char *, int);
int symlinkat(const char *, int, const char *);

// Check the entire destination before a system call can have side effects.
// Fixed-size results pass through private storage so a failed call changes
// neither the caller's bytes nor their shadow.
static void __pz_output(struct __pz_desc *d, void *p, unsigned long n) {
    if (__pz_room(d, p, 1) < n) __builtin_trap();
}

static void __pz_commit(struct __pz_desc *d, void *p, const void *src, unsigned long n) {
    memcpy(p, src, n);
    __pz_clear(d, p, n);
}

static int __pz_stat(int fd, const char *path, int flags, struct stat *st, struct __pz_desc *d) {
    __pz_output(d, st, sizeof *st);
    struct stat result = {0};
    int status = path ? fstatat(fd, path, &result, flags) : fstat(fd, &result);
    if (!status) __pz_commit(d, st, &result, sizeof result);
    return status;
}

int __pz_os_fstat(int fd, struct stat *st, struct __pz_desc *d) {
    return __pz_stat(fd, 0, 0, st, d);
}

int __pz_os_fstatat(int fd, const char *path, struct stat *st, int flags, struct __pz_desc *pd, struct __pz_desc *d) {
    __pz_string(pd, path);
    return __pz_stat(fd, path, flags, st, d);
}

int __pz_os_stat(const char *path, struct stat *st, struct __pz_desc *pd, struct __pz_desc *d) {
    return __pz_os_fstatat(-100, path, st, 0, pd, d);
}

int __pz_os_lstat(const char *path, struct stat *st, struct __pz_desc *pd, struct __pz_desc *d) {
    return __pz_os_fstatat(-100, path, st, 0x100, pd, d);
}

int __pz_os_faccessat(int fd, const char *path, int mode, int flags, struct __pz_desc *d) {
    __pz_string(d, path);
    return faccessat(fd, path, mode, flags);
}

int __pz_os_unlinkat(int fd, const char *path, int flags, struct __pz_desc *d) {
    __pz_string(d, path);
    return unlinkat(fd, path, flags);
}

int __pz_os_linkat(int fd, const char *a, int to, const char *b, int flags, struct __pz_desc *ad, struct __pz_desc *bd) {
    __pz_string(ad, a);
    __pz_string(bd, b);
    return linkat(fd, a, to, b, flags);
}

int __pz_os_symlinkat(const char *a, int fd, const char *b, struct __pz_desc *ad, struct __pz_desc *bd) {
    __pz_string(ad, a);
    __pz_string(bd, b);
    return symlinkat(a, fd, b);
}

static int __pz_temp(char *path, struct __pz_desc *d, int dir) {
    unsigned long n = __pz_string(d, path);
    __pz_output(d, path, n + 1);
    // Even a failed attempt can replace the six trailing Xs.
    if (n >= 6 && !strcmp(path + n - 6, "XXXXXX")) __pz_clear(d, path + n - 6, 6);
    return __ftl_mktemp(path, dir, 0);
}

int __pz_os_mkstemp(char *path, struct __pz_desc *d) {
    return __pz_temp(path, d, 0);
}

char *__pz_os_mkdtemp(char *path, struct __pz_desc *d, struct __pz_desc **result) {
    int status = __pz_temp(path, d, 1);
    *result = status ? 0 : d;
    return status ? 0 : path;
}

#define PZ_PATH(fn) int __pz_os_##fn(const char *path, struct __pz_desc *d) { \
    __pz_string(d, path); return fn(path); }
PZ_PATH(remove)
PZ_PATH(unlink)
PZ_PATH(rmdir)
PZ_PATH(chdir)
PZ_PATH(chroot)
#undef PZ_PATH

#define PZ_MODE(fn, type) int __pz_os_##fn(const char *path, type mode, struct __pz_desc *d) { \
    __pz_string(d, path); return fn(path, mode); }
PZ_MODE(mkdir, unsigned)
PZ_MODE(mkfifo, unsigned)
PZ_MODE(chmod, unsigned)
PZ_MODE(access, int)
PZ_MODE(creat, int)
#undef PZ_MODE

#define PZ_PATHS(fn) int __pz_os_##fn(const char *a, const char *b, struct __pz_desc *ad, struct __pz_desc *bd) { \
    __pz_string(ad, a); __pz_string(bd, b); return fn(a, b); }
PZ_PATHS(link)
PZ_PATHS(symlink)
PZ_PATHS(rename)
#undef PZ_PATHS

int __pz_os_mknod(const char *path, unsigned mode, unsigned long dev, struct __pz_desc *d) {
    __pz_string(d, path);
    return mknod(path, mode, dev);
}

int __pz_os_fchmodat(int fd, const char *path, unsigned mode, int flags, struct __pz_desc *d) {
    __pz_string(d, path);
    return fchmodat(fd, path, mode, flags);
}

int __pz_os_chown(const char *path, unsigned uid, unsigned gid, struct __pz_desc *d) {
    __pz_string(d, path);
    return chown(path, uid, gid);
}

int __pz_os_lchown(const char *path, unsigned uid, unsigned gid, struct __pz_desc *d) {
    __pz_string(d, path);
    return lchown(path, uid, gid);
}

// Keep the native DIR opaque. A directory and its borrowed record have
// independent lifetimes from the caller's perspective: only the record
// admits byte reads, and closing the stream revokes both descriptors.
struct __pz_dir {
    struct __pz_object handle, *entry;
    struct __pz_dir *next;
};
static struct __pz_dir *__pz_dirs;

static DIR *__pz_register_dir(DIR *p, struct __pz_desc **result) {
    *result = 0;
    if (!p) return 0;
    struct __pz_dir *dir = calloc(1, sizeof *dir);
    if (!dir || !(dir->entry = calloc(1, sizeof *dir->entry))) __builtin_trap();
    dir->handle.d.base = p;
    dir->next = __pz_dirs;
    __pz_dirs = dir;
    *result = &dir->handle.d;
    return p;
}

DIR *__pz_os_opendir(const char *path, struct __pz_desc *d, struct __pz_desc **result) {
    __pz_string(d, path);
    return __pz_register_dir(opendir(path), result);
}

DIR *__pz_os_fdopendir(int fd, struct __pz_desc **result) {
    return __pz_register_dir(fdopendir(fd), result);
}

static struct __pz_dir **__pz_find_dir(DIR *p, struct __pz_desc *d) {
    struct __pz_dir **link = &__pz_dirs;
    while (*link && &(*link)->handle.d != d) link = &(*link)->next;
    if (!*link || d->base != p) __builtin_trap();
    return link;
}

struct dirent *__pz_os_readdir(DIR *p, struct __pz_desc *d, struct __pz_desc **result) {
    struct __pz_desc *entry = &(*__pz_find_dir(p, d))->entry->d;
    struct dirent *e = readdir(p);
    *result = 0;
    if (e) {
        // Native readdir copies only the variable-length kernel record.
        unsigned long n = strlen(e->d_name) + 1;
        memset(e->d_name + n, 0, sizeof *e - __builtin_offsetof(struct dirent, d_name) - n);
        entry->base = e;
        entry->size = sizeof *e;
        *result = entry;
    }
    return e;
}

int __pz_os_dirfd(DIR *p, struct __pz_desc *d) {
    __pz_find_dir(p, d);
    return dirfd(p);
}

void __pz_os_rewinddir(DIR *p, struct __pz_desc *d) {
    __pz_find_dir(p, d);
    rewinddir(p);
}

static void __pz_retire(struct __pz_object *o) {
    // Reuse the collector's freed-object list until the last alias dies.
    o->d.base = 0;
    o->d.size = 0;
    o->d.owner = 1;
    o->next = __pz_objects;
    __pz_objects = o;
    __pz_budget = __pz_budget > sizeof *o ? __pz_budget - sizeof *o : 0;
}

int __pz_os_closedir(DIR *p, struct __pz_desc *d) {
    struct __pz_dir **link = __pz_find_dir(p, d);
    struct __pz_dir *dir = *link;
    *link = dir->next;
    __pz_retire(dir->entry);
    __pz_retire(&dir->handle);
    return closedir(p);
}

long __pz_os_readlink(const char *path, char *buf, unsigned long n, struct __pz_desc *pd, struct __pz_desc *d) {
    __pz_string(pd, path);
    if (n) __pz_output(d, buf, n);
    long got = readlink(path, buf, n);
    if (got > 0) __pz_clear(d, buf, got);
    return got;
}

char *__pz_os_getcwd(char *buf, unsigned long n, struct __pz_desc *d, struct __pz_desc **result) {
    __pz_output(d, buf, n);
    char *p = getcwd(buf, n);
    if (p) __pz_clear(d, buf, __pz_string(d, buf) + 1);
    *result = p ? d : 0;
    return p;
}

char *__pz_os_realpath(const char *path, char *buf, struct __pz_desc *pd,
                      struct __pz_desc *d, struct __pz_desc **result) {
    __pz_string(pd, path);
    char tmp[4096];
    *result = 0;
    if (!realpath(path, tmp)) return 0;
    unsigned long n = strlen(tmp) + 1;
    __pz_output(d, buf, n);
    __pz_commit(d, buf, tmp, n);
    *result = d;
    return buf;
}

// Checked code cannot change environ. Give each value stable read-only
// bounds, excluding the name and '=' even when two lookups overlap.
char *__pz_os_getenv(const char *name, struct __pz_desc *d, struct __pz_desc **result) {
    static struct __pz_desc *values;
    unsigned long n = __pz_string(d, name);
    *result = 0;
    if (!environ || !n || strchr(name, '=')) return 0;
    if (!values) {
        unsigned long count = 0;
        while (environ[count]) ++count;
        values = calloc(count + 1, sizeof *values);
        if (!values) __builtin_trap();
    }
    for (unsigned long i = 0; environ[i]; ++i) {
        char *s = environ[i];
        if (strncmp(s, name, n) || s[n] != '=') continue;
        s += n + 1;
        values[i].base = s;
        values[i].size = strlen(s) + 1;
        *result = &values[i];
        return s;
    }
    return 0;
}

// A vector needs an in-bounds null sentinel and a checked string for
// every non-null element, including when argv starts inside an array.
static void __pz_vector(char *const *v, struct __pz_desc *d) {
    unsigned long count = __pz_room(d, v, 0) / sizeof *v;
    unsigned long off = (unsigned long)v - (unsigned long)d->base;
    if (off % 8) __builtin_trap();
    for (unsigned long i = 0; i < count; ++i) {
        if (!v[i]) return;
        if (!d->shadow) __builtin_trap();
        __pz_string(d->shadow[off / 8 + i], v[i]);
    }
    __builtin_trap();
}

#define PZ_EXEC(fn) int __pz_os_##fn(const char *path, char *const *args, struct __pz_desc *pd, struct __pz_desc *ad) { \
    __pz_string(pd, path); __pz_vector(args, ad); return fn(path, args); }
PZ_EXEC(execv)
PZ_EXEC(execvp)

#define PZ_EXEC_ENV(fn) int __pz_os_##fn(const char *path, char *const *args, char *const *env, \
    struct __pz_desc *pd, struct __pz_desc *ad, struct __pz_desc *ed) { \
    __pz_string(pd, path); __pz_vector(args, ad); __pz_vector(env, ed); return fn(path, args, env); }
PZ_EXEC_ENV(execve)
PZ_EXEC_ENV(execvpe)

long __pz_os_times(struct tms *out, struct __pz_desc *d) {
    struct tms tmp;
    if (out) __pz_output(d, out, sizeof tmp);
    long t = times(&tmp);
    if (out && t != -1) __pz_commit(d, out, &tmp, sizeof tmp);
    return t;
}

int __pz_os_uname(void *out, struct __pz_desc *d) {
    char tmp[6 * 65] = {0};
    __pz_output(d, out, sizeof tmp);
    int status = __ftl_sysret(__builtin_syscall(__FTL_NR_uname, (long)tmp));
    if (!status) __pz_commit(d, out, tmp, sizeof tmp);
    return status;
}

int __pz_os_pipe(int *fds, struct __pz_desc *d) {
    int pair[2];
    __pz_output(d, fds, sizeof pair);
    int status = pipe(pair);
    if (!status) __pz_commit(d, fds, pair, sizeof pair);
    return status;
}

int __pz_os_waitpid(int pid, int *status, int options, struct __pz_desc *d) {
    int value;
    if (status) __pz_output(d, status, sizeof value);
    int child = waitpid(pid, &value, options);
    if (child > 0 && status) __pz_commit(d, status, &value, sizeof value);
    return child;
}

int __pz_os_wait(int *status, struct __pz_desc *d) {
    return __pz_os_waitpid(-1, status, 0, d);
}

int __pz_os_utime(const char *path, const struct utimbuf *times, struct __pz_desc *pd, struct __pz_desc *td) {
    __pz_string(pd, path);
    if (times && __pz_room(td, times, 0) < sizeof *times) __builtin_trap();
    return utime(path, times);
}

long __pz_os_time(long *out, struct __pz_desc *d) {
    if (out) __pz_output(d, out, sizeof *out);
    long value = time(0);
    if (out && value != -1) __pz_commit(d, out, &value, sizeof value);
    return value;
}

int __pz_os_clock_gettime(int id, struct timespec *out, struct __pz_desc *d) {
    struct timespec ts;
    __pz_output(d, out, sizeof ts);
    int status = clock_gettime(id, &ts);
    if (!status) __pz_commit(d, out, &ts, sizeof ts);
    return status;
}

int __pz_os_nanosleep(const long *req, long *rem, struct __pz_desc *rd, struct __pz_desc *md) {
    long left[2];
    if (__pz_room(rd, req, 0) < sizeof left) __builtin_trap();
    if (rem) __pz_output(md, rem, sizeof left);
    int status = nanosleep(req, rem ? left : 0);
    if (status && errno == 4 && rem) __pz_commit(md, rem, left, sizeof left);
    return status;
}

int __pz_os_gettimeofday(struct timeval *tv, void *tz, struct __pz_desc *td, struct __pz_desc *zd) {
    struct timeval now;
    int zone[2];
    if (tv) __pz_output(td, tv, sizeof now);
    if (tz) __pz_output(zd, tz, sizeof zone);
    int status = gettimeofday(tv ? &now : 0, tz ? zone : 0);
    if (!status && tv) __pz_commit(td, tv, &now, sizeof now);
    if (!status && tz) __pz_commit(zd, tz, zone, sizeof zone);
    return status;
}

int __pz_os_utimensat(int fd, const char *path, const struct timespec *ts, int flags,
                      struct __pz_desc *pd, struct __pz_desc *td) {
    __pz_string(pd, path);
    if (ts && __pz_room(td, ts, 0) < 2 * sizeof *ts) __builtin_trap();
    return utimensat(fd, path, ts, flags);
}

int __pz_os_utimes(const char *path, const struct timeval *tv, struct __pz_desc *pd, struct __pz_desc *td) {
    __pz_string(pd, path);
    if (tv && __pz_room(td, tv, 0) < 2 * sizeof *tv) __builtin_trap();
    return utimes(path, tv);
}

int __pz_os_futimens(int fd, const struct timespec *ts, struct __pz_desc *td) {
    if (ts && __pz_room(td, ts, 0) < 2 * sizeof *ts) __builtin_trap();
    return futimens(fd, ts);
}

// FTLC returns literals for locale names and UTC, and a fixed table of
// abbreviations for local time. Keep old pointers valid across calls.
static struct __pz_desc *__pz_literal(const char *s) {
    static struct __pz_desc strings[256 + 8];
    if (!s) return 0;
    for (int i = 0; i < sizeof strings / sizeof *strings; ++i) {
        struct __pz_desc *d = &strings[i];
        if (d->base && d->base != s) continue;
        d->base = (void *)s;
        d->size = strlen(s) + 1;
        return d;
    }
    __builtin_trap();
}

char *__pz_os_setlocale(int cat, const char *name, struct __pz_desc *d, struct __pz_desc **result) {
    if (name) __pz_string(d, name);
    char *s = setlocale(cat, name);
    *result = __pz_literal(s);
    return s;
}

struct lconv *__pz_os_localeconv(struct __pz_desc **result) {
    static struct __pz_desc d, *shadow[(sizeof(struct lconv) + 7) / 8];
    struct lconv *lc = localeconv();
    // The first ten members are strings. The rest are single bytes.
    _Static_assert(__builtin_offsetof(struct lconv, int_frac_digits) == 80, "lconv layout");
    for (int i = 0; i < 10; ++i) shadow[i] = __pz_literal(((char **)lc)[i]);
    d.base = lc;
    d.size = sizeof *lc;
    d.shadow = shadow;
    *result = &d;
    return lc;
}

static unsigned long __pz_zone_slot(struct __pz_desc *d, const struct tm *tm) {
    unsigned long off = (unsigned long)&tm->tm_zone - (unsigned long)d->base;
    if (off % 8) __builtin_trap();
    return off / 8;
}

static void __pz_export_tm(struct __pz_desc *d, struct tm *out, struct tm *tmp) {
    unsigned long slot = __pz_zone_slot(d, out);
    if (!d->shadow && !__pz_shadow(d)) __builtin_trap();
    __pz_commit(d, out, tmp, sizeof *tmp);
    d->shadow[slot] = __pz_literal(tmp->tm_zone);
}

#define PZ_CALENDAR(fn) \
struct tm *__pz_os_##fn##_r(const long *t, struct tm *out, struct __pz_desc *td, \
                            struct __pz_desc *d, struct __pz_desc **result) { \
    struct tm tmp = {0}; \
    if (__pz_room(td, t, 0) < sizeof *t) __builtin_trap(); \
    __pz_output(d, out, sizeof tmp); \
    *result = 0; \
    if (!fn##_r(t, &tmp)) return 0; \
    __pz_export_tm(d, out, &tmp); \
    *result = d; \
    return out; \
} \
struct tm *__pz_os_##fn(const long *t, struct __pz_desc *td, struct __pz_desc **result) { \
    return __pz_os_##fn##_r(t, &__pz_calendar, td, &__pz_calendar_desc, result); \
}
PZ_CALENDAR(localtime)
PZ_CALENDAR(gmtime)

static long __pz_normalize(struct tm *tm, struct __pz_desc *d, int utc) {
    __pz_output(d, tm, sizeof *tm);
    struct tm tmp = *tm;
    // Only export a pointer written by libc, including on overflow.
    tmp.tm_zone = 0;
    long t = utc ? timegm(&tmp) : mktime(&tmp);
    if (tmp.tm_zone) __pz_export_tm(d, tm, &tmp);
    return t;
}
long __pz_os_timegm(struct tm *tm, struct __pz_desc *d) { return __pz_normalize(tm, d, 1); }
long __pz_os_mktime(struct tm *tm, struct __pz_desc *d) { return __pz_normalize(tm, d, 0); }

char *__pz_os_strptime(const char *s, const char *fmt, struct tm *tm, struct __pz_desc *sd,
                       struct __pz_desc *fd, struct __pz_desc *d, struct __pz_desc **result) {
    __pz_string(sd, s);
    __pz_string(fd, fmt);
    __pz_output(d, tm, sizeof *tm);
    struct tm tmp = *tm;
    tmp.tm_zone = 0;
    char *end = strptime(s, fmt, &tmp);
    *result = end ? sd : 0;
    if (end && tmp.tm_zone) __pz_export_tm(d, tm, &tmp);
    else if (end) __pz_commit(d, tm, &tmp, __builtin_offsetof(struct tm, tm_zone));
    return end;
}

unsigned long __pz_os_strftime(char *out, unsigned long n, const char *fmt, const struct tm *tm,
                               struct __pz_desc *od, struct __pz_desc *fd, struct __pz_desc *d) {
    __pz_string(fd, fmt);
    if (__pz_room(d, tm, 0) < sizeof *tm) __builtin_trap();
    if (tm->tm_zone) __pz_string(d->shadow ? d->shadow[__pz_zone_slot(d, tm)] : 0, tm->tm_zone);
    if (!n) return 0;
    __pz_output(od, out, n);
    // The destination might overlap the format or the zone string.
    char *buf = malloc(n);
    if (!buf) return 0;
    unsigned long len = strftime(buf, n, fmt, tm);
    if (len || !*fmt) __pz_commit(od, out, buf, len + 1);
    free(buf);
    return len;
}

// A native handler can interrupt the collector or a shadow store. It only
// records a number. Checked callbacks run with ordinary roots and dispatch.
static volatile int __pz_pending[65];
static void __pz_note(int sig) { __pz_pending[sig] = 1; }

static int __pz_install(int sig, int kind) {
    // Only defer notification signals. In particular, never return from a
    // synchronous fault to the instruction that caused it.
    if (kind == 2 && sig != 10 && sig != 12 && sig != 14 && sig != 17) {
        errno = 95;
        return -1;
    }
    __sighandler_t old = signal(sig, kind == 2 ? __pz_note : kind ? SIG_IGN : SIG_DFL);
    if (old == SIG_ERR) return -1;
    if (kind != 2) __pz_pending[sig] = 0;
    return old == SIG_DFL ? 0 : old == SIG_IGN ? 1 : 2;
}

static int __pz_take(void) {
    for (int i = 1; i <= 64; ++i) {
        if (!__pz_pending[i]) continue;
        __pz_pending[i] = 0;
        return i;
    }
    return 0;
}

static struct {
    __sighandler_t handlers[65];
    int busy;
} __pz_signals;

static void __pz_checked_deliver(void) {
    if (__pz_signals.busy) return;
    __pz_signals.busy = 1;
    int saved = errno, sig;
    while ((sig = __pz_take())) {
        __sighandler_t h = __pz_signals.handlers[sig];
        if (h != SIG_DFL && h != SIG_IGN) h(sig);
    }
    errno = saved;
    __pz_signals.busy = 0;
}

__sighandler_t __pz_checked_signal(int sig, __sighandler_t h) {
    __pz_checked_deliver();
    if (h == SIG_ERR) { errno = 22; return SIG_ERR; }
    int old = __pz_install(sig, h == SIG_DFL ? 0 : h == SIG_IGN ? 1 : 2);
    if (old < 0) return SIG_ERR;
    __sighandler_t prev = __pz_signals.handlers[sig];
    __pz_signals.handlers[sig] = h;
    return old == 0 ? SIG_DFL : old == 1 ? SIG_IGN : prev;
}

static int __pz_raise(int sig) { return raise(sig); }
static int __pz_kill(int pid, int sig) { return kill(pid, sig); }
static unsigned __pz_sleep(unsigned seconds) { return sleep(seconds); }

int sigprocmask(int, const sigset_t *, sigset_t *);
int sigsuspend(const sigset_t *);
int __pz_os_fork(void) {
    // Children inherit dispositions but start without pending signals.
    sigset_t mask, old;
    sigfillset(&mask);
    if (sigprocmask(0, &mask, &old)) return -1;
    int pid = fork();
    if (!pid) for (int i = 1; i <= 64; ++i) __pz_pending[i] = 0;
    sigprocmask(2, &old, 0);
    return pid;
}

static int __pz_pause(void) {
    // Block delivery between checking the flags and entering sigsuspend.
    sigset_t mask, old;
    sigfillset(&mask);
    if (sigprocmask(0, &mask, &old)) return -1;
    int i = 1;
    while (i <= 64 && !__pz_pending[i]) ++i;
    if (i > 64) sigsuspend(&old);
    sigprocmask(2, &old, 0);
    errno = 4;
    return -1;
}

int __pz_checked_pause(void) {
    int status = __pz_pause();
    __pz_checked_deliver();
    return status;
}

int __pz_checked_raise(int sig) {
    int status = __pz_raise(sig);
    __pz_checked_deliver();
    return status;
}

int __pz_checked_kill(int pid, int sig) {
    int status = __pz_kill(pid, sig);
    __pz_checked_deliver();
    return status;
}

unsigned __pz_checked_sleep(unsigned seconds) {
    __pz_checked_deliver();
    unsigned left = __pz_sleep(seconds);
    __pz_checked_deliver();
    return left;
}

int __pz_os_setvbuf(FILE *fp, char *buf, int mode, unsigned long size,
                    struct __pz_desc *fd, struct __pz_desc *bd) {
    if ((unsigned long)fp - 1 >= 256) __builtin_trap();
    // FTLC uses the size hint but never retains the caller's buffer.
    if (buf && size && mode == 0) __pz_output(bd, buf, size);
    return setvbuf(fp, buf, mode, size);
}

void __pz_os_setbuf(FILE *fp, char *buf, struct __pz_desc *fd, struct __pz_desc *bd) {
    __pz_os_setvbuf(fp, buf, buf ? 0 : 2, 8192, fd, bd);
}

FILE *__pz_os_tmpfile(struct __pz_desc **result) {
    *result = 0;
    return tmpfile();
}

FILE *__pz_os_fdopen(int fd, const char *mode, struct __pz_desc *md, struct __pz_desc **result) {
    __pz_string(md, mode);
    *result = 0;
    if (fd >= 256) { errno = 24; return 0; }
    return fdopen(fd, mode);
}

FILE *__pz_os_fopen(const char *path, const char *mode, struct __pz_desc *pd,
                    struct __pz_desc *md, struct __pz_desc **result) {
    __pz_string(pd, path);
    __pz_string(md, mode);
    *result = 0;
    FILE *fp = fopen(path, mode);
    // FTLC can also open write-only streams outside its stream table.
    if ((unsigned long)fp > 256) return __ftl_no_stream(fileno(fp));
    return fp;
}

FILE *__pz_os_freopen(const char *path, const char *mode, FILE *fp,
                      struct __pz_desc *pd, struct __pz_desc *md, struct __pz_desc *fd,
                      struct __pz_desc **result) {
    (void)fd;
    if (path) __pz_string(pd, path);
    __pz_string(md, mode);
    if ((unsigned long)fp - 1 >= 256) __builtin_trap();
    *result = 0;
    FILE *out = freopen(path, mode, fp);
    if ((unsigned long)out > 256) return __ftl_no_stream(fileno(out));
    return out;
}

double __pz_os_frexp(double x, int *exp, struct __pz_desc *d) {
    int e;
    __pz_output(d, exp, sizeof e);
    double r = frexp(x, &e);
    __pz_commit(d, exp, &e, sizeof e);
    return r;
}

int __pz_os_system(const char *cmd, struct __pz_desc *d) {
    if (cmd) __pz_string(d, cmd);
    return system(cmd);
}

char *__pz_os_tmpnam(char *buf, struct __pz_desc *d, struct __pz_desc **result) {
    char tmp[sizeof __pz_tmpnam_buf];
    if (buf) __pz_output(d, buf, sizeof tmp);
    *result = 0;
    if (!tmpnam(tmp)) return 0;
    unsigned long n = strlen(tmp) + 1;
    if (buf) {
        __pz_commit(d, buf, tmp, n);
        *result = d;
        return buf;
    }
    __pz_commit(&__pz_tmpnam_desc, __pz_tmpnam_buf, tmp, n);
    *result = &__pz_tmpnam_desc;
    return __pz_tmpnam_buf;
}

unsigned long __pz_file(void *p, unsigned long width, unsigned long count, FILE *fp,
                        struct __pz_desc *d, int input) {
    if (!width || !count) return 0;
    if (count > __pz_room(d, p, input) / width) __builtin_trap();
    if (!input) return fwrite(p, width, count, fp);
    // A partial last element changes bytes even though fread omits it
    // from the returned element count. Ask for bytes, then divide.
    unsigned long got = fread(p, 1, width * count, fp);
    __pz_clear(d, p, got);
    return got / width;
}

// Capture the output in FTLC's private string. No native formatter sees
// the destination, even for sprintf where the source has no size argument.
_Static_assert(sizeof(struct __ftl_fprint_save) == 32, "update the formatter slot in pizlo.cpp");
void __pz_begin(struct __ftl_fprint_save *save) { __ftl_fprint_open(save); }

int __pz_finish(struct __ftl_fprint_save *save, char *p, unsigned long n, struct __pz_desc *d) {
    __ftl_cap = save->cap;
    unsigned long len = __ftl_slen(&save->t);
    if (n) {
        unsigned long k = len < n ? len : n - 1;
        if (k >= __pz_room(d, p, 1)) __builtin_trap();
        memcpy(p, __ftl_sdata(&save->t), k);
        p[k] = 0;
        __pz_clear(d, p, k + 1);
    }
    __ftl_str_free(&save->t);
    return __ftl_fmt_count(len);
}

// These scalar routines go through the same IR pass as application code.
// They need no knowledge of descriptors and never read past a terminator.
unsigned long __pz_checked_strlen(const char *s) {
    unsigned long n = 0;
    while (s[n]) ++n;
    return n;
}

int __pz_checked_strcmp(const char *a, const char *b) {
    for (;;) {
        unsigned char x = *a++, y = *b++;
        if (!x || x != y) return x - y;
    }
}

int __pz_checked_strncmp(const char *a, const char *b, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) {
        unsigned char x = a[i], y = b[i];
        if (!x || x != y) return x - y;
    }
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

char *__pz_checked___xpg_basename(char *p) {
    if (!p || !*p) return (char *)".";
    unsigned long n = __pz_checked_strlen(p);
    while (n > 1 && p[n - 1] == '/') p[--n] = 0;
    char *s = __pz_checked_strrchr(p, '/');
    return s && s[1] ? s + 1 : p;
}

char *__pz_checked_dirname(char *p) {
    unsigned long n = p ? __pz_checked_strlen(p) : 0;
    while (n > 1 && p[n - 1] == '/') --n;
    while (n && p[n - 1] != '/') --n;
    if (!n) return (char *)".";
    while (n > 1 && p[n - 1] == '/') --n;
    p[n] = 0;
    return p;
}

int __pz_checked_strncasecmp(const char *a, const char *b, unsigned long n) {
    while (n--) {
        int x = tolower((unsigned char)*a++), y = tolower((unsigned char)*b++);
        if (!x || x != y) return x - y;
    }
    return 0;
}

int __pz_checked_strcasecmp(const char *a, const char *b) {
    return __pz_checked_strncasecmp(a, b, ~0UL);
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

int __pz_checked_fputs(const char *s, FILE *fp) {
    unsigned long n = __pz_checked_strlen(s);
    return fwrite(s, 1, n, fp) == n ? 1 : -1;
}

char *__pz_checked_fgets(char *p, int n, FILE *fp) {
    if (n <= 0) return 0;
    int i = 0;
    while (i < n - 1) {
        int c = fgetc(fp);
        if (c < 0) {
            if (!i || ferror(fp)) return 0;
            break;
        }
        p[i++] = (char)c;
        if (c == '\n') break;
    }
    p[i] = 0;
    return p;
}

// Both output parameters can belong to the caller or to different heap
// objects. Keep the old buffer reachable until realloc succeeds.
long __pz_checked_getdelim(char **line, unsigned long *capacity, int delim, FILE *fp) {
    char *buf = *line;
    unsigned long n = 0, size = buf ? *capacity : 0;
    for (;;) {
        if (size < n + 2) {
            if (size > 0x7fffffffffffffffUL / 2) return -1;
            size = size < 128 ? 128 : size * 2;
            buf = realloc(buf, size);
            if (!buf) return -1;
            *line = buf;
            *capacity = size;
        }
        int c = fgetc(fp);
        if (c < 0) {
            if (!n || ferror(fp)) return -1;
            break;
        }
        buf[n++] = (char)c;
        if (c == (unsigned char)delim) break;
    }
    buf[n] = 0;
    return (long)n;
}

long __pz_checked_getline(char **line, unsigned long *capacity, FILE *fp) {
    return __pz_checked_getdelim(line, capacity, '\n', fp);
}

void __pz_checked_format(const char *s) {
    if (!s) s = "(null)";
    __ftl_put_str(s, __pz_checked_strlen(s));
}

void __pz_checked_text(const char *s, int width, int flags, int prec) {
    if (!s) s = prec < 0 || prec >= 6 ? "(null)" : "";
    long n = __pz_checked_strnlen(s, prec < 0 ? ~0UL : (unsigned long)prec);
    if (!(flags & 1)) __ftl_pad(' ', width - n);
    __ftl_put_str(s, n);
    if (flags & 1) __ftl_pad(' ', width - n);
}

// FTLC packs variadic arguments in eight-byte slots. Read them here, where
// the pass checks the packet and recovers the shadow of each string pointer.
// Only scalar conversions go to the native formatter.
static int __pz_checked_decimal(const char **p) {
    long n = 0;
    while (**p >= '0' && **p <= '9') {
        n = 10 * n + *(*p)++ - '0';
        if (n > 0x7fffffff) abort();
    }
    return (int)n;
}

static void __pz_checked_render(const char *fmt, va_list ap) {
    while (*fmt) {
        if (*fmt != '%') { __ftl_put_char(*fmt++); continue; }
        ++fmt;
        if (*fmt == '%') { ++fmt; __ftl_put_char('%'); continue; }
        int flags = 0;
        for (;; ++fmt) {
            if (*fmt == '-') flags |= 1;
            else if (*fmt == '0') flags |= 2;
            else if (*fmt == '+') flags |= 4;
            else if (*fmt == ' ') flags |= 8;
            else if (*fmt == '#') flags |= 256;
            else break;
        }
        int width = *fmt == '*' ? (++fmt, va_arg(ap, int)) : __pz_checked_decimal(&fmt);
        if (width == -2147483647 - 1) abort();
        if (width < 0) { flags |= 1; width = -width; }
        int prec = -1;
        if (*fmt == '.') {
            ++fmt;
            prec = *fmt == '*' ? (++fmt, va_arg(ap, int)) : __pz_checked_decimal(&fmt);
            if (prec < 0) prec = -1;
        }
        int bytes = 4;
        if (*fmt == 'h') {
            ++fmt;
            bytes = *fmt == 'h' ? (++fmt, 1) : 2;
        } else if (*fmt == 'l' || *fmt == 'z' || *fmt == 't' || *fmt == 'j') {
            if (*fmt++ == 'l' && *fmt == 'l') ++fmt;
            bytes = 8;
        }
        int c = *fmt++;
        if (c == 's' && bytes == 4) __pz_checked_text(va_arg(ap, char *), width, flags, prec);
        else if (c == 'c' && bytes == 4) __ftl_put_fmt_char(va_arg(ap, int), width, flags);
        else if (c == 'p') __ftl_put_fmt_ptr((long)va_arg(ap, void *), width, flags);
        else if (c == 'd' || c == 'i') {
            long v = va_arg(ap, long);
            if (bytes == 1) v = (signed char)v;
            if (bytes == 2) v = (short)v;
            if (bytes == 4) v = (int)v;
            __ftl_put_fmt_int(v, width, flags, prec);
        } else if (c == 'u' || c == 'x' || c == 'X' || c == 'o') {
            unsigned long v = va_arg(ap, unsigned long);
            if (bytes == 1) v = (unsigned char)v;
            if (bytes == 2) v = (unsigned short)v;
            if (bytes == 4) v = (unsigned int)v;
            int radix = c == 'x' ? 32 : c == 'X' ? 96 : c == 'o' ? 128 : 0;
            __ftl_put_fmt_int((long)v, width, (flags & ~12) | 16 | radix, prec);
        } else if (c == 'a' || c == 'A') {
            __ftl_put_fmt_hexf(va_arg(ap, double), width, flags, prec, c == 'A');
        } else if (c && __pz_checked_strchr("fFeEgG", c)) {
            __ftl_put_fmt_f64(va_arg(ap, double), width, flags | (c < 'a' ? 64 : 0), prec, c | 32);
        } else abort();
    }
}

int __pz_checked_vfprintf(FILE *fp, const char *fmt, va_list ap) {
    struct __ftl_fprint_save save;
    __ftl_fprint_open(&save);
    __pz_checked_render(fmt, ap);
    return __ftl_fprint_close(&save, fp);
}

int __pz_checked_vprintf(const char *fmt, va_list ap) {
    return __pz_checked_vfprintf(stdout, fmt, ap);
}

int __pz_checked_vsnprintf(char *p, unsigned long n, const char *fmt, va_list ap) {
    struct __ftl_sink_save save;
    __ftl_sink_open(&save, p, n);
    __pz_checked_render(fmt, ap);
    return __ftl_sink_close(&save);
}

int __pz_checked_vsprintf(char *p, const char *fmt, va_list ap) {
    return __pz_checked_vsnprintf(p, ~0UL, fmt, ap);
}

// Look ahead only when the conversion needs another byte. In particular,
// scanning a character from a pipe must not wait for a second character.
struct __pz_input {
    FILE *fp;
    const char *s;
    int next;
};

static int __pz_checked_peek(struct __pz_input *in) {
    if (in->next == -2) {
        if (in->fp) in->next = fgetc(in->fp);
        else in->next = *in->s ? (unsigned char)*in->s++ : -1;
    }
    return in->next;
}

static int __pz_checked_scan(FILE *fp, const char *s, const char *fmt, va_list ap) {
    struct __pz_input in = {fp, s, -2};
    int assigned = 0;
    while (*fmt) {
        int c = (unsigned char)*fmt++;
        if (isspace(c)) {
            while (isspace(__pz_checked_peek(&in))) in.next = -2;
            continue;
        }
        if (c != '%' || *fmt == '%') {
            if (c == '%') ++fmt;
            if (__pz_checked_peek(&in) < 0) return assigned ? assigned : -1;
            if (in.next != c) break;
            in.next = -2;
            continue;
        }
        int skip = *fmt == '*';
        if (skip) ++fmt;
        int width = __pz_checked_decimal(&fmt);
        int wide = *fmt == 'l';
        if (wide) ++fmt;
        c = *fmt++;
        if (c != 'c') while (isspace(__pz_checked_peek(&in))) in.next = -2;
        if (__pz_checked_peek(&in) < 0) return assigned ? assigned : -1;
        if (!width) width = c == 'c' ? 1 : 0x7fffffff;
        if (!wide && (c == 's' || c == 'c')) {
            char *p = skip ? 0 : va_arg(ap, char *);
            int n = 0;
            while (n < width && __pz_checked_peek(&in) >= 0) {
                if (c == 's' && isspace(in.next)) break;
                if (!skip) p[n] = (char)in.next;
                ++n;
                in.next = -2;
            }
            if (!skip && c == 's') p[n] = 0;
        } else if (c == 'd' || c == 'u') {
            int neg = in.next == '-';
            if (neg || in.next == '+') { in.next = -2; --width; }
            if (!width || !isdigit(__pz_checked_peek(&in))) break;
            unsigned long v = 0;
            while (width-- && isdigit(__pz_checked_peek(&in))) {
                v = 10 * v + (in.next - '0');
                in.next = -2;
            }
            if (neg) v = 0UL - v;
            if (!skip) {
                if (wide && c == 'd') *va_arg(ap, long *) = (long)v;
                else if (wide) *va_arg(ap, unsigned long *) = v;
                else if (c == 'd') *va_arg(ap, int *) = (int)v;
                else *va_arg(ap, unsigned int *) = (unsigned int)v;
            }
        } else abort();
        if (!skip) ++assigned;
    }
    if (fp && in.next >= 0) ungetc(in.next, fp);
    return assigned;
}

int __pz_checked_vsscanf(const char *s, const char *fmt, va_list ap) {
    return __pz_checked_scan(0, s, fmt, ap);
}

int __pz_checked_vfscanf(FILE *fp, const char *fmt, va_list ap) {
    return __pz_checked_scan(fp, 0, fmt, ap);
}

int __pz_checked_vscanf(const char *fmt, va_list ap) {
    return __pz_checked_scan(stdin, 0, fmt, ap);
}
