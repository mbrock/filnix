#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

struct shared {
    pthread_mutex_t lock;
    int *last;
    int sum;
    atomic_int ready, count;
    _Atomic(int *) published;
    unsigned char lanes[8];
};
static int fault;
static int fds[2];
static atomic_int started;
static int *retained;
static pthread_key_t key;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static atomic_int initialized;

static atomic_int released;

// Put the value back once, so the destructor has to run a second time.
static void release(void *value) {
    int *p = value;
    __ftlc_collect();
    if (p[2] < 1 || p[2] > 4 || pthread_getspecific(key)) abort();
    if (!p[3]++) {
        if (pthread_setspecific(key, p)) abort();
    } else atomic_fetch_add(&released, 1);
}

static void init_key(void) {
    if (atomic_fetch_add(&initialized, 1) || pthread_key_create(&key, release)) abort();
}

static void check_key(void *p) {
    if (pthread_getspecific(key) != p) abort();
}

static void *retain(void *arg) {
    retained = *(int **)arg;
    if (*retained != 0) abort();
    return 0;
}

__attribute__((noinline)) static void publish_stack(void) {
    int x;
    int *p = memset(&x, 0, sizeof x);
    pthread_t t;
    if (pthread_create(&t, 0, retain, &p) || pthread_join(t, 0)) abort();
}

static void *scan(void *arg) {
    unsigned *p = arg;
    atomic_store(&started, 1);
    unsigned k = 0;
    do {
        k = ++p[k & 7];
    } while (k != 0);
    return p;
}

static void *send_byte(void *arg) {
    if (fault == 6) free(arg);
    __ftlc_collect();
    if (write(fds[1], "x", 1) != 1) abort();
    return 0;
}

static void *worker(void *arg) {
    struct shared *s = arg;
    int *p = malloc(4 * sizeof(int));
    if (pthread_once(&once, init_key) || pthread_getspecific(key) || pthread_setspecific(key, p)) abort();
    pthread_cleanup_push(check_key, p);
    int id = atomic_fetch_add(&s->ready, 1) + 1;
    errno = id;
    p[2] = id;
    if (fault == 2) p[4] = 1;
    if (fault == 3) { free(p); return p + 2; }
    if (fault == 4) return &errno;
    if (fault == 5) atomic_fetch_add((atomic_int *)(p + 4), 1);
    if (fault == 7) free(&errno);
    atomic_store_explicit(&s->published, p + 2, memory_order_release);
    while (atomic_load_explicit(&s->ready, memory_order_acquire) != 4) {}
    // Each worker owns two bytes, but all eight share one shadow word.
    int *live = p + 2;
    for (unsigned i = 0; i < 100000; ++i) {
        if (i == 50000u + id) break;
        ++s->lanes[2 * (id - 1) + (i & 1)];
    }
    if (*live != id) abort();
    for (int i = 0; i < 500; ++i) {
        if (pthread_mutex_lock(&s->lock)) abort();
        if (!i) __ftlc_collect();
        if (s->last && (*s->last < 1 || *s->last > 4)) abort();
        s->last = p + 2;
        s->sum += id;
        if (pthread_mutex_unlock(&s->lock)) abort();
        atomic_fetch_add_explicit(&s->count, 1, memory_order_relaxed);
    }
    int *q = atomic_load_explicit(&s->published, memory_order_acquire);
    if (*q < 1 || *q > 4 || errno != id) abort();
    pthread_cleanup_pop(1);
    return p + 2;
}

int main(int argc, char **argv) {
    fault = argc;
    if (fault == 9) {
        publish_stack();
        return *retained;
    }
    pthread_t sender;
    char *buf = malloc(16);
    if (pipe(fds) || pthread_create(&sender, 0, send_byte, buf)) abort();
    if (read(fds[0], buf, 1) != 1 || *buf != 'x' || pthread_join(sender, 0)) abort();
    close(fds[0]);
    close(fds[1]);
    free(buf);
    if (fault == 8) {
        unsigned *p = calloc(8, sizeof *p);
        if (pthread_create(&sender, 0, scan, p)) abort();
        while (!atomic_load(&started)) {}
        free(p);
        __ftlc_collect();
        pthread_join(sender, 0);
        abort();
    }
    errno = 77;
    for (int round = 0; round < 3; ++round) {
        struct shared *s = calloc(1, sizeof *s);
        pthread_t threads[4];
        if (pthread_mutex_init(&s->lock, 0)) abort();
        int n = fault == 1 ? 4 : 1;
        for (int i = 0; i < n; ++i)
            if (pthread_create(&threads[i], 0, worker, s)) abort();
        __ftlc_collect();
        int seen = 0;
        void *results[4];
        for (int i = 0; i < n; ++i) {
            if (pthread_join(threads[i], &results[i])) abort();
            __ftlc_collect();
            int *p = results[i];
            seen |= 1 << *p;
            unsigned char *lane = s->lanes + 2 * (*p - 1);
            if (lane[0] != (unsigned char)((50001 + *p) / 2) ||
                lane[1] != (unsigned char)((50000 + *p) / 2)) abort();
        }
        for (int i = 0; i < n; ++i) free((int *)results[i] - 2);
        if (seen != 30 || errno != 77 || s->sum != 5000 || atomic_load(&s->count) != 2000) abort();
        if (pthread_mutex_destroy(&s->lock)) abort();
        free(s);
    }
    if (atomic_load(&released) != 12 || pthread_getspecific(key) || pthread_key_delete(key)) abort();
    return 0;
}
