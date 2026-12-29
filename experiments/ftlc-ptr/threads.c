#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

struct shared {
    pthread_mutex_t lock;
    int *last;
    int sum;
    atomic_int ready, count;
    _Atomic(int *) published;
};
static int fault;
static int fds[2];

static void *send_byte(void *arg) {
    if (fault == 6) free(arg);
    __ftlc_collect();
    if (write(fds[1], "x", 1) != 1) abort();
    return 0;
}

static void *worker(void *arg) {
    struct shared *s = arg;
    int *p = malloc(4 * sizeof(int));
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
    return p + 2;
}

int main(int argc, char **argv) {
    fault = argc;
    pthread_t sender;
    char *buf = malloc(16);
    if (pipe(fds) || pthread_create(&sender, 0, send_byte, buf)) abort();
    if (read(fds[0], buf, 1) != 1 || *buf != 'x' || pthread_join(sender, 0)) abort();
    close(fds[0]);
    close(fds[1]);
    free(buf);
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
        }
        for (int i = 0; i < n; ++i) free((int *)results[i] - 2);
        if (seen != 30 || errno != 77 || s->sum != 5000 || atomic_load(&s->count) != 2000) abort();
        if (pthread_mutex_destroy(&s->lock)) abort();
        free(s);
    }
    return 0;
}
