// Workers share FTLC's libc. Mode 1 is a correct program and must finish.
// It hangs if a call that waits keeps FUGC or another worker from running.
// Modes 2 to 4 contain memory errors, and mode 5 misuses a stream.
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "waits.c:%d: %s\n", __LINE__, #x); _exit(1); } } while (0)

static atomic_int ready, stop;
static int bytes[2], input[2], sockets[2];
static pthread_mutex_t lock;
static pthread_cond_t cond;
static int turns, queued, taken;
static FILE *shared;
static atomic_int lines[4];
static char *path;
static char *victim;

static void run(void *(*fn)(void *), int n) {
    pthread_t t[4];
    atomic_store(&ready, 0);
    for (long i = 0; i < n; ++i) CHECK(!pthread_create(&t[i], 0, fn, (void *)i));
    for (int i = 0; i < n; ++i) CHECK(!pthread_join(t[i], 0));
}

// Each worker waits in a different kind of call.
static void *block(void *arg) {
    long id = (long)arg;
    char *buf = malloc(16);
    atomic_fetch_add(&ready, 1);
    if (id == 0) {
        struct timespec ts = {0, 100000000};
        CHECK(!sleep(1) && !usleep(1000) && !nanosleep(&ts, 0));
    } else if (id == 1) {
        CHECK(read(bytes[0], buf, 16) == 1 && *buf == 'x');
    } else if (id == 2) {
        CHECK(fgets(buf, 16, stdin) == buf && !strcmp(buf, "line\n"));
    } else if (id == 4) {
        CHECK(recv(sockets[0], buf, 16, 0) == 1 && *buf == 's');
    } else {
        CHECK(!pthread_mutex_lock(&lock));
        while (!turns) CHECK(!pthread_cond_wait(&cond, &lock));
        CHECK(!pthread_mutex_unlock(&lock));
    }
    free(buf);
    return 0;
}

static void blocked(void) {
    pthread_t t[5];
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, sockets));
    CHECK(!pipe(bytes) && !pipe(input) && dup2(input[0], 0) == 0);
    for (long i = 0; i < 5; ++i) CHECK(!pthread_create(&t[i], 0, block, (void *)i));
    while (atomic_load(&ready) < 5) {}
    usleep(100000); // let every worker reach its call
    for (int i = 0; i < 20; ++i) {
        char *p = malloc(100000);
        memset(p, i, 100000);
        __ftlc_collect();
        CHECK(p[99999] == i);
        free(p);
    }
    CHECK(write(bytes[1], "x", 1) == 1 && write(input[1], "line\n", 5) == 5);
    CHECK(send(sockets[1], "s", 1, 0) == 1);
    CHECK(!pthread_mutex_lock(&lock));
    turns = 1;
    CHECK(!pthread_cond_signal(&cond) && !pthread_mutex_unlock(&lock));
    for (int i = 0; i < 5; ++i) CHECK(!pthread_join(t[i], 0));
    CHECK(!close(sockets[0]) && !close(sockets[1]));
}

// Two producers and two consumers hand over one item at a time.
static void *hand_over(void *arg) {
    int producer = (long)arg & 1;
    for (int i = 0; i < 2000; ++i) {
        CHECK(!pthread_mutex_lock(&lock));
        while (queued != !producer) CHECK(!pthread_cond_wait(&cond, &lock));
        queued = producer;
        taken += !producer;
        CHECK(!pthread_cond_broadcast(&cond) && !pthread_mutex_unlock(&lock));
    }
    return 0;
}

static void conditions(void) {
    CHECK(pthread_cond_wait(&cond, &lock) == EPERM);
    struct timespec now, until;
    CHECK(!clock_gettime(CLOCK_REALTIME, &until));
    until.tv_nsec += 50000000;
    if (until.tv_nsec >= 1000000000) { until.tv_nsec -= 1000000000; ++until.tv_sec; }
    CHECK(!pthread_mutex_lock(&lock));
    CHECK(pthread_cond_timedwait(&cond, &lock, &until) == ETIMEDOUT);
    CHECK(!clock_gettime(CLOCK_REALTIME, &now));
    CHECK(now.tv_sec > until.tv_sec || (now.tv_sec == until.tv_sec && now.tv_nsec >= until.tv_nsec));
    CHECK(!pthread_mutex_unlock(&lock));
    run(hand_over, 4);
    CHECK(taken == 4000 && !queued);
}

static void *write_shared(void *arg) {
    for (int i = 0; i < 5000; ++i) {
        CHECK(fprintf(shared, "%ld %d %s\n", (long)arg, i, "abcdefghijklmnopqrstuvwxyz") > 0);
        if (i % 1000 == 0) CHECK(!fflush(i % 2000 ? shared : 0));
        if (i % 2500 == 0) __ftlc_collect();
    }
    return 0;
}

static void *read_shared(void *arg) {
    char *line = 0;
    size_t size = 0;
    while (getline(&line, &size, shared) > 0) {
        char *end;
        long id = strtol(line, &end, 10), i = strtol(end, &end, 10);
        CHECK(id >= 0 && id < 4 && i >= 0 && i < 5000 && !strcmp(end, " abcdefghijklmnopqrstuvwxyz\n"));
        atomic_fetch_add(&lines[id], 1);
    }
    free(line);
    return arg;
}

// Private streams reuse each other's descriptors, buffers and table entries.
static void *own_file(void *arg) {
    char name[32], text[64], big[3000];
    long id = (long)arg;
    snprintf(name, sizeof name, "own-%ld.tmp", id);
    for (int round = 0; round < 200; ++round) {
        FILE *f = fopen(name, "w+");
        CHECK(f);
        memset(big, 'a' + (int)id, sizeof big);
        CHECK(fprintf(f, "%ld:%d\n", id, round) > 0 && fwrite(big, 1, sizeof big, f) == sizeof big);
        rewind(f);
        CHECK(fgets(text, sizeof text, f) == text && atol(text) == id && atoi(strchr(text, ':') + 1) == round);
        long at = ftell(f);
        CHECK(fgetc(f) == 'a' + id && ungetc('!', f) == '!' && fgetc(f) == '!');
        CHECK(!fseek(f, at, SEEK_SET));
        memset(big, 0, sizeof big);
        CHECK(fread(big, 1, sizeof big, f) == sizeof big && big[0] == 'a' + id && big[2999] == 'a' + id);
        CHECK(fgetc(f) == EOF && feof(f) && !ferror(f) && !fclose(f));
    }
    CHECK(!unlink(name));
    return 0;
}

// These wrappers share tables of strings.
static void *lookup(void *arg) {
    for (int i = 0; i < 2000; ++i) {
        time_t t = 86400L * i;
        struct tm tm;
        struct stat st;
        char day[32], cwd[4096];
        CHECK(localtime_r(&t, &tm) && strftime(day, sizeof day, "%Y %Z", &tm) && !strncmp(day, "197", 3));
        CHECK(!strcmp(strerror(1 + i % 2), i % 2 ? "No such file or directory" : "Operation not permitted"));
        CHECK(!strcmp(getenv("PZ_WAITS"), "yes"));
        CHECK(getcwd(cwd, sizeof cwd) && !stat(cwd, &st) && S_ISDIR(st.st_mode));
        CHECK(rand() >= 0);
    }
    CHECK(system("exit 3") == 3 << 8);
    return arg;
}

static void *read_victim(void *arg) {
    atomic_store(&ready, 1);
    read(bytes[0], victim, 64);
    return arg;
}

// The terminator comes and goes while libc reads the string.
static void *open_path(void *arg) {
    if (arg) {
        while (!atomic_load(&stop)) {
            atomic_store_explicit((_Atomic char *)&path[7], 'x', memory_order_relaxed);
            atomic_store_explicit((_Atomic char *)&path[7], 0, memory_order_relaxed);
        }
        return 0;
    }
    for (int i = 0; i < 40000; ++i) {
        FILE *f = fopen(path, "r");
        if (f) fclose(f);
    }
    atomic_store(&stop, 1);
    return 0;
}

static void *use_closed(void *arg) {
    if (!arg) usleep(1000), fclose(shared);
    else for (int i = 0; i < 2000; ++i) fprintf(shared, "%d\n", i);
    return 0;
}

int main(int argc, char **argv) {
    pthread_t t;
    pthread_mutex_init(&lock, 0);
    pthread_cond_init(&cond, 0);
    switch (argc) {
    case 1:
        blocked();
        conditions();
        CHECK(shared = fopen("shared.tmp", "w"));
        run(write_shared, 4);
        CHECK(!fclose(shared) && (shared = fopen("shared.tmp", "r")));
        run(read_shared, 4);
        for (int i = 0; i < 4; ++i) CHECK(atomic_load(&lines[i]) == 5000);
        CHECK(!fclose(shared));
        run(own_file, 4);
        run(lookup, 4);
        return 0;
    case 2:
        // The kernel may still write to this object after free.
        victim = malloc(64);
        CHECK(!pipe(bytes) && !pthread_create(&t, 0, read_victim, 0));
        while (!atomic_load(&ready)) {}
        usleep(100000);
        free(victim);
        for (int i = 0; i < 3; ++i) __ftlc_collect();
        CHECK(write(bytes[1], "0123456789abcdef", 16) == 16);
        pthread_join(t, 0);
        return 0;
    case 3:
        path = malloc(8);
        memcpy(path, "missing", 8);
        run(open_path, 2);
        return 0;
    case 4: {
        size_t size = 0;
        char *line = 0;
        run(lookup, 1);
        return getline(&line, &size, (FILE *)1025);
    }
    default:
        for (int i = 0; i < 100; ++i) {
            CHECK(shared = fopen("shared.tmp", "w"));
            run(use_closed, 4);
        }
        return 0;
    }
}
