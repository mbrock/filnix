/* Live Fil-C host test and benchmark for Stage 4 proof-certified SFI.
 *
 * Compiled with REAL filcc (Fil-C clang). Exercises:
 *   1. Exact byte-for-byte parity of backend-sfi.so on rx.ir and lvm.ir
 *      (compile + compile-allocated) running inside a Fil-C process.
 *   2. Concurrent FUGC stop-the-world / soft-handshake stress from a
 *      background Fil-C thread (zgc_request_fresh + zgc_wait + allocation
 *      churn) while the main thread executes inside the SFI island.
 *   3. Concurrent asynchronous SIGUSR1 delivery from a background Fil-C
 *      thread while the main thread executes inside the SFI island.
 *   4. Wall-clock median-of-5 benchmark inside the Fil-C process. */

#define _GNU_SOURCE
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdfil.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

extern int filc_sfi_backend_compile(const char *so_path,
                                    int command,
                                    const char *ir_buf, size_t ir_len,
                                    char **out_buf, size_t *out_len);

static char *read_file(const char *path, size_t *len_out)
{
    FILE *f = fopen(path, "rb");
    if (!f) {
        perror(path);
        exit(1);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1U);
    if (!buf) {
        fprintf(stderr, "oom reading %s\n", path);
        exit(1);
    }
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        perror("fread");
        exit(1);
    }
    buf[sz] = '\0';
    fclose(f);
    *len_out = (size_t)sz;
    return buf;
}

static void write_file(const char *path, const char *buf, size_t len)
{
    FILE *f = fopen(path, "wb");
    if (!f) {
        perror(path);
        exit(1);
    }
    if (len > 0 && fwrite(buf, 1, len, f) != len) {
        perror("fwrite");
        exit(1);
    }
    fclose(f);
}

static double now_sec(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int cmp_double(const void *a, const void *b)
{
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

/* Concurrent FUGC + signal stress state. */
static atomic_int stress_stop = 0;
static atomic_ulong fugc_cycles_done = 0;
static atomic_ulong signals_sent = 0;
static atomic_ulong signals_received = 0;
static pthread_t main_tid;

static void on_sigusr1(int sig)
{
    (void)sig;
    atomic_fetch_add(&signals_received, 1);
}

static void *fugc_hammer_thread(void *arg)
{
    (void)arg;
    while (!atomic_load(&stress_stop)) {
        /* Churn Fil-C heap objects so FUGC has real work to mark and sweep. */
        void *ptrs[64];
        for (int i = 0; i < 64; i++) {
            char *p = (char *)malloc(4096);
            if (p)
                p[0] = (char)i;
            ptrs[i] = p;
        }
        unsigned long long cyc = zgc_request_fresh();
        zgc_wait(cyc);
        atomic_fetch_add(&fugc_cycles_done, 1);
        for (int i = 0; i < 64; i++)
            free(ptrs[i]);
    }
    return NULL;
}

static void *signal_hammer_thread(void *arg)
{
    (void)arg;
    struct timespec ts = { 0, 2000000L }; /* 2 ms */
    while (!atomic_load(&stress_stop)) {
        pthread_kill(main_tid, SIGUSR1);
        atomic_fetch_add(&signals_sent, 1);
        nanosleep(&ts, NULL);
    }
    return NULL;
}

int main(int argc, char **argv)
{
    if (argc < 5) {
        fprintf(stderr, "usage: %s backend-sfi.so rx.ir lvm.ir out_dir [bad_mutant.so ...]\n", argv[0]);
        return 2;
    }
    const char *so_path = argv[1];
    const char *rx_path = argv[2];
    const char *lvm_path = argv[3];
    const char *out_dir = argv[4];

    size_t rx_len = 0, lvm_len = 0;
    char *rx_ir = read_file(rx_path, &rx_len);
    char *lvm_ir = read_file(lvm_path, &lvm_len);

    printf("Fil-C SFI Host running (zhasvalidcap(rx_ir)=%d, rx=%zu B, lvm=%zu B)\n",
           (int)zhasvalidcap(rx_ir), rx_len, lvm_len);
    fflush(stdout);

    for (int m = 5; m < argc; m++) {
        const char *bad_so_path = argv[m];
        const char *base = strrchr(bad_so_path, '/');
        base = base ? base + 1 : bad_so_path;
        char *bout = (char *)1;
        size_t blen = 999;
        double t0 = now_sec();
        int brc = filc_sfi_backend_compile(bad_so_path, 0, rx_ir, rx_len, &bout, &blen);
        double dt = now_sec() - t0;
        if (brc != -2 || bout != NULL || blen != 0) {
            fprintf(stderr, "FAIL bad_mutant %s: expected rc=-2/NULL/0, got rc=%d out=%p len=%zu\n",
                    bad_so_path, brc, (void *)bout, blen);
            return 1;
        }
        printf("  mutant %-26s: REJECTED before dlopen (rc=%d, out=NULL, len=0, %.3fs)\n",
               base, brc, dt);
        fflush(stdout);
    }

    /* 1. Parity runs inside Fil-C */
    const char *names[4] = { "rx_compile", "rx_alloc", "lvm_compile", "lvm_alloc" };
    const char *irs[4] = { rx_ir, rx_ir, lvm_ir, lvm_ir };
    size_t ilens[4] = { rx_len, rx_len, lvm_len, lvm_len };
    int cmds[4] = { 0, 2, 0, 2 };
    char *golden[4] = { NULL, NULL, NULL, NULL };
    size_t golden_len[4] = { 0, 0, 0, 0 };

    for (int i = 0; i < 4; i++) {
        char *out = NULL;
        size_t olen = 0;
        double t0 = now_sec();
        int rc = filc_sfi_backend_compile(so_path, cmds[i], irs[i], ilens[i], &out, &olen);
        double dt = now_sec() - t0;
        if (rc != 0 || !out || !zhasvalidcap(out)) {
            fprintf(stderr, "FAIL %s: rc=%d out=%p cap=%d\n",
                    names[i], rc, (void *)out, out ? (int)zhasvalidcap(out) : 0);
            return 1;
        }
        char path[512];
        snprintf(path, sizeof(path), "%s/%s.s", out_dir, names[i]);
        write_file(path, out, olen);
        golden[i] = out;
        golden_len[i] = olen;
        printf("  parity %-12s: rc=%d len=%zu B (%.3fs, validcap=%d)\n",
               names[i], rc, olen, dt, (int)zhasvalidcap(out));
        fflush(stdout);
    }

    /* 2. Concurrent FUGC + SIGUSR1 stress test while inside SFI island */
    main_tid = pthread_self();
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_sigusr1;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGUSR1, &sa, NULL) != 0) {
        perror("sigaction");
        return 1;
    }

    pthread_t gc_thr, sig_thr;
    if (pthread_create(&gc_thr, NULL, fugc_hammer_thread, NULL) != 0 ||
        pthread_create(&sig_thr, NULL, signal_hammer_thread, NULL) != 0) {
        perror("pthread_create");
        return 1;
    }

    for (int rep = 0; rep < 3; rep++) {
        for (int i = 0; i < 4; i++) {
            char *out = NULL;
            size_t olen = 0;
            int rc = filc_sfi_backend_compile(so_path, cmds[i], irs[i], ilens[i], &out, &olen);
            if (rc != 0 || olen != golden_len[i] || memcmp(out, golden[i], olen) != 0) {
                fprintf(stderr, "STRESS MISMATCH rep=%d %s: rc=%d olen=%zu expected=%zu\n",
                        rep, names[i], rc, olen, golden_len[i]);
                return 1;
            }
            free(out);
        }
    }

    atomic_store(&stress_stop, 1);
    pthread_join(gc_thr, NULL);
    pthread_join(sig_thr, NULL);

    unsigned long gcs = atomic_load(&fugc_cycles_done);
    unsigned long s_sent = atomic_load(&signals_sent);
    unsigned long s_recv = atomic_load(&signals_received);
    printf("  stress FUGC+SIGUSR1: 12 SFI compiles OK, %lu FUGC cycles completed concurrently, "
           "%lu SIGUSR1 sent / %lu delivered\n",
           gcs, s_sent, s_recv);
    fflush(stdout);
    if (gcs == 0 || s_recv == 0) {
        fprintf(stderr, "FAIL: expected >0 concurrent FUGC cycles and >0 signals delivered\n");
        return 1;
    }

    /* 3. Median-of-5 benchmark inside live Fil-C process (no background hammers) */
    for (int i = 0; i < 4; i++) {
        double ts[5];
        for (int k = 0; k < 5; k++) {
            char *out = NULL;
            size_t olen = 0;
            double t0 = now_sec();
            int rc = filc_sfi_backend_compile(so_path, cmds[i], irs[i], ilens[i], &out, &olen);
            ts[k] = now_sec() - t0;
            if (rc != 0 || olen != golden_len[i]) {
                fprintf(stderr, "BENCH FAIL %s k=%d\n", names[i], k);
                return 1;
            }
            free(out);
        }
        qsort(ts, 5, sizeof(double), cmp_double);
        printf("  bench  %-12s: median %.3fs (min %.3fs, max %.3fs)\n",
               names[i], ts[2], ts[0], ts[4]);
        fflush(stdout);
    }

    for (int i = 0; i < 4; i++)
        free(golden[i]);
    free(rx_ir);
    free(lvm_ir);
    printf("ALL FIL-C STAGE 4 TESTS PASSED!\n");
    return 0;
}
