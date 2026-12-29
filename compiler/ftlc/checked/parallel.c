// Run the same four independent integer kernels with one, two or four workers.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

struct job {
    unsigned data[4096];
    unsigned rounds, result;
};

static void *compute(void *arg) {
    struct job *j = arg;
    unsigned x = 1;
    for (unsigned i = 0; i < j->rounds; ++i) {
        unsigned k = x & 4095;
        x = (x ^ j->data[k]) * 1664525u + 1013904223u;
        j->data[k] = x >> 7;
    }
    j->result = x;
    return j;
}

int main(int argc, char **argv) {
    int workers = argc > 1 ? atoi(argv[1]) : 4;
    if (workers != 1 && workers != 2 && workers != 4) return 1;
    unsigned sum = 0;
    for (int start = 0; start < 4; start += workers) {
        pthread_t ids[4];
        struct job *jobs[4];
        for (int i = 0; i < workers; ++i) {
            jobs[i] = calloc(1, sizeof(struct job));
            jobs[i]->rounds = 16000000 + start + i;
            if (pthread_create(&ids[i], 0, compute, jobs[i])) return 2;
        }
        for (int i = 0; i < workers; ++i) {
            void *result;
            if (pthread_join(ids[i], &result) || result != jobs[i]) return 3;
            sum += jobs[i]->result;
            free(jobs[i]);
        }
    }
    fprintf(stdout, "%u\n", sum);
    return 0;
}
