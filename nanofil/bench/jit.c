/* jit.py starts a fresh Fil-C process for each first call. Each subsequent
 * call changes k so nanofil_load cannot reuse an earlier image. */
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "nanofil.h"

static uint64_t now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    /* Older nanofil.h lacks NANOFIL_SHARED_COMBINED (7). Let the linked
     * library refuse that command if it doesn't implement it. */
    int command = !strcmp(argv[1], "combined") ? 7 : NANOFIL_SHARED_ALLOCATED;
    int guard = !strcmp(argv[2], "guard");
    int warm = atoi(argv[3]);
    for (int i = 0; i <= warm; i++) {
        unsigned k = 1000u + i;
        char ir[512], *image;
        size_t size;
        /* The environment pointer selects the Fil-C ABI. The backend
         * rejects modules with only plain integer operations. */
        uint64_t start = now_ns();
        int len;
        if (guard)
            len = snprintf(ir, sizeof ir,
                "func(jit,export,w,[param(p,tmp(env)),param(w,tmp(x))],["
                "block(entry,[],[let(tmp(c),w,cmp(ult,w),[tmp(x),const(%u)])],branch(tmp(c),lo,hi)),"
                "block(lo,[],[let(tmp(a),w,add,[tmp(x),const(%u)])],ret(tmp(a))),"
                "block(hi,[],[let(tmp(b),w,sub,[tmp(x),const(%u)])],ret(tmp(b)))]).\n", k, k, k);
        else
            len = snprintf(ir, sizeof ir,
                "func(jit,export,w,[param(p,tmp(env)),param(w,tmp(x))],["
                "block(entry,[],[let(tmp(a),w,mul,[tmp(x),const(3)]),"
                "let(tmp(b),w,add,[tmp(a),const(%u)])],ret(tmp(b)))]).\n", k);
        if (len < 0 || (size_t)len >= sizeof ir) {
            fprintf(stderr, "failed to format IR\n");
            return 1;
        }
        uint64_t generated = now_ns();
        int status = nanofil_compile_ir(command, ir, len, &image, &size);
        uint64_t compiled = now_ns();
        if (status != NANOFIL_OK) {
            fprintf(stderr, "%s/%s command %d: %s\n%s", argv[1], argv[2], command,
                    image ? image : "out of memory", ir);
            return 1;
        }
        void *handle = nanofil_load(image, size);
        unsigned (*fn)(void *, unsigned) = handle ? dlsym(handle, "jit") : NULL;
        uint64_t loaded = now_ns();
        if (!fn) {
            const char *why = dlerror();
            fprintf(stderr, "load or lookup: %s\n", why ? why : strerror(errno));
            return 1;
        }
        free(image);
        unsigned inputs[] = {0, k - 1, k, k + 1, UINT32_MAX};
        for (size_t j = 0; j < sizeof inputs / sizeof *inputs; j++) {
            unsigned x = inputs[j];
            unsigned expected = guard ? (x < k ? x + k : x - k) : 3 * x + k;
            unsigned got = fn(NULL, x);
            if (got != expected) {
                fprintf(stderr, "%s/%s k=%u: jit(%u) returned %u, expected %u\n",
                        argv[1], argv[2], k, x, got, expected);
                return 1;
            }
        }
        dlclose(handle);
        printf("%lu %lu %lu\n", generated - start, compiled - generated, loaded - compiled);
    }
}
