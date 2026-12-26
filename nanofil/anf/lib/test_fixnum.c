/* Build and call three fixnum fast paths in one process. With LIB set
 * to the directory containing libnanofil.so, run from this directory:
 *   "$FILCC" -O2 test_fixnum.c -L"$LIB" -lnanofil -Wl,-rpath,"$LIB" -o test_fixnum
 *   ./test_fixnum
 * The caller retains the original operands until the function returns
 * success. A zero return leaves *out untouched for the interpreter. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include "nanofil.h"
#include "nanofil_fixnum.h"

typedef int (*fast_path)(uint64_t lhs, uint64_t rhs, uint64_t *out);

static void emit(FILE *ir, const char *name, enum nanofil_fixnum_op op)
{
    fprintf(ir, "func(%s, export, w, [param(l, tmp(a)), param(l, tmp(b)), param(p, tmp(out))], [\n", name);
    if (nanofil_fixnum_block(ir, op, "entry", "result", "a", "b", "done", "slow") != 0) {
        fprintf(stderr, "cannot emit %s\n", name);
        exit(1);
    }
    fputs(",\nblock(done, [], [store(l, tmp(result), tmp(out))], ret(const(1))),\n"
          "block(slow, [], [], ret(const(0)))]).\n", ir);
}

static uint64_t tag(int64_t n)
{
    return ((uint64_t)n << 1) | 1;
}

static const int64_t limit = INT64_C(1) << 62;

static void check(fast_path fn, char op, int64_t x, int64_t y, __int128 exact)
{
    int fits = -limit <= exact && exact < limit;
    uint64_t out = 42; /* An even sentinel catches a stray tagged result or a zero store. */
    uint64_t expected = fits ? tag((int64_t)exact) : out;
    int ok = fn(tag(x), tag(y), &out);
    if (ok != fits || out != expected) {
        fprintf(stderr, "%" PRId64 " %c %" PRId64 ": got (%d, %#" PRIx64 "), expected (%d, %#" PRIx64 ")\n",
                x, op, y, ok, out, fits, expected);
        exit(1);
    }
}

int main(void)
{
    char *ir, *image;
    size_t length, size;
    FILE *stream = open_memstream(&ir, &length);
    if (!stream) {
        perror("open_memstream");
        return 1;
    }
    emit(stream, "fix_add", NANOFIL_FIXNUM_ADD);
    emit(stream, "fix_sub", NANOFIL_FIXNUM_SUB);
    emit(stream, "fix_mul", NANOFIL_FIXNUM_MUL);
    if (fclose(stream) != 0) {
        perror("fclose");
        return 1;
    }
    int status = nanofil_compile_ir(NANOFIL_SHARED_ALLOCATED, ir, length, &image, &size);
    free(ir);
    if (status != NANOFIL_OK) {
        fprintf(stderr, "nanofil_compile_ir: %s\n", image ? image : "out of memory");
        free(image);
        return 1;
    }
    void *handle = nanofil_load(image, size);
    if (!handle) {
        const char *why = dlerror();
        fprintf(stderr, "nanofil_load: %s\n", why ? why : strerror(errno));
        free(image);
        return 1;
    }
    free(image);
    fast_path add = (fast_path)dlsym(handle, "fix_add");
    fast_path sub = (fast_path)dlsym(handle, "fix_sub");
    fast_path mul = (fast_path)dlsym(handle, "fix_mul");
    if (!add || !sub || !mul) {
        fprintf(stderr, "missing fixnum fast path\n");
        return 1;
    }

    /* Test both orders. In particular, (-2^31)*2^31 fits, 2^31*2^31
     * does not, and 2^32*2^32 wraps all the way back to zero. */
    const int64_t k = INT64_C(1) << 31;
    const int64_t values[] = {
        -limit, -limit + 1, -limit / 2, -2 * k, -k, -3, -2, -1, 0, 1, 2, 3,
        k - 1, k, 2 * k, limit / 2 - 1, limit / 2, limit - 2, limit - 1,
    };
    size_t n = sizeof values / sizeof values[0];
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            int64_t x = values[i], y = values[j];
            check(add, '+', x, y, (__int128)x + y);
            check(sub, '-', x, y, (__int128)x - y);
            check(mul, '*', x, y, (__int128)x * y);
        }
    }
    dlclose(handle);
    printf("fixnum add, sub, mul: %zu calls agree with 128-bit arithmetic\n", 3 * n * n);
    return 0;
}
