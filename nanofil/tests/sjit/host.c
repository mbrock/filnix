/* Stand in for the SJIT VM at the shared library boundary. The generated
 * initializer calls back into this executable with the only references
 * the host has to the local kernels and their installation rows. */
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <nanofil.h>
#include <ruby/internal/sjit_direct.h>

#define DSO_ID "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
static const struct rb_sjit_nanofil_unit_desc_v1 *unit;

void rb_sjit_nanofil_init_unit(const struct rb_sjit_nanofil_unit_desc_v1 *u)
{
    assert(u && !unit);
    unit = u;
}

static void *checked(void *p, const char *name)
{
    if (!p) {
        const char *error = dlerror();
        fprintf(stderr, "%s: %s\n", name, error ? error : strerror(errno));
        exit(1);
    }
    return p;
}

typedef struct rb_sjit_direct_row_v1 row;

static rb_sjit_nf_fixnum_fn kernel(size_t index, unsigned argc, unsigned stack,
                                   unsigned length, const row *expected, size_t count)
{
    const struct rb_sjit_nanofil_method_desc_v1 *d = &unit->methods[index];
    assert(d->kind == RB_SJIT_NF_KIND_FIXNUM_DAG);
    assert(d->lead_num == argc && d->local_count == argc && d->stack_max == stack);
    assert(d->iseq_length == length && d->leave_pc == length);
    assert(d->aux0 == 0 && d->aux1 == 0);
    assert(d->start_count == 1 && d->starts && d->starts[0] == 0);
    assert(d->row_count == count && d->rows);
    for (size_t i = 0; i < count; i++) {
        assert(d->rows[i].pc == expected[i].pc);
        assert(d->rows[i].kind == expected[i].kind);
        assert(d->rows[i].arg == expected[i].arg);
    }
    rb_sjit_nf_fixnum_fn fn;
    memcpy(&fn, &d->kernel_fn, sizeof(fn));
    assert(fn);
    return fn;
}

static int64_t tag(int64_t x)
{
    return 2 * x + 1;
}

static void check(rb_sjit_nf_fixnum_fn fn, int64_t x, int64_t y, uint32_t kind, int64_t payload)
{
    int64_t args[] = {tag(x), tag(y)};
    int64_t out = 42;
    uint32_t result = 99;
    int ok = fn(args, &out, &result);
    assert(args[0] == tag(x) && args[1] == tag(y));
    if (kind) {
        assert(ok == 1 && result == kind && out == payload);
    } else {
        assert(ok == 0 && result == 99 && out == 42);
    }
}

int main(int argc, char **argv)
{
    assert(argc == 3);
    void *lib = checked(dlopen(argv[1], RTLD_NOW | RTLD_LOCAL), argv[1]);
    void *sym = checked(dlsym(lib, "nanofil_compile_ir"), "nanofil_compile_ir");
    __typeof__(nanofil_compile_ir) *compile;
    memcpy(&compile, &sym, sizeof(compile));
    __typeof__(nanofil_load) *load = checked(dlsym(lib, "nanofil_load"), "nanofil_load");

    char *image = NULL;
    size_t size = 0;
    _Static_assert(NANOFIL_SHARED_COMBINED == 7, "SJIT requests command 7");
    int rc = compile(NANOFIL_SHARED_COMBINED, argv[2], strlen(argv[2]), &image, &size);
    if (rc != NANOFIL_OK) {
        fprintf(stderr, "nanofil_compile_ir(7): status %d: %s\n", rc, image ? image : "out of memory");
        free(image);
        return 1;
    }
    assert(image && size >= 16 && !memcmp(image, "\177ELF", 4));
    void *handle = checked(load(image, size), "nanofil_load");
    free(image);
    void (*init)(void) = checked(dlsym(handle, "Init_sjit_" DSO_ID), "Init_sjit_" DSO_ID);
    assert(!unit);
    init();
    assert(unit && unit->dso_id && !strcmp(unit->dso_id, DSO_ID));
    assert(unit->methods && unit->method_count == 4);

    const row increment[] = {
        {0, RB_SJIT_OP_GETLOCAL_WC0, 3}, {2, RB_SJIT_OP_PUTOBJECT_INT1, 0},
        {3, RB_SJIT_OP_OPT_PLUS, 0}, {5, RB_SJIT_OP_LEAVE, 0},
    };
    const row odd[] = {
        {0, RB_SJIT_OP_GETLOCAL_WC0, 3}, {2, RB_SJIT_OP_OPT_ODD_P, 0}, {4, RB_SJIT_OP_LEAVE, 0},
    };
    const row difference[] = {
        {0, RB_SJIT_OP_GETLOCAL_WC0, 4}, {2, RB_SJIT_OP_GETLOCAL_WC0, 3},
        {4, RB_SJIT_OP_OPT_MINUS, 0}, {6, RB_SJIT_OP_LEAVE, 0},
    };
    rb_sjit_nf_fixnum_fn inc = kernel(0, 1, 2, 6, increment, 4);
    rb_sjit_nf_fixnum_fn parity = kernel(1, 1, 1, 5, odd, 3);
    rb_sjit_nf_fixnum_fn sub = kernel(2, 2, 2, 7, difference, 4);
    const int64_t max = INT64_MAX / 2;
    check(inc, -8, 0, RB_SJIT_NF_RET_FIXNUM, tag(-7));
    check(inc, max - 1, 0, RB_SJIT_NF_RET_FIXNUM, tag(max));
    check(inc, max, 0, 0, 0);
    check(parity, -3, 0, RB_SJIT_NF_RET_TRUE, 0);
    check(parity, 4, 0, RB_SJIT_NF_RET_FALSE, 0);
    check(sub, -7, 3, RB_SJIT_NF_RET_FIXNUM, tag(-10));
    check(sub, max, -1, 0, 0);

    const struct rb_sjit_nanofil_method_desc_v1 *d = &unit->methods[3];
    assert(d->kind == RB_SJIT_NF_KIND_RO_BYTE_LOOP && d->lead_num == 3);
    /* String, trip count and seed are arguments 0, 1 and 2. */
    assert(d->aux0 == 0x020100 && d->aux1 == 0);
    rb_sjit_nf_byte_loop_fn sum;
    memcpy(&sum, &d->kernel_fn, sizeof(sum));
    assert(sum);
    fprintf(stderr, "SJIT: %zu ELF bytes, four descriptors, returns and bailouts OK\n", size);

    /* End the allocation at the slice boundary so Fil-C catches overreads.
     * Return the entire buffer so Ruby can also detect writes. */
    int64_t args[3];
    while (fread(args, sizeof *args, 3, stdin) == 3) {
        int64_t base = args[0], end = args[1], seed = args[2];
        if (base < 0 || end < base) return 1;
        uint8_t *buf = malloc(end);
        if (end && (!buf || fread(buf, 1, end, stdin) != (size_t)end)) return 1;
        printf("%" PRId64 "\n", sum(buf, base, end, seed));
        if (end && fwrite(buf, 1, end, stdout) != (size_t)end) return 1;
        fflush(stdout);
        free(buf);
    }
    dlclose(handle);
    dlclose(lib);
    return ferror(stdin) != 0;
}
