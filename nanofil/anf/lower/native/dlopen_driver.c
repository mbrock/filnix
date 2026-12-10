/* Host runner that dlopen()s a certified SFI shared object produced by
 * `anf-lower --native-sfi-so` (verified by AnfSfiValid.sfi_valid,
 * assembled by Backend.Encode, and linked by Backend.Elf without
 * external as or ld), executes anf_main over the 32-bit arena, and
 * writes the resulting byte list to stdout. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include "../../anf_arena.h"

typedef uint32_t (*anf_main_fn)(uint32_t *arena, struct anf_state *st);

static uint32_t env_words(const char *name, uint32_t dflt)
{
    const char *s = getenv(name);
    return s ? (uint32_t)strtoul(s, NULL, 0) : dflt;
}

int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "usage: dlopen-sfi-run MODULE.so\n");
        return 2;
    }
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) {
        fprintf(stderr, "dlopen %s failed: %s\n", argv[1], dlerror());
        return 2;
    }
    anf_main_fn fn = (anf_main_fn)dlsym(h, "anf_main");
    if (!fn) {
        fprintf(stderr, "dlsym anf_main failed: %s\n", dlerror());
        return 2;
    }
    uint32_t *arena;
    struct anf_state *st;
    if (anf_arena_init(&arena, &st, env_words("ANF_SLAB", 1U << 28),
                       env_words("ANF_NURSERY", ANF_DEFAULT_NURSERY),
                       env_words("ANF_ROOTS", 1U << 24))) {
        fprintf(stderr, "anf: the arena was not made\n");
        return 2;
    }
    uint32_t v = fn(arena, st);
    while (!ANF_IS_IMM(v)) {
        uint32_t idx = ANF_IDX(v);
        if (ANF_HDR_ARITY(arena[idx]) != 2 || !ANF_IS_IMM(arena[idx + 1])) {
            fprintf(stderr, "anf: the value is not a list of bytes\n");
            return 3;
        }
        putchar((int)ANF_IMM_U31(arena[idx + 1]));
        v = arena[idx + 2];
    }
    fflush(stdout);
    dlclose(h);
    return 0;
}
