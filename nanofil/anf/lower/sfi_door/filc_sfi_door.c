/* Hardened Prototype Fil-C SFI Entry Door (Stage 4).
 *
 * Bridges a filcc-compiled Fil-C process into a proof-certified SFI
 * shared object (verified by AnfSfiValid.sfi_valid and linked by
 * Backend.Encode + Backend.Elf) while preserving GIMSO, FUGC, and
 * signal/cancellation invariants:
 *
 *   1. All incoming Fil-C pointers (so_path, ir_buf[0..ir_len),
 *      out_buf_ptr, out_len_ptr) are capability- and alignment-checked
 *      while ENTERED; input bytes are copied out before filc_exit.
 *   2. Thread cancellation is disabled across filc_exit..filc_enter.
 *   3. Module admission seals the .so into a read-only memfd (zero
 *      path TOCTOU), rejects any DT_INIT/DT_INIT_ARRAY/DT_PREINIT_ARRAY/
 *      DT_FINI/DT_FINI_ARRAY/DT_NEEDED/PT_TLS/PT_INTERP/W+X segments,
 *      requires PT_GNU_RELRO and non-exec PT_GNU_STACK, invokes the
 *      Rocq-extracted raw-ELF64 + x86-64 machine-code verifier
 *      (SFI_VERIFIER_PATH) with an empty environment directly on
 *      /proc/self/fd/<vfd>, binds the verified .bss/.rodata offsets via
 *      dladdr, and loads the sealed memfd via /proc/self/fd/<mfd>.
 *   4. Signals are blocked (pas_reasonably_fill_sigset) strictly around
 *      sfi_run_on_stack and restored back on the real Fil-C stack before
 *      filc_enter, so signal_pizlonator never runs on the SFI stack and
 *      deferred handlers never see a corrupted mask.
 *   5. sfi_run_on_stack is a standalone SysV x86-64 assembly function
 *      with proper %rbp frame and DWARF CFI that switches %rsp onto a
 *      dedicated 64 MiB mmap'd SFI stack (< 2^48, PROT_NONE guard pages
 *      at both ends), completely disjoint from the Fil-C stack.
 *   6. After filc_enter, gc_buf is allocated and immediately rooted via
 *      filc_ptr_create_with_object before filc_store_ptr, and out_len_ptr
 *      is re-checked with filc_check_write immediately before memcpy
 *      with zero intervening safepoints. */

#define _GNU_SOURCE
#include "pas_config.h"
#include "filc_runtime.h"
#include "filc_runtime_inlines.h"
#include "pas_utils.h"

#include <dlfcn.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef SFI_VERIFIER_PATH
#error "SFI_VERIFIER_PATH must be defined to the pinned anf-sfi-verify-elf binary"
#endif

struct sfi_verified_elf {
    uintptr_t bss_stack_off;
    uintptr_t bss_roots_off;
    uintptr_t rodata_pool_off;
    uint32_t pool_words;
};

#include "../../anf_arena.h"

/* Provided by sfi_anf_arena.c and ANF_SFI_HARDENED anf_prims.c. */
extern void sfi_rt_set_thread_context(uint32_t *arena, struct anf_state *st, uintptr_t stack_limit,
                                      uintptr_t bss_stack_slot, uintptr_t bss_roots_slot,
                                      const uint32_t *pool_ptr, uint32_t pool_words);
extern int sfi_arena_init(uint32_t **arena_out, struct anf_state **st_out,
                          uint32_t slab_words, uint32_t nursery_words, uint32_t root_cap);
extern int sfi_arena_rewind(uint32_t *arena, struct anf_state *st, uint32_t mark,
                            uint32_t madvise_threshold_words);
extern int sfi_arena_destroy(uint32_t *arena, struct anf_state *st);
extern const uint8_t *anf_str_bytes(const uint32_t *arena, uint32_t s, uint32_t *len);
extern void anf_minor_gc(uint32_t *arena, uint32_t *roots, struct anf_state *st);
extern uint32_t anf_alloc_words(uint32_t *arena, struct anf_state *st, uint32_t words);
extern void anf_root_push(struct anf_state *st, uint32_t w);
extern uint32_t anf_root_pop(struct anf_state *st);
extern uint32_t anf_bytes_from_buf(uint32_t *arena, struct anf_state *st,
                                   const uint8_t *buf, uint32_t len);
extern void anf_oom(void);

typedef uint32_t (*sfi_main_fn)(uint32_t *arena, struct anf_state *st);
typedef uint32_t (*sfi_apply2_fn)(uint32_t *arena, struct anf_state *st,
                                  uint32_t fid, uint32_t a, uint32_t b);

/* Dedicated 64 MiB SFI execution stack with 4 KiB PROT_NONE guards at
 * both ends, completely disjoint from the Fil-C thread stack. */
#define SFI_STACK_USABLE_BYTES (64ULL << 20)
#define SFI_STACK_GUARD_BYTES  4096ULL
#define SFI_STACK_HEADROOM     (1ULL << 20)
#define SFI_STACK_TOTAL_BYTES  (SFI_STACK_USABLE_BYTES + 2ULL * SFI_STACK_GUARD_BYTES)
#define SFI_MAX_ADDR_48        (1ULL << 48)
#define SFI_MAX_OUT_BYTES      (256ULL << 20)
#define SFI_MAX_SO_BYTES       (128ULL << 20)

struct sfi_stack_region {
    void *base;       /* start of bottom guard page */
    uintptr_t limit;  /* anf_stack_limit inside usable region */
    uintptr_t top;    /* 16-byte aligned top of usable region */
};

static int sfi_stack_alloc(struct sfi_stack_region *r)
{
    void *p = mmap(NULL, (size_t)SFI_STACK_TOTAL_BYTES, PROT_NONE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED)
        return -1;
    if ((uintptr_t)p == 0 || (uintptr_t)p + SFI_STACK_TOTAL_BYTES >= SFI_MAX_ADDR_48) {
        munmap(p, (size_t)SFI_STACK_TOTAL_BYTES);
        return -1;
    }
    if (mprotect((char *)p + SFI_STACK_GUARD_BYTES, (size_t)SFI_STACK_USABLE_BYTES,
                 PROT_READ | PROT_WRITE) != 0) {
        munmap(p, (size_t)SFI_STACK_TOTAL_BYTES);
        return -1;
    }
    r->base = p;
    r->limit = (uintptr_t)((char *)p + SFI_STACK_GUARD_BYTES + SFI_STACK_HEADROOM);
    r->top = ((uintptr_t)((char *)p + SFI_STACK_GUARD_BYTES + SFI_STACK_USABLE_BYTES)) & ~(uintptr_t)15ULL;
    return 0;
}

static void sfi_stack_free(struct sfi_stack_region *r)
{
    if (r->base) {
        munmap(r->base, (size_t)SFI_STACK_TOTAL_BYTES);
        memset(r, 0, sizeof(*r));
    }
}

/* Standalone SysV x86-64 stack-switch trampoline with proper %rbp frame
 * and DWARF CFI. Respects full SysV ABI clobbers (including XMM) and
 * guarantees 16-byte stack alignment prior to callq. */
typedef int (*sfi_trampoline_fn)(void *arg);
extern int sfi_run_on_stack(uintptr_t new_rsp_top, sfi_trampoline_fn fn, void *arg);

__asm__(
    ".text\n"
    ".p2align 4\n"
    ".type sfi_run_on_stack, @function\n"
    "sfi_run_on_stack:\n"
    ".cfi_startproc\n"
    "pushq %rbp\n"
    ".cfi_def_cfa_offset 16\n"
    ".cfi_offset %rbp, -16\n"
    "movq %rsp, %rbp\n"
    ".cfi_def_cfa_register %rbp\n"
    "movq %rdi, %rsp\n"
    "movq %rdx, %rdi\n"
    "callq *%rsi\n"
    "movq %rbp, %rsp\n"
    "popq %rbp\n"
    ".cfi_def_cfa %rsp, 8\n"
    "ret\n"
    ".cfi_endproc\n"
    ".size sfi_run_on_stack, .-sfi_run_on_stack\n"
);

/* Seal an ELF shared object into an immutable memfd (eliminating path
 * TOCTOU), run structural ELF header checks, and invoke the Rocq-extracted
 * raw-ELF64 + x86-64 machine-code verifier (SFI_VERIFIER_PATH) directly on
 * the sealed memfd before dlopen. On success, outputs the sealed memfd and
 * the verified .bss / .rodata virtual-address offsets. */
static int sfi_seal_and_check_elf(const char *path, int *memfd_out,
                                  struct sfi_verified_elf *verified_out)
{
    *memfd_out = -1;
    memset(verified_out, 0, sizeof(*verified_out));
    int src_fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (src_fd < 0)
        return -1;

    struct stat st;
    if (fstat(src_fd, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size < (off_t)sizeof(Elf64_Ehdr) ||
        (uint64_t)st.st_size > SFI_MAX_SO_BYTES) {
        close(src_fd);
        return -1;
    }
    size_t file_sz = (size_t)st.st_size;

    int mfd = memfd_create("filc-sfi-mod", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (mfd < 0) {
        close(src_fd);
        return -1;
    }

    char copy_buf[65536];
    size_t copied = 0;
    while (copied < file_sz) {
        size_t want = file_sz - copied;
        if (want > sizeof(copy_buf))
            want = sizeof(copy_buf);
        ssize_t r = read(src_fd, copy_buf, want);
        if (r <= 0) {
            close(src_fd);
            close(mfd);
            return -1;
        }
        size_t off = 0;
        while (off < (size_t)r) {
            ssize_t w = write(mfd, copy_buf + off, (size_t)r - off);
            if (w <= 0) {
                close(src_fd);
                close(mfd);
                return -1;
            }
            off += (size_t)w;
        }
        copied += (size_t)r;
    }
    close(src_fd);

    if (fcntl(mfd, F_ADD_SEALS,
              F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL) != 0) {
        close(mfd);
        return -1;
    }

    /* Map sealed image read-only for in-memory structural verification. */
    const uint8_t *img = (const uint8_t *)mmap(NULL, file_sz, PROT_READ, MAP_PRIVATE, mfd, 0);
    if (img == MAP_FAILED) {
        close(mfd);
        return -1;
    }

    int ok = 0;
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)img;
    if (memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0 ||
        eh->e_ident[EI_CLASS] != ELFCLASS64 ||
        eh->e_ident[EI_DATA] != ELFDATA2LSB ||
        eh->e_ident[EI_VERSION] != EV_CURRENT ||
        eh->e_version != EV_CURRENT ||
        eh->e_type != ET_DYN ||
        eh->e_machine != EM_X86_64 ||
        eh->e_phentsize != sizeof(Elf64_Phdr) ||
        eh->e_phnum == 0 || eh->e_phnum > 64 ||
        eh->e_phoff > file_sz ||
        (uint64_t)eh->e_phnum * sizeof(Elf64_Phdr) > file_sz - eh->e_phoff) {
        goto done;
    }

    const Elf64_Phdr *phdrs = (const Elf64_Phdr *)(img + eh->e_phoff);
    int has_relro = 0, has_nx_stack = 0;
    const Elf64_Phdr *dyn_ph = NULL;

    for (uint16_t i = 0; i < eh->e_phnum; i++) {
        const Elf64_Phdr *ph = &phdrs[i];
        if (ph->p_type == PT_TLS || ph->p_type == PT_INTERP)
            goto done;
        if (ph->p_type == PT_LOAD && (ph->p_flags & (PF_W | PF_X)) == (PF_W | PF_X))
            goto done;
        if (ph->p_type == PT_GNU_RELRO)
            has_relro = 1;
        if (ph->p_type == PT_GNU_STACK && (ph->p_flags & PF_X) == 0)
            has_nx_stack = 1;
        if (ph->p_type == PT_DYNAMIC)
            dyn_ph = ph;
    }
    if (!has_relro || !has_nx_stack)
        goto done;

    /* Reject constructors, destructors, DT_NEEDED, and search-path overrides. */
    if (dyn_ph) {
        if (dyn_ph->p_offset > file_sz || dyn_ph->p_filesz > file_sz - dyn_ph->p_offset ||
            (dyn_ph->p_filesz % sizeof(Elf64_Dyn)) != 0)
            goto done;
        size_t ndyn = (size_t)(dyn_ph->p_filesz / sizeof(Elf64_Dyn));
        const Elf64_Dyn *dyns = (const Elf64_Dyn *)(img + dyn_ph->p_offset);
        for (size_t i = 0; i < ndyn; i++) {
            Elf64_Sxword tag = dyns[i].d_tag;
            if (tag == DT_NULL)
                break;
            switch (tag) {
            case DT_INIT:
            case DT_INIT_ARRAY:
            case DT_PREINIT_ARRAY:
            case DT_FINI:
            case DT_FINI_ARRAY:
            case DT_NEEDED:
            case DT_RPATH:
            case DT_RUNPATH:
                goto done;
            default:
                break;
            }
        }
    }

    ok = 1;
done:
    munmap((void *)img, file_sz);
    if (!ok) {
        close(mfd);
        return -1;
    }

    /* Run the Rocq-extracted raw-ELF64 + x86-64 machine-code verifier over
     * the exact sealed memfd (zero path TOCTOU, isolated address space). */
    int vfd = dup(mfd); /* clears FD_CLOEXEC so child inherits only vfd */
    if (vfd < 0) {
        close(mfd);
        return -1;
    }
    int pfd[2];
    if (pipe2(pfd, O_CLOEXEC) != 0) {
        close(vfd);
        close(mfd);
        return -1;
    }
    char vfd_path[64];
    snprintf(vfd_path, sizeof(vfd_path), "/proc/self/fd/%d", vfd);
    char *vargv[3] = { (char *)SFI_VERIFIER_PATH, vfd_path, NULL };
    char *empty_envp[1] = { NULL };

    pid_t pid = fork();
    if (pid < 0) {
        close(vfd);
        close(pfd[0]);
        close(pfd[1]);
        close(mfd);
        return -1;
    }
    if (pid == 0) {
        /* Async-signal-safe child setup only before execve with empty env. */
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull >= 0) {
            dup2(devnull, STDIN_FILENO);
            if (devnull != STDIN_FILENO)
                close(devnull);
        } else {
            close(STDIN_FILENO);
        }
        if (dup2(pfd[1], STDOUT_FILENO) < 0)
            _exit(126);
        close(pfd[0]);
        close(pfd[1]);
        execve(SFI_VERIFIER_PATH, vargv, empty_envp);
        _exit(127);
    }

    close(vfd);
    close(pfd[1]);

    char line[512];
    size_t nread = 0;
    while (nread + 1U < sizeof(line)) {
        ssize_t r = read(pfd[0], line + nread, sizeof(line) - 1U - nread);
        if (r < 0) {
            if (errno == EINTR)
                continue;
            break;
        }
        if (r == 0)
            break;
        nread += (size_t)r;
    }
    line[nread] = '\0';
    close(pfd[0]);

    int wstatus = 0;
    while (waitpid(pid, &wstatus, 0) < 0) {
        if (errno != EINTR) {
            close(mfd);
            return -1;
        }
    }
    if (!WIFEXITED(wstatus) || WEXITSTATUS(wstatus) != 0) {
        close(mfd);
        return -1;
    }

    unsigned long long sl = 0, rl = 0, rp = 0;
    unsigned int pw = 0;
    if (sscanf(line, "OK stack_limit=0x%llx roots_limit=0x%llx rodata_pool=0x%llx pool_words=%u ",
               &sl, &rl, &rp, &pw) != 4 ||
        sl == 0 || rl != sl + 8ULL || (pw > 0 && rp == 0)) {
        close(mfd);
        return -1;
    }

    verified_out->bss_stack_off = (uintptr_t)sl;
    verified_out->bss_roots_off = (uintptr_t)rl;
    verified_out->rodata_pool_off = (uintptr_t)rp;
    verified_out->pool_words = (uint32_t)pw;
    *memfd_out = mfd;
    return 0;
}

/* Cached backend SFI instance (protected by door_lock). */
static pthread_mutex_t door_lock = PTHREAD_MUTEX_INITIALIZER;
static int door_ready = 0;
static char *door_so_path = NULL;
static void *door_dl = NULL;
static sfi_main_fn door_anf_main = NULL;
static sfi_apply2_fn door_anf_apply2 = NULL;
static uint32_t *door_arena = NULL;
static struct anf_state *door_st = NULL;
static uint32_t door_run_closure = 0;
static uint32_t door_mark = 0;
static struct sfi_stack_region door_stack;
static uintptr_t door_bss_stack_slot = 0;
static uintptr_t door_bss_roots_slot = 0;
static const uint32_t *door_pool_ptr = NULL;
static uint32_t door_pool_words = 0;

static void door_reset_locked(void)
{
    if (door_dl) {
        dlclose(door_dl);
        door_dl = NULL;
    }
    if (door_arena || door_st) {
        sfi_arena_destroy(door_arena, door_st);
        door_arena = NULL;
        door_st = NULL;
    }
    sfi_stack_free(&door_stack);
    free(door_so_path);
    door_so_path = NULL;
    door_anf_main = NULL;
    door_anf_apply2 = NULL;
    door_run_closure = 0;
    door_mark = 0;
    door_bss_stack_slot = 0;
    door_bss_roots_slot = 0;
    door_pool_ptr = NULL;
    door_pool_words = 0;
    door_ready = 0;
}

struct sfi_out_buf {
    char *data;
    size_t len;
    size_t cap;
    int failed;
};

static void sfi_buf_put(struct sfi_out_buf *o, const uint8_t *p, size_t n)
{
    if (o->failed)
        return;
    if (n > SFI_MAX_OUT_BYTES || o->len > SFI_MAX_OUT_BYTES - n) {
        o->failed = 1;
        return;
    }
    if (o->cap == 0 || o->cap - o->len < n + 1U) {
        size_t cap = o->cap ? o->cap : (1U << 16);
        size_t need = o->len + n + 1U;
        while (cap < need) {
            if (cap > SFI_MAX_OUT_BYTES / 2U) {
                cap = need;
                break;
            }
            cap *= 2U;
        }
        char *b = (char *)realloc(o->data, cap);
        if (!b) {
            o->failed = 1;
            return;
        }
        o->data = b;
        o->cap = cap;
    }
    if (n)
        memcpy(o->data + o->len, p, n);
    o->len += n;
    o->data[o->len] = '\0';
}

static uint32_t sfi_pair(uint32_t *arena, struct anf_state *st, uint32_t ord)
{
    uint32_t idx = anf_alloc_words(arena, st, 3U);
    uint32_t b = anf_root_pop(st), a = anf_root_pop(st);
    arena[idx] = ANF_HDR(2U, ANF_ST_SCAN, ord);
    arena[idx + 1U] = a;
    arena[idx + 2U] = b;
    return ANF_BOX(idx);
}

static uint32_t sfi_apply_clo(uint32_t clo, uint32_t arg)
{
    if (ANF_IS_IMM(clo))
        anf_oom();
    uint32_t idx = ANF_IDX(clo);
    if (idx + 3U > door_st->nursery_end)
        anf_oom();
    uint32_t hdr = door_arena[idx];
    if (ANF_HDR_ST(hdr) != ANF_ST_SCAN || ANF_HDR_ARITY(hdr) < 2U)
        anf_oom();
    return door_anf_apply2(door_arena, door_st, door_arena[idx + 1U], door_arena[idx + 2U], arg);
}

struct sfi_compile_args {
    int need_init;
    int command;
    const char *ir;
    size_t ir_len;
    struct sfi_out_buf out;
};

static int sfi_compile_trampoline(void *varg)
{
    struct sfi_compile_args *a = (struct sfi_compile_args *)varg;
    sfi_rt_set_thread_context(door_arena, door_st, door_stack.limit,
                              door_bss_stack_slot, door_bss_roots_slot,
                              door_pool_ptr, door_pool_words);

    if (a->need_init) {
        anf_root_push(door_st, door_anf_main(door_arena, door_st));
        anf_minor_gc(door_arena, anf_roots(door_st), door_st);
        door_run_closure = anf_root_pop(door_st);
        door_mark = door_st->major_idx;
    }

    if (sfi_arena_rewind(door_arena, door_st, door_mark, 1U << 22) != 0)
        return -1;

    /* Slice IR bytes into 1 MiB arena strings (last first, consed onto nil). */
    const size_t piece_bytes = 1U << 20;
    anf_root_push(door_st, ANF_IMM(0U));
    for (size_t end = a->ir_len; end > 0;) {
        size_t start = ((end - 1U) / piece_bytes) * piece_bytes;
        uint32_t s = anf_bytes_from_buf(door_arena, door_st,
                                        (const uint8_t *)a->ir + start,
                                        (uint32_t)(end - start));
        uint32_t l = anf_root_pop(door_st);
        anf_root_push(door_st, s);
        anf_root_push(door_st, l);
        anf_root_push(door_st, sfi_pair(door_arena, door_st, 0U));
        end = start;
    }
    uint32_t input = anf_root_pop(door_st);
    anf_root_push(door_st, ANF_IMM((uint32_t)a->command));
    anf_root_push(door_st, input);
    uint32_t out = sfi_apply_clo(door_run_closure, sfi_pair(door_arena, door_st, 0U));

    /* Drain Done (ord 0) / Chunk (ord 1) stream with bounds and cycle checks. */
    uint32_t chunk_steps = 0U;
    while (1) {
        if (a->out.failed || ++chunk_steps > door_st->nursery_end)
            return -1;
        if (ANF_IS_IMM(out))
            anf_oom();
        uint32_t oidx = ANF_IDX(out);
        if (oidx + 3U > door_st->nursery_end)
            anf_oom();
        uint32_t ohdr = door_arena[oidx];
        if (ANF_HDR_ST(ohdr) != ANF_ST_SCAN || ANF_HDR_ARITY(ohdr) < 2U)
            anf_oom();
        uint32_t ord = ANF_HDR_ORD(ohdr);
        if (ord == 0U)
            break;
        if (ord != 1U)
            anf_oom();
        uint32_t list_steps = 0U;
        for (uint32_t ps = door_arena[oidx + 1U]; !ANF_IS_IMM(ps);) {
            if (a->out.failed || ++list_steps > door_st->nursery_end)
                return -1;
            uint32_t pidx = ANF_IDX(ps);
            if (pidx + 3U > door_st->nursery_end)
                anf_oom();
            uint32_t phdr = door_arena[pidx];
            if (ANF_HDR_ST(phdr) != ANF_ST_SCAN || ANF_HDR_ARITY(phdr) < 2U)
                anf_oom();
            uint32_t len = 0;
            const uint8_t *b = anf_str_bytes(door_arena, door_arena[pidx + 1U], &len);
            sfi_buf_put(&a->out, b, len);
            ps = door_arena[pidx + 2U];
        }
        if (a->out.failed)
            return -1;
        out = sfi_apply_clo(door_arena[oidx + 2U], ANF_IMM(0U));
    }
    uint32_t oidx = ANF_IDX(out);
    uint32_t code_w = door_arena[oidx + 1U];
    if (!ANF_IS_IMM(code_w))
        anf_oom();
    uint32_t code = ANF_IMM_U31(code_w);
    if (code != 0U) {
        uint32_t len = 0;
        const uint8_t *b = anf_str_bytes(door_arena, door_arena[oidx + 2U], &len);
        a->out.len = 0;
        sfi_buf_put(&a->out, b, len);
    }
    sfi_buf_put(&a->out, NULL, 0);
    return a->out.failed ? -1 : (int)code;
}

/* Native Fil-C implementation of filc_sfi_backend_compile. */
static int filc_native_filc_sfi_backend_compile(
    filc_thread *my_thread,
    filc_ptr so_path_ptr,
    int command,
    filc_ptr ir_buf_ptr,
    size_t ir_len,
    filc_ptr out_buf_ptr,
    filc_ptr out_len_ptr)
{
    /* Phase 1 (ENTERED in Fil-C): capability- and alignment-check all
     * Fil-C pointers and copy input bytes out of Fil-C heap memory. */
    char *so_path_tmp = filc_check_and_get_tmp_str(my_thread, so_path_ptr);
    if (ir_len > 0)
        filc_check_read(ir_buf_ptr, ir_len);
    filc_check_native_access(out_buf_ptr, sizeof(void *), filc_write_access);
    filc_check_write(out_len_ptr, sizeof(size_t));

    if (command < 0 || command > 5 || ir_len > 0xFFFFFFFFULL)
        return -1;

    char *so_path_copy = strdup(so_path_tmp);
    char *ir_copy = (char *)malloc(ir_len ? ir_len : 1U);
    if (!so_path_copy || !ir_copy) {
        free(so_path_copy);
        free(ir_copy);
        return -1;
    }
    if (ir_len)
        memcpy(ir_copy, filc_ptr_ptr(ir_buf_ptr), ir_len);

    /* Phase 2: Disable POSIX thread cancellation and exit Fil-C so
     * FUGC runs freely while we wait on door_lock or run SFI code. */
    int old_cancel = PTHREAD_CANCEL_ENABLE;
    pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &old_cancel);
    filc_exit(my_thread);

    pthread_mutex_lock(&door_lock);

    int rc = 0;
    struct sfi_compile_args args;
    memset(&args, 0, sizeof(args));
    args.command = command;
    args.ir = ir_copy;
    args.ir_len = ir_len;

    if (!door_ready) {
        int mfd = -1;
        struct sfi_verified_elf verified;
        if (sfi_seal_and_check_elf(so_path_copy, &mfd, &verified) != 0) {
            rc = -2;
        } else if (sfi_stack_alloc(&door_stack) != 0) {
            close(mfd);
            rc = -3;
        } else if (sfi_arena_init(&door_arena, &door_st,
                                  1U << 28, ANF_DEFAULT_NURSERY, 1U << 24) != 0) {
            close(mfd);
            door_reset_locked();
            rc = -4;
        } else {
            char fd_path[64];
            snprintf(fd_path, sizeof(fd_path), "/proc/self/fd/%d", mfd);
            door_dl = dlopen(fd_path, RTLD_NOW | RTLD_LOCAL);
            close(mfd);
            if (!door_dl) {
                door_reset_locked();
                rc = -5;
            } else {
                door_anf_main = (sfi_main_fn)dlsym(door_dl, "anf_main");
                door_anf_apply2 = (sfi_apply2_fn)dlsym(door_dl, "anf_apply2");
                door_so_path = strdup(so_path_copy);
                Dl_info di;
                memset(&di, 0, sizeof(di));
                if (!door_anf_main || !door_anf_apply2 || !door_so_path ||
                    !dladdr((void *)door_anf_main, &di) || !di.dli_fbase) {
                    door_reset_locked();
                    rc = -6;
                } else {
                    uintptr_t fbase = (uintptr_t)di.dli_fbase;
                    if (fbase == 0 || fbase >= SFI_MAX_ADDR_48 ||
                        verified.bss_stack_off >= SFI_MAX_ADDR_48 - fbase ||
                        verified.bss_roots_off >= SFI_MAX_ADDR_48 - fbase ||
                        (verified.pool_words && verified.rodata_pool_off >= SFI_MAX_ADDR_48 - fbase)) {
                        door_reset_locked();
                        rc = -6;
                    } else {
                        door_bss_stack_slot = fbase + verified.bss_stack_off;
                        door_bss_roots_slot = fbase + verified.bss_roots_off;
                        door_pool_ptr = verified.pool_words
                            ? (const uint32_t *)(fbase + verified.rodata_pool_off)
                            : NULL;
                        door_pool_words = verified.pool_words;
                        args.need_init = 1;
                    }
                }
            }
        }
    } else if (strcmp(door_so_path, so_path_copy) != 0) {
        rc = -7;
    }

    if (rc == 0) {
        /* Block asynchronous signals strictly around the SFI stack switch
         * and restore them back on the real Fil-C stack before filc_enter. */
        sigset_t fullset, oldset;
        pas_reasonably_fill_sigset(&fullset);
        PAS_ASSERT(!pthread_sigmask(SIG_BLOCK, &fullset, &oldset));

        rc = sfi_run_on_stack(door_stack.top, sfi_compile_trampoline, &args);
        sfi_rt_set_thread_context(NULL, NULL, 0, 0, 0, NULL, 0);

        PAS_ASSERT(!pthread_sigmask(SIG_SETMASK, &oldset, NULL));

        if (args.need_init) {
            if (rc == 0)
                door_ready = 1;
            else
                door_reset_locked();
        }
    }

    pthread_mutex_unlock(&door_lock);

    /* Free native input copies before filc_enter (in case a deferred
     * signal handler runs on re-entry). */
    free(so_path_copy);
    free(ir_copy);

    /* Phase 3: Re-enter Fil-C with caller's original signal mask intact. */
    filc_enter(my_thread);
    pthread_setcancelstate(old_cancel, NULL);

    /* Phase 4 (ENTERED in Fil-C): allocate output on the Fil-C GC heap,
     * root it immediately in my_thread's native_frame before filc_store_ptr,
     * and re-check out_len_ptr immediately before writing. */
    if (rc >= 0 && !args.out.failed && args.out.len < SIZE_MAX) {
        size_t n = args.out.len;
        filc_object *obj = filc_allocate(my_thread, n + 1U);
        if (!obj) {
            free(args.out.data);
            return -1;
        }
        filc_ptr gc_buf = filc_ptr_create_with_object(my_thread, obj);
        if (n)
            memcpy(filc_ptr_ptr(gc_buf), args.out.data, n);
        ((char *)filc_ptr_ptr(gc_buf))[n] = '\0';
        free(args.out.data);
        args.out.data = NULL;
        filc_store_ptr(my_thread, out_buf_ptr, 0, gc_buf);
        filc_check_write(out_len_ptr, sizeof(size_t));
        memcpy(filc_ptr_ptr(out_len_ptr), &n, sizeof(n));
    } else {
        free(args.out.data);
        args.out.data = NULL;
        size_t zero = 0;
        filc_store_ptr(my_thread, out_buf_ptr, 0, filc_ptr_forge_null());
        filc_check_write(out_len_ptr, sizeof(size_t));
        memcpy(filc_ptr_ptr(out_len_ptr), &zero, sizeof(zero));
    }
    return rc;
}

/* Fil-C pizlonated forwarder thunk + function object (exact protocol of
 * generate_pizlonated_forwarders.rb). */
static pizlonated_return_value native_thunk_filc_sfi_backend_compile(
    filc_thread *my_thread, void *callee_lower, size_t argument_size)
{
    PAS_UNUSED_PARAM(callee_lower);
    FILC_DEFINE_FRAME("filc_sfi_backend_compile");
    filc_native_frame native_frame;
    filc_push_frame(my_thread, frame);
    filc_push_native_frame(my_thread, &native_frame);

    filc_cc_cursor args_cursor = filc_cc_cursor_create_begin(argument_size);
    filc_ptr arg0 = filc_cc_cursor_get_next_ptr(my_thread, &args_cursor);
    int arg1 = filc_cc_cursor_get_next_int(my_thread, &args_cursor);
    filc_ptr arg2 = filc_cc_cursor_get_next_ptr(my_thread, &args_cursor);
    size_t arg3 = filc_cc_cursor_get_next_size_t(my_thread, &args_cursor);
    filc_ptr arg4 = filc_cc_cursor_get_next_ptr(my_thread, &args_cursor);
    filc_ptr arg5 = filc_cc_cursor_get_next_ptr(my_thread, &args_cursor);

    int result = filc_native_filc_sfi_backend_compile(
        my_thread, arg0, arg1, arg2, arg3, arg4, arg5);

    filc_cc_sizer rets_sizer = filc_cc_sizer_create();
    filc_cc_sizer_add_int(&rets_sizer);
    filc_cc_cursor rets_cursor = filc_cc_sizer_get_cursor(my_thread, &rets_sizer);
    filc_cc_cursor_set_next_int(my_thread, &rets_cursor, result);

    filc_pop_native_frame(my_thread, &native_frame);
    filc_pop_frame(my_thread, frame);
    return pizlonated_return_value_create(false, filc_cc_sizer_total_size(&rets_sizer));
}

static const filc_function_object function_object_filc_sfi_backend_compile = {
    .object = {
        .upper = (void *)&function_object_filc_sfi_backend_compile.function,
        .aux = FILC_AUX_CREATE(
            FILC_OBJECT_FLAGS_CREATE(
                FILC_OBJECT_FLAG_GLOBAL | FILC_OBJECT_FLAG_READONLY,
                FILC_SPECIAL_TYPE_FUNCTION,
                0),
            (void *)&function_object_filc_sfi_backend_compile.function)
    },
    .function = {
        .fast_entrypoint = (void *)native_thunk_filc_sfi_backend_compile,
        .generic_entrypoint = native_thunk_filc_sfi_backend_compile,
        .signature = FILC_GENERIC_SIGNATURE
    }
};

filc_ptr pizlonated_filc_sfi_backend_compile(
    filc_thread *my_thread, const filc_origin *origin)
{
    PAS_UNUSED_PARAM(my_thread);
    PAS_UNUSED_PARAM(origin);
    return filc_ptr_create_with_object_and_ptr_and_manual_tracking(
        (filc_object *)&function_object_filc_sfi_backend_compile.object,
        (void *)&function_object_filc_sfi_backend_compile.function);
}
