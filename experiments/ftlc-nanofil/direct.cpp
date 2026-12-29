// FTLC's experimental x86-64 emitter for the staging Fil-C 0.687 ABI.
// It consumes FTLC instructions directly. No IR interchange or second compiler
// is involved. The ABI constants below follow the staging runtime headers.
#define FTLC_DIRECT
#include "filc.h"

namespace Ftl::IR::FilC {

// Use the generic entry in both directions for variadic and x87 calls.
// A null fast entry and signature zero send Clang's thunks here too.
bool packet_call(const Type* t) {
    return t->variadic || extended(t->base) || any_of(t->params, extended);
}

int packet_slot(int& bytes, bool x87) {
    if (x87) bytes = (bytes + 15) & ~15;
    int offset = bytes;
    bytes += x87 ? 16 : 8;
    if (bytes > 256) fatal("Fil-C: argument packet exceeds 256 bytes");
    return offset;
}

// Fast entries take the thread and callee first. The next four integer
// words and eight floating-point values have independent register banks.
// Negative locations denote XMM registers. Both banks spill in source order.
constexpr const char* regs[] = {"%rdx", "%rcx", "%r8", "%r9"};
struct Signature {
    String result, entry;
    u64 number = 0;
    int stack = 0, fixed = 0, scratch = 0;
    struct Location { int value, shadow; };
    Vec<Location> words;

    explicit Signature(const Function& f) {
        check_function(f);
        const Type* t = f.source->ty;
        result = abi(t->base);
        if (packet_call(t)) {
            entry = ".L" + f.name + ".generic";
            for (usize k = f.source->hidden; k < t->params.size(); ++k) {
                String kind = abi(t->params[k]);
                int offset = packet_slot(fixed, kind == "x");
                if (kind == "x") scratch = fixed;
                words.push_back({offset, kind == "p" ? offset : -1});
            }
            return;
        }
        // The fast symbol encodes 1 + return + 133 * arguments. Each
        // argument contributes one base-11 digit, even a two-word pointer.
        auto digit = [](const String& kind) {
            return kind == "p" ? 8 : kind == "d" ? 3 : kind == "s" ? 2 : kind == "void" ? 0 : 1;
        };
        number = 1 + digit(result);
        if (t->params.size() > 16) fatal("Fil-C: too many parameters in {}", f.name);
        u64 factor = 133;
        int gp = 0, xmm = 0, spill = 4;
        auto integer = [&]() { return gp < 4 ? gp++ : spill++; };
        for (const Type* param : t->params) {
            String kind = abi(param);
            int value = param->is_float() ? (xmm < 8 ? -1 - xmm++ : spill++) : integer();
            words.push_back({value, kind == "p" ? integer() : -1});
            number += factor * digit(kind);
            factor *= 11;
        }
        stack = (8 * (spill - 4) + 15) & ~15;
        entry = std::format("pizlonatedFI{}_{}", number, f.name);
    }
};

// FTLC includes its own libc in the module. Only C definitions from the
// input belong in this object. Give private data and literals local names.
struct Data {
    const Module& mod;
    const Program& prog;
    Vec<u8> literals;

    String getter(int global, int literal) {
        if (global < 0) {
            literals[literal] = 1;
            return ".Lstr." + std::to_string(literal);
        }
        const Var* v = prog.globals[global];
        const Global& g = mod.globals[global];
        // The host runtime uses small integer sentinels for standard streams.
        // Import the target's FILE pointers instead.
        bool stream = g.name == "stdin" || g.name == "stdout" || g.name == "stderr";
        if ((!v->filc_data && !stream) || g.tls || v->weak_undef || g.lazy_guard)
            fatal("Fil-C: unsupported global '{}'", g.name);
        if (v->filc_local) return ".Lglobal." + std::to_string(global);
        if (!valid_name(g.name)) fatal("Fil-C: invalid global name");
        return "pizlonated_" + g.name;
    }

    // The getter registers the object on first use. The runtime fills in
    // both the address and the shadow word of each pointer initializer.
    String object(const String& name, const Global& g, bool readonly) {
        u64 size = (u64(g.size) + 7) & ~u64(7);
        bool reloc = !g.relocs.empty();
        String tag = ".Ldata." + name;
        String out = readonly && !reloc ? ".section .data.rel.ro,\"aw\"\n" : ".data\n";
        out += std::format(".balign {}\n", max<u32>(16, g.align));
        if (g.align > 16) out += std::format(".zero {}\n", g.align - 16);
        int flags = 1 | (readonly ? 2 : 0) | (reloc ? 16 : 0);
        out += std::format("{0}: .quad {0}+16+{1}, {2}({3}<<48)\n", tag, size, reloc ? tag + ".aux+" : "", flags);
        if (!g.zero) for (u8 b : g.data) out += std::format(".byte {}\n", int(b));
        u64 pad = size - (g.zero ? 0 : g.data.size());
        if (pad) out += std::format(".zero {}\n", pad);
        out += std::format(".bss\n.p2align 4\n{}.cache: .zero 16\n", tag);
        if (reloc) {
            out += std::format("{0}.aux: .zero {1}\n.section .data.rel.ro,\"aw\"\n.p2align 4\n{0}.relocs:\n", tag, size);
            String nodes;
            for (const auto& r : g.relocs) {
                if (r.offset % 8 || u64(r.offset) + 8 > g.size) fatal("Fil-C: invalid pointer initializer in {}", name);
                String target = getter(r.global_index, r.string_index);
                if (r.addend) {
                    String node = tag + ".add" + std::to_string(r.offset);
                    nodes += std::format("{}: .quad 0,{},{}\n", node, target, r.addend);
                    target = node;
                }
                out += std::format(".quad {},{},{}\n", r.offset, int(r.addend != 0), target);
            }
            out += nodes;
        }
        if (name[0] != '.') out += ".globl " + name + "\n";
        out += std::format(".text\n.type {0}, @function\n{0}:\nmovq {1}.cache(%rip), %rax\nmovq {1}.cache+8(%rip), %rdx\n"
                           "testq %rax, %rax\njz 1f\ntestq %rdx, %rdx\njz 1f\nret\n1:\npushq %rbx\nmovq %rdi, %rbx\n"
                           "leaq {1}.cache(%rip), %rdx\nleaq {1}(%rip), %rcx\ncall filc_global_initialization_start@PLT\n"
                           "testb $1, %al\njz 2f\n", name, tag);
        if (reloc) out += std::format("movq %rbx, %rdi\nleaq {0}(%rip), %rsi\nleaq {0}.relocs(%rip), %rdx\n"
                                      "movl ${1}, %ecx\ncall filc_execute_constant_relocations@PLT\n", tag, g.relocs.size());
        return out + std::format("movq %rbx, %rdi\ncall filc_global_initialization_end@PLT\n2:\npopq %rbx\n"
                                 "leaq {}+16(%rip), %rax\nmovq %rax, %rdx\nret\n", tag);
    }

    String definitions() {
        if (!prog.section_vars.empty() || !prog.global_aliases.empty()) fatal("Fil-C: unsupported sections or aliases");
        String out;
        for (usize k = 0; k < prog.globals.size(); ++k) {
            const Var* v = prog.globals[k];
            if (!v->filc_data || v->undefined) continue;
            // FTLC's image flag alone misses tentative const definitions.
            const Global& g = mod.globals[k];
            out += object(getter(k, -1), g, g.readonly || v->is_const);
        }
        for (usize k = 0; k < literals.size(); ++k) if (literals[k]) {
            Global g;
            g.zero = false;
            for (u8 b : mod.strings[k]) g.data.push_back(b);
            g.size = g.data.size() + 1;
            out += object(getter(-1, k), g, true);
        }
        return out;
    }
};

struct Emitter {
    const Function& f;
    const Signature sig;
    const String label;
    Data& data;
    String out;
    const Inst* destination = nullptr;
    int checks = 0;
    int sites = 0, next_site = 0;

    // Each instruction has an ordinary word and a zero-initialized root.
    // Only capability lowers go into roots. Above the words we save incoming
    // x87 values, one scratch word at -16 and the thread at -8.
    String word(const Inst* i) const {
        if (i->op == Op::Const) return "$" + std::to_string(i->imm);
        return std::format("{}(%rbp)", -24 - sig.scratch - 8 * i->id);
    }
    String root(const Inst* i) const {
        return std::format("{}(%rbp)", 8 * i->id - 16 - sig.scratch - 16 * (f.next_id + sites));
    }
    String lower(const Inst* i) const {
        // Integer sentinels such as SIG_IGN carry no capability.
        if (i->op == Op::Const) return "$0";
        if (!pointer(f, i)) fatal("Fil-C: expected a pointer in {}", f.name);
        return root(i);
    }

    void check_access(const Inst* a, int size, bool store, int alignment = 1) {
        String fail = label + "fail" + std::to_string(checks++);
        // Check the whole access without adding the width to an untrusted address.
        out += std::format("movq {}, %rax\nmovq {}, %rcx\n", word(a), lower(a));
        out += std::format("testq %rcx, %rcx\njz {0}\ncmpq %rcx, %rax\njb {0}\n"
                           "movq -16(%rcx), %rdx\nsubq ${1}, %rdx\njb {0}\ncmpq %rdx, %rax\nja {0}\n", fail, size);
        if (store) out += "testb $6, -2(%rcx)\njnz " + fail + "\n";
        if (alignment == 8) out += "testb $7, %al\njnz " + fail + "\n";
        out += std::format(".pushsection .text.unlikely,\"ax\"\n{0}:\nmovq %rax, %rdi\nmovq %rcx, %rsi\n"
                           "leaq {0}.site(%rip), %rdx\ncall filc_optimized_access_check_fail@PLT\nud2\n.popsection\n"
                           ".pushsection .data.rel.ro,\"aw\"\n.p2align 4\n{0}.site:\n.long {1}\n.byte {2},0,{3},0\n"
                           ".quad {4}origin,{4}origin,0\n.popsection\n",
                           fail, size, alignment, int(store), label);
    }

    void access(const Inst* i) {
        const Inst* a = i->ops[0];
        bool store = i->op == Op::Store;
        int size = ty_size(i->mem);
        if ((i->mem < Ty::I8 || i->mem > Ty::F64) && i->mem != Ty::F32) fatal("Fil-C: unsupported memory width");
        check_access(a, size, store, i->pointer_mem ? 8 : 1);
        if (!i->pointer_mem) {
            // FTLC evaluates float expressions as doubles between roundings.
            if (i->mem == Ty::F32 && (store ? i->ops[1]->ty : i->ty) == Ty::F64) {
                if (store) out += std::format("cvtsd2ss {}, %xmm0\nmovss %xmm0, (%rax)\n", word(i->ops[1]));
                else out += "cvtss2sd (%rax), %xmm0\nmovq %xmm0, %rax\n";
                return;
            }
            if (store) {
                out += std::format("movq {}, %rdx\n", word(i->ops[1]));
                if (size == 1) out += "movb %dl, (%rax)\n";
                else if (size == 2) out += "movw %dx, (%rax)\n";
                else out += size == 4 ? "movl %edx, (%rax)\n" : "movq %rdx, (%rax)\n";
            } else if (size == 1) out += i->mem_signed ? "movsbl (%rax), %eax\n" : "movzbl (%rax), %eax\n";
            else if (size == 2) out += i->mem_signed ? "movswl (%rax), %eax\n" : "movzwl (%rax), %eax\n";
            else out += size == 4 ? "movl (%rax), %eax\n" : "movq (%rax), %rax\n";
            return;
        }
        if (store) return store_pointer(a, word(i->ops[1]), lower(i->ops[1]));
        // A tagged auxiliary entry holds an atomic box rather than a lower.
        out += "movabsq $0xffffffffffff, %rdx\nandq -8(%rcx), %rdx\n"
               "jz 1f\nmovq %rax, %rsi\nsubq %rcx, %rsi\nmovq (%rdx,%rsi), %rdx\n"
               "testb $1, %dl\njz 1f\nmovq 7(%rdx), %rdx\n1:\nmovq (%rax), %rax\nmovq %rdx, %rcx\n";
    }

    void store_pointer(const Inst* a, const String& value, const String& shadow) {
        // Keep the stored lower rooted across the two runtime calls. Reload
        // the destination and both halves of the value before publishing it.
        out += "movabsq $0xffffffffffff, %rdx\nandq -8(%rcx), %rdx\n"
               "jnz 1f\nmovq -8(%rbp), %rdi\nleaq -16(%rcx), %rsi\n"
               "call filc_object_ensure_aux_ptr_outline@PLT\nmovq %rax, %rdx\n1:\nmovq %rdx, -16(%rbp)\n";
        out += std::format("movq {}, %rsi\ntestq %rsi, %rsi\njz 2f\n", shadow);
        out += "movq filc_current_marking_state@GOTPCREL(%rip), %rax\ncmpl $0, (%rax)\nje 2f\n"
               "movq -8(%rbp), %rdi\ncall filc_store_barrier_for_lower_slow@PLT\n2:\n";
        out += std::format("movq {}, %rax\nmovq {}, %rcx\nmovq -16(%rbp), %rdx\n"
                           "subq %rcx, %rdx\nmovq {}, %rsi\nmovq {}, %rdi\n"
                           "movq %rsi, (%rdx,%rax)\nmovq %rdi, (%rax)\n", word(a), lower(a), shadow, value);
    }

    // Fil-C restores the lowers on longjmp, but the native stack retains
    // later stores. Snapshot only the corresponding temporary words, never
    // the contents of C locals, which live in separately allocated objects.
    void save_jump(const Inst* i) {
        int snapshot = 16 + 8 * (f.next_id + next_site++);
        String slot = std::format("{}(%rsp)", snapshot + 8 * sites);
        int first = -16 - sig.scratch - 8 * f.next_id;
        out += std::format("leaq {}(%rbp), %rsi\nmovq {}(%rsp), %rdi\nmovl ${}, %ecx\nrep movsq\n",
                           first, snapshot, f.next_id);
        // glibc's setjmp macro uses _setjmp (kind 1) without a signal mask.
        out += std::format("movq -8(%rbp), %rdi\nleaq {}, %rsi\nmovl $1, %edx\nxorl %ecx, %ecx\n"
                           "call filc_jmp_buf_recreate@PLT\n", slot);
        check_access(i->ops[0], 8, true, 8);
        store_pointer(i->ops[0], slot, slot);
        // The native call must return into this frame. Preserve its full
        // integer result and restore the words before any further safepoint.
        out += std::format("movq {}, %rdi\ncall _setjmp@PLT\ntestl %eax, %eax\njz 1f\n"
                           "movq {}(%rsp), %rsi\nleaq {}(%rbp), %rdi\nmovl ${}, %ecx\nrep movsq\n1:\n",
                           slot, snapshot, first, f.next_id);
    }

    void argument(int n, const String& src) {
        if (n < 0) out += std::format("movq {}, %xmm{}\n", src, -1-n);
        else if (n < 4) out += std::format("movq {}, {}\n", src, regs[n]);
        else out += std::format("movq {}, %rax\nmovq %rax, {}(%rsp)\n", src, 8*(n-4));
    }

    void store_extended(const Inst* dst) {
        check_access(dst, 16, true, 8);
        out += "movq $0, 8(%rax)\nfstpt (%rax)\n";
    }

    // Replace FTLC's private soft-float calls with checked x87 operations.
    // Every path consumes its entire x87 stack before the next instruction.
    void arithmetic(const Inst* i, StringView op) {
        auto load = [&](int k) {
            check_access(i->ops[k], 10, false, 8);
            out += "fldt (%rax)\n";
        };
        if (op == "bits") {
            check_access(i->ops[0], 16, true, 8);
            out += std::format("movq {}, %rdx\nmovq %rdx, (%rax)\nmovq {}, %rdx\nmovq %rdx, 8(%rax)\n",
                               word(i->ops[1]), word(i->ops[2]));
            return;
        }
        if (op == "cmp" || op == "cmps") {
            load(1);
            load(0);
            out += "xorl %eax, %eax\nxorl %ecx, %ecx\nxorl %edx, %edx\n";
            out += op == "cmp" ? "fucomip\n" : "fcomip\n";
            // FTLC uses 0 for equal, 1 for greater, 2 for less and 6 for unordered.
            out += "fstp %st(0)\nseta %al\nsetb %cl\nsetp %dl\nleal (%rax,%rcx,2), %eax\nleal (%rax,%rdx,4), %eax\n";
            return;
        }
        if (op == "to_f64" || op == "to_f32" || op == "to_i64" || op == "to_u64") {
            load(0);
            if (op == "to_f64") out += "fstpl -16(%rbp)\nmovq -16(%rbp), %rax\n";
            else if (op == "to_f32") out += "fstps -16(%rbp)\nmovl -16(%rbp), %eax\n";
            else if (op == "to_i64") out += "fisttpq -16(%rbp)\nmovq -16(%rbp), %rax\n";
            else {
                // Subtract 2^63 only in the upper half, before truncating.
                out += "movl $0x5f000000, -16(%rbp)\nflds -16(%rbp)\nfxch\nfucomi\njb 1f\n"
                       "fsubp\nfisttpq -16(%rbp)\nmovq -16(%rbp), %rax\nbtsq $63, %rax\njmp 2f\n"
                       "1:\nfstp %st(1)\nfisttpq -16(%rbp)\nmovq -16(%rbp), %rax\n2:\n";
            }
            return;
        }
        if (op == "from_f64" || op == "from_i64" || op == "from_u64") {
            out += std::format("movq {}, %rax\nmovq %rax, -16(%rbp)\n", word(i->ops[1]));
            out += op == "from_f64" ? "fldl -16(%rbp)\n" : "fildq -16(%rbp)\n";
            if (op == "from_u64")
                out += "testq %rax, %rax\njns 1f\nmovl $0x5f800000, -16(%rbp)\nfadds -16(%rbp)\n1:\n";
        } else if (op == "neg") {
            load(1);
            out += "fchs\n";
        } else if (op == "add" || op == "sub" || op == "mul" || op == "div") {
            load(2);
            load(1);
            out += std::format("f{}p\n", op);
        } else fatal("Fil-C: unsupported long double operation {}", op);
        store_extended(i->ops[0]);
    }

    void next_argument(const Inst* i) {
        String kind = abi(i->callee->source->ty->base);
        auto list = i->ops[kind == "x" ? 1 : 0];
        int size = kind == "x" ? 16 : kind == "w" ? 4 : 8;
        out += std::format("movq {}, %rdi\nmovq {}, %rsi\nmovl ${}, %edx\nmovl %edx, %ecx\n"
                           "call filc_get_next_ptr_bytes_for_va_arg@PLT\n", word(list), lower(list), size);
        // The second return register addresses a shadow slot. Resolve it
        // before a safepoint can invalidate either address.
        if (kind == "p")
            out += "xorl %ecx, %ecx\ntestq %rdx, %rdx\njz 1f\nmovq (%rdx), %rcx\ntestb $1, %cl\n"
                   "jz 1f\nmovq 7(%rcx), %rcx\n1:\n";
        if (kind == "x") {
            out += "fldt (%rax)\n";
            store_extended(i->ops[0]);
        } else out += size == 4 ? "movl (%rax), %eax\n" : "movq (%rax), %rax\n";
    }

    void export_extended(const Inst* src, int offset) {
        check_access(src, 10, false, 8);
        out += std::format("fldt (%rax)\nmovq $0, {}(%rdi)\nfstpt {}(%rdi)\n"
                           "movq $0, {}(%rdi)\nmovq $0, {}(%rdi)\n", 136+offset, 128+offset, 384+offset, 392+offset);
    }

    // FTLC passes vectors by reference. A vector result adds a hidden
    // destination, so loads and stores both take (destination, source).
    // Check the whole vector before touching either half. Two SSE2
    // operations suffice for these lane-local AVX2 instructions.
    void intrinsic(const Inst* i, StringView name) {
        if (name == "_mm_popcnt_u32") {
            out += std::format("movl {}, %edx\nxorl %eax, %eax\ntestl %edx, %edx\njz 2f\n"
                               "1:\nincl %eax\nleal -1(%rdx), %ecx\nandl %ecx, %edx\njnz 1b\n2:\n", word(i->ops[0]));
            return;
        }
        int size = name.starts_with("_mm256_") ? 32 : 16;
        bool zero = name == "_mm256_setzero_si256" || name == "_mm_setzero_pd";
        bool move = name == "_mm256_loadu_si256" || name == "_mm256_storeu_si256" ||
                    name == "_mm_loadu_pd" || name == "_mm_storeu_pd";
        StringView op = name == "_mm256_add_epi64" ? "paddq" : name == "_mm256_sad_epu8" ? "psadbw" :
                        name == "_mm_add_pd" ? "addpd" : name == "_mm_mul_pd" ? "mulpd" : "";
        if ((!zero && !move && op.empty()) || i->ops.size() != (zero ? 1u : move ? 2u : 3u))
            fatal("Fil-C: unsupported intrinsic {}", name);
        if (zero) out += "pxor %xmm0, %xmm0\npxor %xmm1, %xmm1\n";
        else {
            check_access(i->ops[1], size, false);
            out += "movdqu (%rax), %xmm0\n";
            if (size == 32) out += "movdqu 16(%rax), %xmm1\n";
            if (!move) {
                check_access(i->ops[2], size, false);
                out += std::format("movdqu (%rax), %xmm2\n{} %xmm2, %xmm0\n", op);
                if (size == 32) out += std::format("movdqu 16(%rax), %xmm2\n{} %xmm2, %xmm1\n", op);
            }
        }
        check_access(i->ops[0], size, true);
        out += "movdqu %xmm0, (%rax)\n";
        if (size == 32) out += "movdqu %xmm1, 16(%rax)\n";
    }

    // External definitions (including libc) need not export a matching
    // fast entry. Check the getter result before invoking its generic entry.
    void external(const Inst* i) {
        bool copy = i->op == Op::MemCopy;
        bool location = i->op == Op::GlobalAddr;
        String name = copy ? "memmove" : location ? "__errno_location" : i->callee->name;
        const Func* fn = i->op == Op::Call ? i->callee->source : nullptr;
        const Type* t = fn ? fn->ty : nullptr;
        bool indirect = fn && fn->dispatcher;
        usize target = indirect ? fn->fp_id : i->ops.size();
        bool assertion = fn && i->callee->is_runtime && name == "__ftl_assert_fail";
        if (fn && !indirect && i->callee->is_runtime) {
            if (name.starts_with("_mm")) return intrinsic(i, name);
            if (name == "setjmp") return save_jump(i);
            if (name.starts_with("__ftl_filc_va_")) return next_argument(i);
            if (name.starts_with("__ftl_ld_")) return arithmetic(i, StringView(name).substr(9));
            bool wide = name.starts_with("__ftl_x87_");
            if (wide) name = name.substr(10);
            if (name == "__ftl_isinf_sign" || name == "isinf_sign") name = "isinf";
            if (name == "isfinite") name = "finite";
            if (name == "isinf" || name == "isnan" || name == "signbit" || name == "finite")
                name = "__" + name + (wide ? "l" : "");
            if (assertion) name = "__assert_fail";
            static constexpr StringView libc[] = {
                "signal", "raise", "longjmp", "setlocale", "mbstowcs", "wcstombs", "wcslen", "wcscmp",
                "vfprintf", "vprintf", "vsnprintf", "vsprintf", "__assert_fail", "strtold",
                "malloc", "calloc", "realloc", "free", "puts", "putchar", "printf", "snprintf", "sprintf", "atoi", "exit",
                "scanf", "sscanf", "fscanf", "fprintf", "fopen", "fclose", "fread", "fwrite", "fseek", "ftell", "rewind",
                "remove", "fgets", "fgetc", "fputs", "fputc", "ungetc", "feof", "ferror", "fflush", "getchar",
                "memcmp", "memcpy", "memmove", "memset", "memchr", "strlen", "strcmp", "strncmp", "strcpy", "strncpy",
                "strcat", "strncat", "strchr", "strrchr", "strstr", "strspn", "strcspn", "strdup", "strtok",
                "strsep", "strpbrk", "strerror", "toupper", "tolower", "isalpha", "isdigit", "isspace",
                "atexit", "qsort", "bsearch", "atol", "atoll", "atof", "strtod", "strtof", "strtol", "strtoul",
                "strtoll", "strtoull", "getenv", "rand", "srand", "abs", "abort",
                "time", "gmtime", "gmtime_r", "localtime", "localtime_r", "strftime", "clock_gettime", "clock",
                "mktime", "difftime", "open", "read", "write", "writev", "close", "fstat", "stat", "lseek",
                "getcwd", "opendir", "readdir", "closedir", "access", "isatty", "getpid", "mkstemp", "mmap",
                "munmap", "fcntl", "realpath", "unlink",
                "pthread_create", "pthread_join", "pthread_mutex_lock", "pthread_mutex_unlock", "div"
            };
            static constexpr StringView libm[] = {
                "__isinf", "__isnan", "__signbit", "__finite",
                "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "exp", "exp2",
                "expm1", "log", "log10", "log2", "log1p", "pow", "sqrt", "cbrt", "hypot", "fabs", "floor", "ceil",
                "round", "trunc", "fmod", "remainder", "fmin", "fmax", "copysign", "ldexp", "nextafter", "erf",
                "erfc", "tgamma", "lgamma", "rint", "nearbyint", "lround", "llrint", "frexp", "modf", "ilogb",
                "logb", "scalbn", "fma"
            };
            if (name == "__ftl_printf") name = "printf";
            if (name == "__ftl_scanf") name = "scanf";
            StringView symbol(name);
            if (!contains(libc, symbol) && !contains(libm, symbol) &&
                !((symbol.ends_with('f') || symbol.ends_with('l')) && contains(libm, symbol.substr(0, symbol.size()-1))))
                fatal("Fil-C: unsupported runtime call to {}", name);
        }
        // FTLC passes a hidden destination for div_t. Fil-C returns the two
        // ints in one word. Never apply that convention to pointer fields.
        bool packed = fn && fn->hidden == 1 && i->callee->is_runtime && name == "div" && t->base->size == 8;
        bool x87 = fn && extended(t->base);
        if ((indirect ? target >= i->ops.size() : !valid_name(name)) ||
            (fn && (fn->hidden != int(packed || x87) || i->ops.size() < t->params.size() ||
                    (!t->variadic && i->ops.size() != t->params.size()))))
            fatal("Fil-C: unsupported call to {}", name);
        if (indirect) {
            auto fp = i->ops[target];
            out += std::format("movq {}, %rax\nmovq {}, %rdx\n", word(fp), lower(fp));
        } else out += std::format("movq -8(%rbp), %rdi\nxorl %esi, %esi\ncall pizlonated_{}@PLT\n", name);
        out += "movq %rdx, %rsi\ntestq %rsi, %rsi\njz 1f\nmovq -8(%rsi), %rcx\n"
               "movq %rcx, %rdx\nshrq $48, %rdx\nandl $0x780, %edx\ncmpl $0x80, %edx\njne 1f\n"
               "movabsq $0xffffffffffff, %rdx\nandq %rdx, %rcx\ncmpq %rax, %rcx\nje 2f\n"
               "1:\nmovq %rax, %rdi\ncall filc_check_function_call_fail@PLT\nud2\n2:\nmovq -8(%rbp), %rdi\n";
        int bytes = 0;
        for (usize k = fn ? fn->hidden : 0; k < i->ops.size(); ++k) {
            if (k == target) continue;
            String kind = copy ? "p" : abi(k < t->params.size() ? t->params[k] : f.variadic_calls->at(i)->cargs()[k]->ty);
            const Inst* v = i->ops[k];
            if (kind == "x" && bytes % 16)
                out += std::format("movq $0, {}(%rdi)\nmovq $0, {}(%rdi)\n", 128+bytes, 384+bytes);
            int offset = packet_slot(bytes, kind == "x");
            if (kind == "x") {
                export_extended(v, offset);
                continue;
            }
            out += std::format("movq {}, %rax\n", word(v));
            if (kind == "w" || kind == "s") out += "movl %eax, %eax\n";
            out += std::format("movq %rax, {}(%rdi)\nmovq {}, %rax\nmovq %rax, {}(%rdi)\n",
                               128+offset, kind == "p" ? lower(v) : "$0", 384+offset);
        }
        if (assertion) {
            out += "movq $0, 152(%rdi)\nmovq $0, 408(%rdi)\n";
            bytes = 32;
        }
        if (copy) out += std::format("movq ${}, 144(%rdi)\nmovq $0, 400(%rdi)\n", i->imm);
        out += std::format("movl ${}, %edx\ncall *8(%rsi)\ntestb $1, %al\njnz {}exit\n", copy ? 24 : bytes, label);
        if (copy || (fn && !packed && abi(t->base) == "void")) return;
        out += std::format("cmpq ${0}, %rdx\njae 1f\nmovq %rdx, %rdi\nmovl ${0}, %esi\nxorl %edx, %edx\n"
                           "call filc_cc_rets_check_failure@PLT\nud2\n1:\nmovq -8(%rbp), %rdi\n", x87 ? 16 : 8);
        if (x87) {
            out += "fldt 128(%rdi)\n";
            store_extended(i->ops[0]);
        } else if (packed) {
            check_access(i->ops[0], 8, true);
            out += "movq 128(%rdi), %rdx\nmovq %rdx, (%rax)\n";
        } else out += "movq 128(%rdi), %rax\nmovq 384(%rdi), %rcx\n";
    }

    void instruction(const Inst* i) {
        if (i->op == Op::Arg || i->op == Op::Const) return;
        // FTLC pins locals after setjmp with a compiler-only barrier.
        if (i->op == Op::Syscall && i->imm == asm_imm(AsmOp::Barrier)) return;
        if (i->op == Op::FConst) {
            u64 bits = i->ty == Ty::F32 ? std::bit_cast<u32>(f32_value(i->fimm)) : std::bit_cast<u64>(i->fimm);
            out += std::format("movabsq ${}, %rax\n", bits);
        } else if (i->op >= Op::FAdd && i->op <= Op::FDiv) {
            const char* ops[] = {"addsd", "subsd", "mulsd", "divsd"};
            out += std::format("movsd {}, %xmm0\n{} {}, %xmm0\nmovq %xmm0, %rax\n",
                               word(i->ops[0]), ops[int(i->op)-int(Op::FAdd)], word(i->ops[1]));
        } else if (i->op == Op::FNeg || i->op == Op::FAbs) {
            out += std::format("movq {}, %rax\n", word(i->ops[0]));
            out += i->op == Op::FNeg ? "btcq $63, %rax\n" : "btrq $63, %rax\n";
        } else if (i->op == Op::FSqrt) {
            out += std::format("sqrtsd {}, %xmm0\nmovq %xmm0, %rax\n", word(i->ops[0]));
        } else if (is_fcompare(i->op)) {
            // Unordered sets ZF, CF and PF. Only != is true for a NaN.
            const char* cc[] = {"e", "ne", "b", "be", "a", "ae"};
            out += std::format("movsd {}, %xmm0\nucomisd {}, %xmm0\nset{} %al\n",
                               word(i->ops[0]), word(i->ops[1]), cc[int(i->op)-int(Op::FEq)]);
            out += i->op == Op::FNe ? "setp %dl\norb %dl, %al\n" : "setnp %dl\nandb %dl, %al\n";
            out += "movzbl %al, %eax\n";
        } else if (i->op == Op::SIToF || i->op == Op::UIToF) {
            String width = i->ty == Ty::F32 ? "ss" : "sd";
            out += std::format("movq {}, %rax\n", word(i->ops[0]));
            // For an unsigned high bit, halve with a sticky low bit before
            // rounding to the target precision, then double the result.
            if (i->op == Op::UIToF)
                out += std::format("testq %rax, %rax\njns 1f\nmovl %eax, %edx\nandl $1, %edx\nshrq %rax\n"
                                   "orq %rdx, %rax\ncvtsi2{0}q %rax, %xmm0\nadd{0} %xmm0, %xmm0\njmp 2f\n1:\n", width);
            out += std::format("cvtsi2{} {}, %xmm0\n2:\nmovq %xmm0, %rax\n", width, i->ops[0]->ty == Ty::I32 ? "%eax" : "%rax");
        } else if (i->op == Op::FToSI) {
            out += std::format("cvttsd2si {}, {}\n", word(i->ops[0]), i->ty == Ty::I32 ? "%eax" : "%rax");
        } else if (i->op == Op::FExt || i->op == Op::FTrunc || i->op == Op::FRound32) {
            out += std::format("{} {}, %xmm0\n", i->op == Op::FExt ? "cvtss2sd" : "cvtsd2ss", word(i->ops[0]));
            if (i->op == Op::FRound32) out += "cvtss2sd %xmm0, %xmm0\n";
            out += "movq %xmm0, %rax\n";
        } else if (i->op == Op::GlobalAddr && !data.prog.globals[i->imm]->filc_data && data.mod.globals[i->imm].name == "errno") {
            external(i);
        } else if (i->op == Op::GlobalAddr || i->op == Op::StrAddr) {
            String name = i->op == Op::GlobalAddr ? data.getter(i->imm, -1) : data.getter(-1, i->imm);
            out += std::format("movq -8(%rbp), %rdi\nxorl %esi, %esi\ncall {}@PLT\nmovq %rdx, %rcx\n", name);
        } else if (i->op == Op::Alloca) {
            out += std::format("movq -8(%rbp), %rdi\nmovq ${}, %rsi\n", i->imm);
            if (i->align() > 16) out += std::format("movq ${}, %rdx\ncall filc_allocate_with_alignment@PLT\n", i->align());
            else out += "call filc_allocate@PLT\n";
            out += "addq $16, %rax\nmovq %rax, %rcx\n";
        } else if (i->op == Op::Store || i->op == Op::Load) {
            access(i);
            if (i->op == Op::Store) return;
        } else if (i->op == Op::MemCopy || (i->op == Op::Call && (i->callee->is_runtime || i->callee->undefined ||
                   i->callee->source->dispatcher || packet_call(i->callee->source->ty)))) {
            external(i);
            if (i->ty == Ty::None) return;
        } else if (i->op == Op::Call) {
            const Function& g = *i->callee;
            Signature callee(g);
            if (callee.words.size() != i->ops.size()) fatal("Fil-C: unsupported call to {}", g.name);
            if (callee.stack) out += std::format("subq ${}, %rsp\n", callee.stack);
            for (usize k = 0; k < i->ops.size(); ++k) {
                auto loc = callee.words[k];
                argument(loc.value, word(i->ops[k]));
                if (loc.shadow >= 0) argument(loc.shadow, lower(i->ops[k]));
            }
            out += std::format("movq -8(%rbp), %rdi\nxorl %esi, %esi\ncall {}\n", callee.entry);
            if (callee.stack) out += std::format("addq ${}, %rsp\n", callee.stack);
            out += std::format("testb $1, %al\njnz {}exit\nmovq %rdx, %rax\n", label);
            if (callee.result == "void") return;
            if (g.source->ty->base->is_float()) out += "movq %xmm0, %rax\n";
        } else if (i->op >= Op::SExt && i->op <= Op::ZExt16) {
            out += std::format("movq {}, %rax\n", word(i->ops[0]));
            const char* ext[] = {"movslq %eax, %rax", "movl %eax, %eax", "movl %eax, %eax", "movsbl %al, %eax",
                                 "movzbl %al, %eax", "movswl %ax, %eax", "movzwl %ax, %eax"};
            out += ext[int(i->op)-int(Op::SExt)];
            out += "\n";
        } else if (i->op == Op::Neg || i->op == Op::Not) {
            out += std::format("movq {}, %rax\n", word(i->ops[0]));
            out += i->op == Op::Neg ? "neg" : "not";
            out += i->ty == Ty::I64 ? "q %rax\n" : "l %eax\n";
        } else if (is_int_compare(i->op) || (i->op >= Op::Add && i->op <= Op::Shr)) {
            auto a = i->ops[0];
            out += std::format("movq {}, %rax\nmovq {}, %rdx\n", word(a), word(i->ops[1]));
            bool wide = a->ty == Ty::I64;
            if (is_int_compare(i->op)) {
                const char* cc[] = {"e","ne","l","le","g","ge","b","be","a","ae"};
                out += wide ? "cmpq %rdx, %rax\n" : "cmpl %edx, %eax\n";
                out += std::format("set{} %al\nmovzbl %al, %eax\n", cc[int(i->op)-int(Op::Eq)]);
            } else if (is_div(i->op)) {
                out += "movq %rdx, %rcx\n";
                if (i->op == Op::SDiv || i->op == Op::SRem) out += wide ? "cqto\nidivq %rcx\n" : "cltd\nidivl %ecx\n";
                else out += wide ? "xorl %edx, %edx\ndivq %rcx\n" : "xorl %edx, %edx\ndivl %ecx\n";
                if (i->op == Op::SRem || i->op == Op::URem) out += "movq %rdx, %rax\n";
            } else if (i->op >= Op::Shl) {
                out += "movl %edx, %ecx\n";
                out += i->op == Op::Shl ? "shl" : i->op == Op::Sar ? "sar" : "shr";
                out += wide ? "q %cl, %rax\n" : "l %cl, %eax\n";
            } else {
                if (i->op <= Op::Mul) out += i->op == Op::Add ? "add" : i->op == Op::Sub ? "sub" : "imul";
                else out += i->op == Op::And ? "and" : i->op == Op::Or ? "or" : "xor";
                out += wide ? "q %rdx, %rax\n" : "l %edx, %eax\n";
                if (pointer(f, i)) out += std::format("movq {}, %rcx\n", lower(pointer(f, a) ? a : i->ops[1]));
            }
        } else fatal("Fil-C: unsupported {} in {}", op_name(i->op), f.name);
        if (i->op == Op::Call && i->ty == Ty::I32) {
            if (i->mem == Ty::I8) out += i->mem_signed ? "movsbl %al, %eax\n" : "movzbl %al, %eax\n";
            else if (i->mem == Ty::I16) out += i->mem_signed ? "movswl %ax, %eax\n" : "movzwl %ax, %eax\n";
            else out += "movl %eax, %eax\n";
        }
        out += std::format("movq %rax, {}\n", word(i));
        if (pointer(f, i)) out += std::format("movq %rcx, {}\n", root(i));
    }

    void edge(const Block* from, const Block* to) {
        if (to->id <= from->id)
            out += std::format("movq -8(%rbp), %rdi\ntestb $14, 8(%rdi)\njz 1f\n"
                               "leaq {}origin(%rip), %rsi\ncall filc_pollcheck_slow@PLT\n1:\n", label);
        out += std::format("jmp {}b{}\n", label, to->id);
    }

    void require_args(int bytes) {
        if (bytes) out += std::format("cmpq ${0}, %rdx\njae 1f\nmovq %rdx, %rdi\nmovl ${0}, %esi\nxorl %edx, %edx\n"
                                     "call filc_cc_args_check_failure@PLT\nud2\n1:\n", bytes);
    }

    void unpack() {
        require_args(sig.fixed);
        const Inst* cursor = nullptr;
        Vec<Pair<const Inst*, int>> copies;
        for (const Inst* i : f.blocks.front()->insts) if (i->op == Op::Arg) {
            usize k = i->imm;
            if (k < f.source->hidden) {
                destination = i;
                copies.push_back({i, 0});
            } else if (k == f.source->ty->params.size()) {
                cursor = i;
            } else {
                auto loc = sig.words[k - f.source->hidden];
                if (extended(f.source->ty->params[k])) {
                    int temp = loc.value - sig.scratch - 16;
                    out += std::format("fldt {}(%rdi)\nfstpt {}(%rbp)\n", 128+loc.value, temp);
                    copies.push_back({i, temp});
                } else {
                    out += std::format("movq {}(%rdi), %rax\nmovq %rax, {}\n", 128+loc.value, word(i));
                    if (loc.shadow >= 0) out += std::format("movq {}(%rdi), %rax\nmovq %rax, {}\n", 384+loc.shadow, root(i));
                }
            }
        }
        // The next call can overwrite the thread packet, even before
        // va_start. Keep the promoted snapshot alive for every restart.
        if (cursor)
            out += std::format("movq %rdx, %rsi\ncall filc_promote_args_to_heap@PLT\nmovq %rdx, {}\n"
                               "addq ${}, %rax\nmovq %rax, {}\n", root(cursor), sig.fixed, word(cursor));
        for (auto [i, temp] : copies) {
            out += std::format("movq -8(%rbp), %rdi\nmovl $16, %esi\ncall filc_allocate@PLT\n"
                               "addq $16, %rax\nmovq %rax, {}\nmovq %rax, {}\n", word(i), root(i));
            if (temp) out += std::format("fldt {}(%rbp)\nmovq $0, 8(%rax)\nfstpt (%rax)\n", temp);
        }
    }

    void pack_result() {
        if (sig.result == "x") {
            export_extended(destination, 0);
            out += "movl $16, %edx\n";
        } else if (sig.result == "void") out += "xorl %edx, %edx\n";
        else {
            if (f.source->ty->base->is_float()) out += "movq %xmm0, %rdx\n";
            out += std::format("movq %rdx, 128(%rdi)\nmovq {}, 384(%rdi)\nmovl $8, %edx\n", sig.result == "p" ? "%rcx" : "$0");
        }
    }

    void body() {
        if (f.next_id > 4096) fatal("Fil-C: frame too large");
        for (const Block* b : f.blocks) for (const Inst* i : b->insts)
            if (i->op == Op::Call && i->callee->is_runtime && i->callee->name == "setjmp") ++sites;
        int roots = f.next_id + 2 * sites;
        out += std::format(".text\n.p2align 4\n.type {0}, @function\n{0}:\npushq %rbp\nmovq %rsp, %rbp\n"
                           "subq ${1}, %rsp\ncmpq %rsp, (%rdi)\njae filc_stack_overflow_failure@PLT\n"
                           "movq %rdi, -8(%rbp)\n", sig.entry, 32 + sig.scratch + 16*(f.next_id + sites));
        for (int n = 0; n < roots; ++n) out += std::format("movq $0, {}(%rsp)\n", 16 + 8*n);
        out += std::format("movq 16(%rdi), %rax\nmovq %rax, (%rsp)\nleaq {}callsite(%rip), %rax\n"
                           "movq %rax, 8(%rsp)\nmovq %rsp, 16(%rdi)\n", label);
        // FTLC places local allocations ahead of argument instructions. Save
        // every incoming word before the first allocation can clobber it.
        auto save = [&](int n, const String& dst) {
            if (n < 0) out += std::format("movq %xmm{}, {}\n", -1-n, dst);
            else if (n < 4) out += std::format("movq {}, {}\n", regs[n], dst);
            else out += std::format("movq {}(%rbp), %rax\nmovq %rax, {}\n", 16+8*(n-4), dst);
        };
        if (!sig.number) unpack();
        else for (const Inst* i : f.blocks.front()->insts) if (i->op == Op::Arg) {
            auto loc = sig.words[i->imm];
            save(loc.value, word(i));
            if (loc.shadow >= 0) save(loc.shadow, root(i));
        }
        // Initialize every snapshot before any site can save the roots.
        // The runtime reserves the final 'sites' roots for the jmp_bufs.
        for (int n = 0; n < sites; ++n)
            out += std::format("movq -8(%rbp), %rdi\nmovl ${}, %esi\ncall filc_allocate@PLT\n"
                               "addq $16, %rax\nmovq %rax, {}(%rsp)\n", 8*f.next_id, 16+8*(f.next_id+n));
        for (const Block* b : f.blocks) {
            out += std::format("{}b{}:\n", label, b->id);
            const Inst* term = b->terminator();
            for (const Inst* i : b->insts) if (i != term) instruction(i);
            switch (term->op) {
                case Op::Ret:
                    if (term->ops.empty() != (sig.result == "void" || destination)) fatal("Fil-C: invalid return in {}", f.name);
                    if (!term->ops.empty()) {
                        auto v = term->ops[0];
                        if (sig.result == "w") out += std::format("movl {}, %edx\n", word(v));
                        else if (f.source->ty->base->is_float()) out += std::format("movq {}, %xmm0\n", word(v));
                        else out += std::format("movq {}, %rdx\n", word(v));
                        if (sig.result == "p") out += std::format("movq {}, %rcx\n", lower(v));
                    }
                    if (!sig.number) {
                        out += "movq -8(%rbp), %rdi\n";
                        pack_result();
                    }
                    out += "xorl %eax, %eax\njmp " + label + "exit\n";
                    break;
                case Op::Br: edge(b, b->succs[0]); break;
                case Op::CondBr:
                    out += std::format("movq {}, %rax\ntestq %rax, %rax\njz 3f\n", word(term->ops[0]));
                    edge(b, b->succs[0]);
                    out += "3:\n";
                    edge(b, b->succs[1]);
                    break;
                case Op::Switch: {
                    auto [c, end] = switch_cases(f, term);
                    out += std::format("movq {}, %rax\n", word(term->ops[0]));
                    for (; c != end; ++c) {
                        out += std::format("movq ${}, %rcx\nmovq %rax, %rdx\nsubq %rcx, %rdx\nmovq ${}, %rcx\n", c->lo, c->hi-c->lo);
                        out += term->ops[0]->ty == Ty::I64 ? "cmpq %rcx, %rdx\n" : "cmpl %ecx, %edx\n";
                        out += "ja 3f\n";
                        edge(b, b->succs[c->succ]);
                        out += "3:\n";
                    }
                    edge(b, b->succs[0]);
                    break;
                }
                case Op::Unreachable: out += "ud2\n"; break;
                default: fatal("Fil-C: unsupported terminator in {}", f.name);
            }
        }
        out += std::format("{}exit:\nmovq -8(%rbp), %rsi\nmovq (%rsp), %rdi\nmovq %rdi, 16(%rsi)\nleave\nret\n", label);
        out += std::format(".size {0}, .-{0}\n.section .rodata\n{1}name: .asciz \"{2}\"\n"
                           ".section .data.rel.ro,\"aw\"\n", sig.entry, label, f.name);
        for (int call = 0; call < 2; ++call) {
            String origin = label + (call ? "callsite" : "origin");
            out += std::format(".p2align 4\n{0}.fn: .quad {1}name,0\n.long {2},0\n.quad 0\n"
                               ".byte 0,{3}\n.zero 2\n.long {4},0,0\n{0}: .quad {0}.fn,0\n", origin, label, roots, call, sites);
        }
    }

    // A caller taking the function's address needs its getter and function
    // object. The generic entry unpacks the thread's data and shadow buffers.
    void entries() {
        if (!(f.source->attrs & FnAttr::Internal)) {
            if (sig.number) out += ".globl " + sig.entry + "\n";
            out += ".globl pizlonated_" + f.name + "\n";
        } else if (sig.number && !f.source->rare.get().filc_symbol) return;
        out += std::format(".p2align 4\n{1}object: .quad {1}object+16, {1}object+16+(0x83<<48)\n"
                           ".quad {0},{1}generic,{2}\n.text\n.type pizlonated_{3}, @function\n"
                           "pizlonated_{3}:\nleaq {1}object+16(%rip), %rax\nmovq %rax, %rdx\nret\n",
                           sig.number ? sig.entry : "0", label, sig.number, f.name);
        if (!sig.number) return;
        out += label + "generic:\npushq %rbx\nmovq %rdi, %rbx\n";
        require_args(8*sig.words.size());
        if (sig.stack) out += std::format("subq ${}, %rsp\n", sig.stack);
        for (usize k = 0; k < sig.words.size(); ++k) {
            auto loc = sig.words[k];
            argument(loc.value, std::format("{}(%rbx)", 128+8*k));
            if (loc.shadow >= 0) argument(loc.shadow, std::format("{}(%rbx)", 384+8*k));
        }
        out += "call *(%rsi)\n";
        if (sig.stack) out += std::format("addq ${}, %rsp\n", sig.stack);
        out += "testb $1, %al\njnz 1f\nmovq %rbx, %rdi\n";
        pack_result();
        out += "1:\npopq %rbx\nret\n";
    }
};
} // namespace Ftl::IR::FilC

namespace Ftl::IR {
void emit_filc(const Module& mod, const Program& prog) {
    FilC::Data data{mod, prog, Vec<u8>(mod.strings.size(), 0)};
    String out;
    for (const Function* f : mod.funcs) {
        if (f->is_runtime || f->source->dispatcher) continue;
        FilC::Emitter emit{*f, FilC::Signature(*f), ".L" + f->name + ".", data};
        emit.body();
        emit.entries();
        out += emit.out;
    }
    out += data.definitions();
    if (out.empty()) fatal("Fil-C: no C definitions to export");
    std::fputs(out.c_str(), stdout);
    std::puts(".section .note.GNU-stack,\"\",@progbits");
}
} // namespace Ftl::IR
