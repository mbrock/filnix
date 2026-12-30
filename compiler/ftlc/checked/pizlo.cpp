// FTLC keeps the address in the C object. A second SSA value identifies the
// allocation that authorizes access (its Fil-C payload base, lower). The
// 16-byte header immediately below lower matches staging Fil-C/FUGC so one
// compiled object can link against either the small collector or libpizlo.
#include "front/ast.h"
#include "ir/cfg.h"
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {
namespace Pizlo {

static bool checked(const Function* f) {
    // FTLC also synthesizes native dispatchers for runtime-only callbacks.
    if (f->dispatch_arg >= 0) return f->name.starts_with("__pz_dispatch<") && !f->blocks.empty();
    return !f->blocks.empty() && !f->fnptr_thunk &&
           (!f->is_runtime || f->user_body || pizlo_callbacks(f->name) ||
            f->name == "mbsinit" ||
            f->name == "basename" || f->name == "strverscmp" ||
            f->name.starts_with("IN6_IS_ADDR_") ||
            f->name == "wcswidth" || f->name == "wcsdup" ||
            f->name == "sigdelset" || f->name == "sigaddset" || f->name == "sigismember" ||
            f->name == "setmntent" || f->name == "endmntent" || f->name == "getmntent" || f->name == "getmntent_r" ||
            f->name == "__ftl_mnt_field" || f->name == "hasmntopt" || f->name == "addmntent" ||
            // The account parsers store interior pointers in records and member lists.
            f->name == "__ftl_db_find" || f->name == "__ftl_db_split" || f->name == "__ftl_db_id" ||
            f->name == "__ftl_pw_fill" || f->name == "__ftl_gr_fill" ||
            f->name == "__ftl_getpw" || f->name == "__ftl_getgr" || f->name == "__ftl_getpw_r" || f->name == "__ftl_getgr_r" ||
            f->name == "getpwnam" || f->name == "getpwuid" || f->name == "getgrnam" || f->name == "getgrgid" ||
            f->name == "getpwnam_r" || f->name == "getpwuid_r" || f->name == "getgrnam_r" || f->name == "getgrgid_r" ||
            f->name == "getpwent" || f->name == "setpwent" || f->name == "endpwent" ||
            f->name == "getgrent" || f->name == "setgrent" || f->name == "endgrent" || f->name == "getgrouplist" ||
            // These wrappers forward directly to the corresponding checked stream calls.
            f->name == "fputs_unlocked" || f->name == "fputc_unlocked" || f->name == "putc_unlocked" ||
            f->name == "putchar_unlocked" || f->name == "fflush_unlocked" || f->name == "clearerr_unlocked" ||
            f->name == "ferror_unlocked" || f->name == "feof_unlocked" || f->name == "fileno_unlocked" ||
            f->name == "fread_unlocked" || f->name == "fwrite_unlocked" || f->name == "getchar_unlocked" ||
            f->name == "strxfrm" || f->name == "killpg" ||
            f->name.starts_with("posix_spawn_file_actions_") || f->name == "__ftl_spawn_add" ||
            f->name == "FD_ZERO" || f->name == "FD_SET" || f->name == "FD_CLR" || f->name == "FD_ISSET" ||
            // C++ prelude methods share the caller's checked ABI. Only the
            // C helpers that never inspect native allocator metadata join it.
            (!f->c_runtime && (f->name.find("::") != String::npos || f->name.find('<') != String::npos ||
                               f->name.starts_with("operator") || f->name == "endl" ||
                               f->name == "ws" || f->name == "noskipws" || f->name == "skipws" ||
                               f->name == "uppercase" || f->name == "nouppercase" ||
                               f->name == "__ftl_ctab" ||
                               f->name == "__ftl_inbuf" || f->name == "__ftl_put_pad" || f->name == "setw" ||
                               f->name == "stoi" || f->name == "__ftl_sto_fail" || f->name == "__ftl_dec_prefix8" ||
                               f->name == "hex" || f->name == "oct" || f->name == "dec" || f->name == "__ftl_space" ||
                               f->name == "__ftl_throw_bad_cast" || f->name.starts_with("__ftl_cb_") ||
                               f->name == "__ftl_tie_flush" || f->name == "__ftl_tie_flush_slow" || f->name == "__ftl_errbuf" ||
                               f->name == "__ftl_alloc_guard" || f->name == "__ftl_buckets" ||
                               f->name == "__ftl_exc_current" || f->name == "__ftl_exc_what" ||
                               f->name == "__ftl_fmt_uint" || f->name == "__ftl_int_slow" ||
                               f->name == "__ftl_new_array_length" || f->name == "__ftl_new_array_or_throw" ||
                               f->name == "__ftl_new_or_throw" || f->name == "__ftl_new_zero_or_throw" ||
                               f->name == "__ftl_oor_fail" || f->name == "__ftl_put_slow" ||
                               f->name == "__ftl_str_len_check" || f->name == "__ftl_str_length_fail" ||
                               f->name == "__ftl_str_range" || f->name == "__ftl_str_range_fail" ||
                               f->name == "__ftl_check_index" || f->name == "__ftl_index_fail" ||
                               f->name == "__ftl_sv_range" ||
                               f->name == "__ftl_str_resize" || f->name == "__ftl_sv_eq" ||
                               f->name == "__ftl_str_find_of" || f->name == "__ftl_str_find_of_n" ||
                               f->name == "__ftl_str_rfind" || f->name == "__ftl_sv_rfind" || f->name == "__ftl_sv_rfind_char" ||
                               f->name == "__ftl_sv_find_of" || f->name == "__ftl_sv_find_char_of" || f->name == "__ftl_sv_find_bits" ||
                               f->name == "__ftl_terminate_report" || f->name == "__ftl_uncaught" || f->name == "__ftl_unf")) ||
            f->name == "__ftl_elem_copy" ||
            (f->name.starts_with("__ftl_vec_") && !f->name.starts_with("__ftl_vec_set_capacity") &&
             !f->name.starts_with("__ftl_vec_alloc") && f->name != "__ftl_vec_reservation") ||
            f->name == "__ftl_vecx_slot" || f->name == "__ftl_vecx_finish" ||
            f->name == "__ftl_str_set_char" || f->name == "__ftl_str_set_cstr" ||
            f->name == "__ftl_str_cstr" || f->name == "__ftl_str_append_cstr" || f->name == "__ftl_str_cmp_sub" ||
            f->name == "__ftl_str_cmp_cstr" || f->name == "__ftl_str_cmp_raw" || f->name == "__ftl_str_eq_raw" ||
            f->name == "__ftl_str_splice" || f->name == "__ftl_str_append_sub" ||
            f->name == "__ftl_str_fill" || f->name == "__ftl_str_resize_zeroed" || f->name == "__ftl_str_reserve" ||
            // The scanner permutes argv and saves interior pointers in optarg and cluster.
            f->name == "getopt" || f->name == "getopt_long" || f->name == "getopt_long_only" ||
            f->name.starts_with("__ftl_getopt_") || f->name == "fgetpos" || f->name == "fsetpos" ||
            f->name == "err" || f->name == "errx" || f->name == "warn" || f->name == "warnx" ||
            f->name == "verr" || f->name == "verrx" || f->name == "vwarn" || f->name == "vwarnx" ||
            f->name == "__ftl_warn");
}

// A checked dispatcher receives a decoded number instead of the target pair.
static bool cap_param(const Function& f, usize k) {
    return f.params[k] == Ty::Ptr && k != usize(f.dispatch_arg);
}

static bool parses_number(const Inst* i) {
    if (i->op != Op::Call || !i->callee->is_runtime || i->callee->user_body) return false;
    const auto& name = i->callee->name;
    switch (i->ops.size()) {
        case 1: return name == "atoi" || name == "atol" || name == "atoll" || name == "atof";
        case 2: return name == "strtod" || name == "strtof";
        case 3: return name == "__ftl_x87_strtold" || name == "strtol" || name == "strtoll" || name == "strtoimax" ||
                       name == "strtoul" || name == "strtoull" || name == "strtoumax";
        default: return false;
    }
}

// The x87 parser takes a hidden result address before the input string.
static usize number_input(const Inst* i) { return i->callee->name == "__ftl_x87_strtold" ? 1 : 0; }

static bool exports_cursor(const Inst* i) {
    return parses_number(i) && i->ops.size() > 1 && i->ops[number_input(i) + 1]->op != Op::Const;
}

static bool required_alloc(StringView name) {
    return name == "__ftl_alloc" || name == "__ftl_alloc_raw" || name == "__ftl_alloc_exc" ||
           name == "__ftl_alloc_aligned" || name == "__ftl_node_take" || name == "__ftl_node_alloc";
}

static bool collecting_os(StringView name) {
    return name == "fork" || name == "getcwd" || name == "localtime" || name == "localtime_r" ||
           name == "gmtime" || name == "gmtime_r" || name == "mktime" ||
           name == "timegm" || name == "strptime";
}

static bool atomic_pointer_store(const Inst* i) {
    return (is_asm(i, AsmOp::AtomicStore) || is_asm(i, AsmOp::AtomicXchg) || is_asm(i, AsmOp::AtomicCas)) &&
           i->ops.size() == 3 && i->ops[2]->ty == Ty::Ptr;
}

static bool atomic_access(const Inst* i) {
    if (i->op != Op::Syscall) return false;
    if (is_asm(i, AsmOp::AtomicLoad)) return i->ops.size() == 2;
    if (atomic_pointer_store(i)) return true;
    return i->ops.size() == 3 && i->ty == Ty::I64 && i->ops[2]->ty != Ty::Ptr &&
           (is_asm(i, AsmOp::AtomicStore) || is_asm(i, AsmOp::AtomicXchg) || is_asm(i, AsmOp::AtomicXadd) ||
            is_asm(i, AsmOp::AtomicCas) || is_asm(i, AsmOp::AtomicAnd) || is_asm(i, AsmOp::AtomicOr) ||
            is_asm(i, AsmOp::AtomicXor) || is_asm(i, AsmOp::AtomicNand));
}

// A private scalar used for one memcpy cannot overlap the other operand:
// no other instruction can obtain its address. An integer load cannot observe
// a copied capability, and an integer store supplies none. Expose the access
// before promotion and before propagating collecting calls to callers.
static void scalar_copies(Function& f) {
    Vec<Inst*> copies;
    for (Inst* i : insts_of(f)) {
        if (i->op != Op::Call || !i->callee->is_runtime || i->callee->user_body ||
            i->callee->name != "memcpy" || i->ops.size() != 3 || !i->ops[2]->is_const() ||
            i->ops[0]->ty != Ty::Ptr || i->ops[1]->ty != Ty::Ptr || i->ops[2]->ty != Ty::I64) continue;
        if (i->ops[0]->op == Op::Alloca || i->ops[1]->op == Op::Alloca) copies.push_back(i);
    }
    if (copies.empty()) return;
    InstMap<u32> uses(f);
    for (Inst* i : insts_of(f)) for (Inst* v : i->ops) ++uses[v];
    for (Inst* i : copies) {
        if (uses[i]) continue;
        i64 n = i->ops[2]->imm;
        if (n != 1 && n != 2 && n != 4 && n != 8) continue;
        Ty mem = n == 1 ? Ty::I8 : n == 2 ? Ty::I16 : n == 4 ? Ty::I32 : Ty::I64;
        auto& seq = i->block->insts;
        usize k = i->block->index_of(i);
        auto scalar = [&](Inst* a, Op op) {
            if (a->op != Op::Alloca || a->imm != n || uses[a] != 2) return false;
            // Lowering the other argument can separate the copy from its
            // only other use. Neither access moves across those instructions.
            usize begin = op == Op::Store ? 0 : k + 1;
            usize end = op == Op::Store ? k : seq.size();
            for (usize j = begin; j < end; ++j) {
                Inst* access = seq[j];
                if (access->op == op && !access->lifetime && access->mem == mem && access->ops[0] == a)
                    return true;
            }
            return false;
        };
        if (!scalar(i->ops[0], Op::Load) && !scalar(i->ops[1], Op::Store)) continue;
        auto at = IRBuilder(f).before(i);
        Inst* value = at.load(n == 8 ? Ty::I64 : Ty::I32, mem, i->ops[1]);
        at.store(mem, i->ops[0], value);
        i->block->erase_inst(i);
    }
}

// Match __pz_header / Fil-C struct filc_object in runtime.c. Every checked
// pointer carries its payload base (lower); the 16-byte header sits directly
// below it at lower - 16 (upper) and lower - 8 (aux ptr | flags). Ordinary
// stack allocas additionally carry their frame depth at lower - 24.
constexpr i64 hdr_upper = -16, hdr_aux = -8, stack_depth_off = -24;
constexpr u64 addr_mask = 0xffffffffffffULL;
constexpr u64 flag_global = 1ULL << 48;
constexpr u64 flag_readonly = 2ULL << 48;
constexpr u64 flag_free = 4ULL << 48;
constexpr u64 flag_glob_aux = 16ULL << 48;
constexpr u64 flag_func = 0x80ULL << 48;
constexpr u64 deny_write = flag_readonly | flag_free;

struct BssInit {
    i32 global_id;
    u32 hdr_off;
    u32 orig_size;
    i32 aux_id;
    u64 flags;
};

// Wrap every checked global and string literal with an inline 16-byte Fil-C
// header directly below its payload. A static list can point back to itself,
// and an interior pointer keeps the lower of the entire allocation.
struct Images {
    Module& m;
    bool slots;
    usize orig_globals;
    Vec<u32> glob_hdr_off;
    Vec<i64> glob_orig_size;
    Vec<u8> glob_ro;
    Vec<i64> code_ids;
    Vec<i32> str_globals;
    Vec<BssInit> bss_inits;
    Vec<std::pair<i32, u32>> init_roots;
    i32 marking_global = -1;
    i32 gate_global = -1;
    i32 stack_lo_global = -1;
    i32 stack_size_global = -1;
    i32 file_str = -1;
    i32 bss_table = -1;
    i32 root_table = -1;
    bool stress;
    bool threaded = false;
    bool boxes = false;
    bool environment = false;
    i32 pending_global = -1;
    Function* sig_deliver = nullptr;
    UnorderedMap<String, Function*> helpers;
    UnorderedSet<Function*> collects;
    UnorderedSet<Function*> stable_bounds;
    UnorderedMap<Function*, UnorderedSet<Inst*>> borrows;
    UnorderedSet<Inst*> shadowless;
    UnorderedMap<Function*, bool> waiting;

    // Linux x86-64 system calls that can wait for a device, another process or
    // another worker. The others finish while the worker stays inside FUGC.
    static bool can_wait(const Inst* i) {
        if (!is_asm(i, AsmOp::Syscall)) return false;
        if (i->ops.empty() || i->ops[0]->op != Op::Const) return false;
        switch (i->ops[0]->imm) {
            case 202: return i->ops.size() > 2 && i->ops[2]->is_const(0); // futex, only FUTEX_WAIT
            case 0: case 1: case 17: case 18: case 19: case 20:  // read, write and their variants
            case 35: case 230: case 34: case 130: case 61:       // nanosleep, pause, sigsuspend, wait4
            case 42: case 43: case 44: case 45: case 48:         // connect, accept, sendto, recvfrom, shutdown
            case 65: case 69: case 70: case 288:               // semop, msgsnd, msgrcv, accept4
            case 128: case 270: case 271: return true;           // rt_sigtimedwait, pselect6, ppoll
            case 72: case 73: case 74: case 75: case 162:        // fcntl, flock, fsync, fdatasync, sync
            case 217: case 257: case 285: return true;           // getdents64, openat, fallocate
            case 149: case 221: case 318: return true;           // mlock, fadvise64, getrandom
            default: return false;
        }
    }

    // FTLC's libc does not know that FUGC has to stop its threads. Make its
    // waits leave FUGC, and give it an allocator that knows about the threads.
    void adapt_libc() {
        for (Function* f : m.funcs) {
            if (checked(f)) continue;
            for (Block* b : f->blocks) for (usize k = 0; k < b->insts.size(); ++k) {
                Inst* i = b->insts[k];
                if (can_wait(i)) {
                    if (i->ops.size() > 7) fatal("--pizlo-object: %s: unsupported system call", f->name.c_str());
                    i->set_op(Op::Call);
                    i->imm = 0;
                    i->callee = helper("__pz_fugc_syscall");
                    while (i->ops.size() < 7) add_operand(i, IRBuilder(*f).at(b, k).constant(Ty::I64, 0));
                } else if (i->op == Op::Call && i->callee->is_runtime && !i->callee->user_body) {
                    const auto& n = i->callee->name;
                    if (n == "malloc" || n == "calloc" || n == "realloc" || n == "free") i->callee = helper("__pz_fugc_" + n);
                }
            }
        }
    }

    bool reaches_wait(Function* root) {
        if (auto it = waiting.find(root); it != waiting.end()) return it->second;
        Vec<Function*> work{root};
        UnorderedSet<Function*> seen;
        seen.insert(root);
        bool found = false;
        while (!work.empty() && !found)
            for (Inst* i : insts_of(*take_back(work))) {
                if (i->op != Op::Call) continue;
                found |= i->callee->name == "__pz_fugc_syscall";
                if (seen.insert(i->callee).second) work.push_back(i->callee);
            }
        return waiting[root] = found;
    }

    // FUGC can run while a native call waits, so such a call is a safepoint
    // and its arguments need roots. A wrapper can also wait for a table's lock.
    bool waits(Function* g) {
        if (!threaded || !g->is_runtime || checked(g)) return false;
        const auto& n = g->name;
        if (n == "malloc" || n == "calloc" || n == "realloc" || n == "free") return false;
        auto it = helpers.find("__pz_os_" + n);
        return reaches_wait(it == helpers.end() ? g : it->second);
    }

    Function* helper(const String& name) {
        auto it = helpers.find(name);
        if (it == helpers.end()) fatal("--pizlo-stack: missing runtime helper %s", name.c_str());
        return it->second;
    }

    static bool errno_cell(const Global& g) {
        return g.runtime_data && g.name == "errno" && g.size == 4;
    }

    // These compiler-created cells start at zero. The FUGC shim reserves
    // selectors 40 and 41 for pointers and 42 through 46 for integers.
    static int cxx_tls(const Global& g) {
        if (!g.tls) return -1;
        int slot = 40;
        for (const char* n : {"__ftl_exc_obj", "__ftl_exc_hobj", "__ftl_exc_active", "__ftl_exc_type",
                              "__ftl_exc_htype", "__ftl_exc_parked", "__ftl_vb_sub"}) {
            if (g.name == n && g.size == (slot < 42 ? 8u : 4u) && g.relocs.empty()) return slot;
            ++slot;
        }
        return -1;
    }

    static bool writable(const Global& g) {
        // FTLC lowers simple printf calls to reads of two output counters.
        return !g.readonly && (!g.runtime_data || g.name == "__pz_token" || g.name == "__pz_signals" ||
                               g.name == "__ftl_mount" || g.name == "__ftl_mount_buf" ||
                               g.name == "__ftl_pw" || g.name == "__ftl_gr" || g.name == "__ftl_pw_buf" ||
                               g.name == "__ftl_gr_buf" || g.name == "__ftl_pw_ent" || g.name == "__ftl_gr_ent" ||
                               g.name == "__pz_workers" || g.name == "__pz_exits" || errno_cell(g) || g.name == "optind" ||
                               g.name == "optarg" || g.name == "opterr" || g.name == "optopt" ||
                               g.name == "__ftl_getopt_state" || g.name == "error_print_progname" ||
                               g.name == "error_one_per_line" || g.name == "error_message_count" ||
                               g.name == "program_invocation_name" || g.name == "program_invocation_short_name" ||
                               g.name == "h_errno" || g.name == "__ftl_terminate_handler" || g.name == "__ftl_new_handler" ||
                               g.name == "cin" || g.name == "cout" || g.name == "cerr" || g.name == "clog" || g.name == "__ftl_outbuf_obj" ||
                               g.name == "__ftl_ios_fail_p" || g.name == "__ftl_lazy_sync" ||
                               g.name == "__ftl_loc_put" || g.name == "__ftl_loc_get" ||
                               g.name == "__ftl_loc_tab" || g.name == "__ftl_loc_ct" ||
                               g.name == "__ftl_put_pad_p" || g.name == "__ftl_tie_flush_p" || g.name == "__ftl_vb_sub");
    }

    i32 wrap_string(i32 sidx) {
        if (usize(sidx) >= str_globals.size()) fatal("--pizlo-stack: invalid static string");
        if (str_globals[sidx] >= 0) return str_globals[sidx];
        const String& s = m.strings[sidx];
        u64 len = s.size() + 1;
        if (16 + len > 0x7fffffff) fatal("--pizlo-stack: string literal too large");
        Global g;
        g.name = ".pz.str." + std::to_string(sidx);
        g.zero = false;
        g.readonly = true;
        g.align = 16;
        g.size = u32(16 + len);
        g.data.resize(g.size, 0);
        u64 aux = flag_global | flag_readonly;
        std::memcpy(g.data.data() + 8, &aux, sizeof aux);
        std::memcpy(g.data.data() + 16, s.data(), s.size());
        i32 gid = i32(m.globals.size());
        g.relocs.push_back({0, -1, gid, i64(16 + len)});
        m.globals.push_back(std::move(g));
        return str_globals[sidx] = gid;
    }

    u32 wrap_global(i32 index) {
        if (usize(index) >= orig_globals) fatal("--pizlo-stack: invalid static address");
        if (glob_hdr_off[index]) return glob_hdr_off[index];
        {
            auto& g = m.globals[index];
            // The single-threaded backend also lowers errno to ordinary data.
            // Do it before creating the relocation to its four-byte cell.
            if (errno_cell(g) || cxx_tls(g) >= 0) g.tls = false;
            else if (g.runtime_data && g.name == "environ") environment = true;
            // These constexpr objects have no native pointers. Give each
            // its own read-only bounds, including the empty range adapters.
            else if (g.runtime_data && !g.tls && g.relocs.empty() &&
                     ((g.size == 8 && g.name == "pi") ||
                      (g.size == 1 && (g.name == "nullopt" || g.name.starts_with("__ranges_obj_") ||
                                       g.name.starts_with("__views_"))))) {}
            else if (g.tls || (g.runtime_data && !writable(g) && g.name != "__ftl_olen" && g.name != "__ftl_oflushed" &&
                g.name != "__ftl_osynced" && g.name != "__ftl_vec_floor" && g.name != "stdin" && g.name != "stdout" && g.name != "stderr"))
                fatal("--pizlo-stack: unsupported static address %s", g.name.c_str());
        }
        bool code = m.globals[index].code_token;
        u32 orig_size = m.globals[index].size;
        u32 orig_align = m.globals[index].align;
        bool writes = writable(m.globals[index]);
        bool is_zero = m.globals[index].zero;
        auto orig_relocs = m.globals[index].relocs;
        if (code) {
            i64 id = 0;
            if (m.globals[index].data.size() >= sizeof id)
                std::memcpy(&id, m.globals[index].data.data(), sizeof id);
            code_ids[index] = id;
        }
        u32 hdr_off = max<u32>(16, orig_align);
        if (u64(hdr_off) + orig_size > 0x7fffffff) fatal("--pizlo-stack: global too large");
        glob_hdr_off[index] = hdr_off;
        glob_orig_size[index] = code ? 0 : i64(orig_size);
        glob_ro[index] = !writes || code;

        bool has_shadow = slots && !code && ((writes && orig_size >= 8) || !orig_relocs.empty());
        u64 flags = flag_global | (code ? (flag_readonly | flag_func) : (!writes ? flag_readonly : 0));
        i32 aux_id = -1;
        if (has_shadow) {
            Global aux;
            aux.name = ".pz.aux." + std::to_string(index);
            aux.size = u32((u64(orig_size) + 7) & ~7ULL);
            aux.align = 8;
            aux.readonly = !writes;
            aux.zero = orig_relocs.empty();
            if (!aux.zero) aux.data.resize(aux.size, 0);
            aux_id = i32(m.globals.size());
            m.globals.push_back(std::move(aux));
            flags |= flag_glob_aux;
        }

        // Appending aux can relocate m.globals; re-fetch g afterwards.
        if (is_zero) {
            auto& g = m.globals[index];
            g.align = hdr_off;
            g.size = hdr_off + orig_size;
            bss_inits.push_back({index, hdr_off, orig_size, aux_id, flags});
        } else {
            auto& g = m.globals[index];
            Vec<u8> payload(orig_size, 0);
            if (!g.data.empty()) std::memcpy(payload.data(), g.data.data(), min<usize>(orig_size, g.data.size()));
            g.align = hdr_off;
            g.size = hdr_off + orig_size;
            g.data.assign(g.size, 0);
            std::memcpy(g.data.data() + hdr_off, payload.data(), orig_size);
            g.relocs.clear();
            // Header: upper at hdr_off - 16, aux at hdr_off - 8.
            g.relocs.push_back({hdr_off - 16, -1, index, i64(hdr_off) + (code ? 0 : i64(orig_size))});
            if (aux_id >= 0) g.relocs.push_back({hdr_off - 8, -1, aux_id, i64(flags)});
            else std::memcpy(g.data.data() + hdr_off - 8, &flags, sizeof flags);
            if (aux_id >= 0 && writes) init_roots.push_back({index, hdr_off});
            // Keep original payload relocs (shifted by hdr_off) and populate aux.
            for (const auto& r : orig_relocs) {
                if (has_shadow && (r.offset % 8 || u64(r.offset) + 8 > orig_size))
                    fatal("--pizlo-stack: unaligned static pointer");
                if (r.global_index >= 0) {
                    u32 tgt_off = wrap_global(r.global_index);
                    m.globals[index].relocs.push_back({hdr_off + r.offset, -1, r.global_index, r.addend + i64(tgt_off)});
                    if (aux_id >= 0) m.globals[aux_id].relocs.push_back({r.offset, -1, r.global_index, i64(tgt_off)});
                } else if (r.string_index >= 0) {
                    i32 sg = wrap_string(r.string_index);
                    m.globals[index].relocs.push_back({hdr_off + r.offset, -1, sg, r.addend + 16});
                    if (aux_id >= 0) m.globals[aux_id].relocs.push_back({r.offset, -1, sg, 16});
                }
            }
        }
        return hdr_off;
    }

    i32 make_origin(const String& fn_name, u32 num_lowers, u32 num_setjmps, u32 num_stack_auxes) {
        if (file_str < 0) {
            file_str = i32(m.strings.size());
            m.strings.push_back("<ftlc>");
            m.string_used.push_back(true);
        }
        i32 name_str = i32(m.strings.size());
        m.strings.push_back(fn_name);
        m.string_used.push_back(true);
        // struct __pz_function_origin (48 bytes, matching filc_function_origin)
        Global fo;
        fo.name = ".pz.fn." + std::to_string(m.globals.size());
        fo.zero = false;
        fo.readonly = true;
        fo.align = 8;
        fo.size = 48;
        fo.data.resize(48, 0);
        fo.relocs.push_back({0, name_str, -1, 0});
        fo.relocs.push_back({8, file_str, -1, 0});
        std::memcpy(fo.data.data() + 16, &num_lowers, sizeof num_lowers);
        std::memcpy(fo.data.data() + 36, &num_setjmps, sizeof num_setjmps);
        std::memcpy(fo.data.data() + 40, &num_stack_auxes, sizeof num_stack_auxes);
        i32 fo_id = i32(m.globals.size());
        m.globals.push_back(std::move(fo));
        // struct __pz_origin (16 bytes, matching filc_origin)
        Global orig;
        orig.name = ".pz.site." + std::to_string(m.globals.size());
        orig.zero = false;
        orig.readonly = true;
        orig.align = 8;
        orig.size = 16;
        orig.data.resize(16, 0);
        orig.relocs.push_back({0, -1, fo_id, 0});
        i32 orig_id = i32(m.globals.size());
        m.globals.push_back(std::move(orig));
        return orig_id;
    }

    void build_init_tables() {
        if (!bss_inits.empty()) {
            Global t;
            t.name = ".pz.bss_table";
            t.zero = false;
            t.readonly = true;
            t.align = 8;
            t.size = u32(bss_inits.size() * 32);
            t.data.resize(t.size, 0);
            for (usize k = 0; k < bss_inits.size(); ++k) {
                const auto& e = bss_inits[k];
                u32 off = u32(k * 32);
                t.relocs.push_back({off + 0, -1, e.global_id, i64(e.hdr_off)});
                u64 sz = e.orig_size;
                std::memcpy(t.data.data() + off + 8, &sz, sizeof sz);
                if (e.aux_id >= 0) t.relocs.push_back({off + 16, -1, e.aux_id, 0});
                std::memcpy(t.data.data() + off + 24, &e.flags, sizeof e.flags);
            }
            bss_table = i32(m.globals.size());
            m.globals.push_back(std::move(t));
        }
        if (!init_roots.empty()) {
            Global t;
            t.name = ".pz.root_table";
            t.zero = false;
            t.readonly = true;
            t.align = 8;
            t.size = u32(init_roots.size() * 8);
            t.data.resize(t.size, 0);
            for (usize k = 0; k < init_roots.size(); ++k) {
                auto [gid, hoff] = init_roots[k];
                t.relocs.push_back({u32(k * 8), -1, gid, i64(hoff) - 16});
            }
            root_table = i32(m.globals.size());
            m.globals.push_back(std::move(t));
        }
    }
};

struct Pass {
    Images& images;
    Function& f;
    UnorderedMap<Inst*, Inst*> cap;
    UnorderedMap<Inst*, i64> root_slot;
    UnorderedMap<Inst*, Inst*> local_cap;
    UnorderedMap<Inst*, i64> known_size;
    UnorderedSet<Inst*> known_ro;
    UnorderedMap<Inst*, i64> code_token_id;
    UnorderedMap<Inst*, Inst*> targets;
    struct LoopAccess { Inst *origin, *entry; };
    UnorderedMap<Inst*, LoopAccess> invariant;
    Vec<u8> is_loop_header;
    Inst* args_end = nullptr;
    Vec<Inst*> joins;
    Block *b, *trap = nullptr;
    Inst *zero, *thread = nullptr, *depth = nullptr, *result = nullptr;
    Inst *empty_zero = nullptr, *empty_lower = nullptr, *marking_ptr = nullptr, *gate_ptr = nullptr;
    Inst* frame = nullptr;
    Inst* scope = nullptr;
    UnorderedSet<Inst*> borrowed;
    Inst *capture = nullptr, *save = nullptr;
    Inst* main_argv_orig = nullptr;
    i64 num_ptr_slots = 0, num_stack_auxes = 0, next_stack_aux = 0;
    i64 num_setjmps = 0, next_setjmp = 0;
    i64 scratch0 = -1, scratch1 = -1, alloca_slot = -1;
    i32 origin_gid = -1;

    IRBuilder out() { return IRBuilder(f, b); }
    Inst* word(i64 n) { return out().constant(Ty::I64, n); }
    Inst* bin(Op op, Inst* a, Inst* c) { return out().make(op, Ty::I64, {a, c}); }
    Inst* both(Inst* a, Inst* c) { return out().make(Op::And, Ty::I32, {a, c}); }
    Inst* read(Inst* p, i64 off = 0) { return out().load(Ty::I64, Ty::I64, out().offset(p, off)); }
    void write(Inst* p, i64 off, Inst* v) { out().store(Ty::I64, out().offset(p, off), v); }
    Inst* local(i64 bytes, u64 align = 8) {
        Inst* a = IRBuilder(f).at_index(f.blocks[0], 0).make(Op::Alloca, Ty::I64);
        a->imm = bytes;
        a->set_align(align);
        return a;
    }

    Inst* root_base(Inst* p) const {
        while ((p->op == Op::Add || p->op == Op::Sub) && !known_size.contains(p)) p = p->ops[0];
        return p;
    }

    void on_safepoint() { local_cap.clear(); }

    void def_cap(Inst* v, Inst* c) {
        cap[v] = c;
        if (auto it = root_slot.find(v); it != root_slot.end()) {
            write(frame, 16 + 8 * it->second, c);
            local_cap[v] = c;
        }
    }

    Inst* get_cap(Inst* v) {
        Inst* base = root_base(v);
        if (auto it = root_slot.find(base); it != root_slot.end()) {
            if (auto lc = local_cap.find(base); lc != local_cap.end()) return lc->second;
            Inst* c = read(frame, 16 + 8 * it->second);
            local_cap[base] = c;
            return c;
        }
        return cap[base];
    }

    Inst* get_cap_at(IRBuilder at, Inst* v) {
        Inst* base = root_base(v);
        if (auto it = root_slot.find(base); it != root_slot.end())
            return at.load(Ty::I64, Ty::I64, at.offset(frame, 16 + 8 * it->second));
        return cap[base];
    }

    // Return the address of the frame root slot holding v's capability, using
    // a scratch slot when v has no persistent root slot.
    Inst* slot_addr(Inst* v, Inst* cur_cap, i64 scratch, bool& used_scratch) {
        Inst* base = root_base(v);
        if (auto it = root_slot.find(base); it != root_slot.end())
            return out().offset(frame, 16 + 8 * it->second);
        if (scratch < 0) fatal("--pizlo-stack: missing scratch root slot");
        used_scratch = true;
        write(frame, 16 + 8 * scratch, cur_cap);
        return out().offset(frame, 16 + 8 * scratch);
    }

    void guard(Inst* ok) {
        if (!trap) {
            trap = f.new_block();
            trap->cold = true;
            IRBuilder fail(f, trap);
            fail.make(Op::Syscall, Ty::I64)->imm = asm_imm(AsmOp::Trap);
            fail.make(Op::Unreachable, Ty::None);
        }
        Block* next = f.new_block();
        out().branch(ok, next, trap);
        b = next;
    }

    // A zero lower means no authority. Never dereference it; substitute the
    // empty zero-length read-only header when reading flags or bounds safely.
    Inst* header_lower(IRBuilder at, Inst* c) { return at.select(at.cmp(Op::Ne, c, zero), c, empty_lower); }

    // Returning an ordinary stack alloca must not outlive its frame. Only
    // ordinary stack allocas (GLOBAL inside the active stack range) carry a
    // depth word at lower - 24.
    Inst* transfer_ret(Inst* c) {
        Inst* vd = header_lower(out(), c);
        Inst* vaux = read(vd, hdr_aux);
        Inst* is_glob = out().cmp(Op::Ne, bin(Op::And, vaux, word(i64(flag_global))), zero);
        Inst* slo_addr = out().make(Op::GlobalAddr, Ty::I64);
        slo_addr->imm = images.stack_lo_global;
        Inst* ssz_addr = out().make(Op::GlobalAddr, Ty::I64);
        ssz_addr->imm = images.stack_size_global;
        Inst* on_stack = out().cmp(Op::Ult, bin(Op::Sub, c, read(slo_addr, 0)), read(ssz_addr, 0));
        Inst* is_stack = both(is_glob, on_stack);
        Inst* dp = out().select(is_stack, out().offset(vd, stack_depth_off), empty_zero);
        Inst* vdepth = read(dp, 0);
        Inst* live = out().cmp(Op::Ule, vdepth, out().offset(depth, -1));
        Inst* not_stack = out().cmp(Op::Eq, is_stack, out().constant(Ty::I32, 0));
        return out().select(out().make(Op::Or, Ty::I32, {not_stack, live}), c, zero);
    }

    // Storing an ordinary stack alloca into another object requires the
    // destination to be a same-or-deeper stack object or borrowed handler.
    // Fast path: heap pointers have flag_global == 0; static globals lie
    // outside [__pz_stack_lo, __pz_stack_lo + __pz_stack_size).
    Inst* transfer_to_obj(Inst* c, Inst* dest_lower) {
        Inst* vd = header_lower(out(), c);
        Inst* vaux = read(vd, hdr_aux);
        Inst* is_glob = out().cmp(Op::Ne, bin(Op::And, vaux, word(i64(flag_global))), zero);
        Block* check_stack = f.new_block();
        Block* call_stack = f.new_block();
        Block* done = f.new_block();
        out().branch(is_glob, check_stack, done);
        b = check_stack;
        Inst* slo_addr = out().make(Op::GlobalAddr, Ty::I64);
        slo_addr->imm = images.stack_lo_global;
        Inst* ssz_addr = out().make(Op::GlobalAddr, Ty::I64);
        ssz_addr->imm = images.stack_size_global;
        Inst* on_stack = out().cmp(Op::Ult, bin(Op::Sub, c, read(slo_addr, 0)), read(ssz_addr, 0));
        out().branch(on_stack, call_stack, done);
        b = call_stack;
        Inst* res = out().make(Op::Call, Ty::I64, {c, dest_lower});
        res->callee = images.helper("__pz_transfer_stack");
        out().branch(nullptr, done);
        b = done;
        return out().make(Op::Phi, Ty::I64, {c, c, res});
    }

    void store_barrier(Inst* val_cap) {
        Inst* mstate = out().load(Ty::I32, Ty::I32, marking_ptr);
        Inst* need = both(out().cmp(Op::Ne, val_cap, zero),
                          out().cmp(Op::Ne, mstate, out().constant(Ty::I32, 0)));
        Block* slow = f.new_block();
        slow->cold = true;
        Block* done = f.new_block();
        out().branch(need, slow, done);
        b = slow;
        out().make(Op::Call, Ty::None, {thread, val_cap})->callee = images.helper("__pz_gc_store_barrier");
        out().branch(nullptr, done);
        b = done;
    }

    // Analyze the original graph before guards split its blocks. A checked
    // callee can change the payload without changing the bounds of the header.
    void find_loop_bounds() {
        compute_dominators(f);
        Vec<Block*> latches, outside, body;
        Vec<u8> inside(f.blocks.size(), 0);
        for (Block* h : f.blocks) {
            loop_entries(h, latches, outside);
            if (latches.empty() || outside.size() != 1) continue;
            loop_body(h, latches, body, inside);
            bool unstable = false;
            for (Block* x : body) {
                inside[x->id] = 0;
                for (Inst* i : x->insts)
                    if (i->op == Op::Call && !images.stable_bounds.contains(i->callee)) unstable = true;
            }
            if (unstable) continue;
            Block* pre = outside[0];
            for (Block* x : body) for (Inst* i : x->insts) {
                if (i->op != Op::Load && i->op != Op::Store) continue;
                Inst* p = root_base(i->ops[0]);
                // A cursor can advance on the backedge without changing
                // allocation. Never follow a reload or a cast through a phi.
                if (p->op == Op::Phi && p->block == h && p->ops.size() == 2) {
                    usize entry = h->preds[0] == pre ? 0 : 1;
                    if (root_base(p->ops[1 - entry]) == p) p = root_base(p->ops[entry]);
                }
                if (dominates(p->block, pre))
                    invariant.try_emplace(i, LoopAccess{p, pre->terminator()});
            }
        }
    }

    Inst* check(Inst* addr, Inst* width, bool store, Inst* access = nullptr) {
        // Keep known bounds in SSA. Only a join, a load or a call needs the
        // header in memory. Never follow a cast back to its original object.
        auto loop = width->is_const() && width->imm > 0 ? invariant.find(access) : invariant.end();
        Inst* root = loop == invariant.end() ? root_base(addr) : loop->second.origin;
        Inst* bytes;
        Inst* writable = nullptr;
        if (auto it = known_size.find(root); it != known_size.end()) {
            bytes = word(it->second);
            if (store && known_ro.contains(root)) writable = out().constant(Ty::I32, 0);
        } else if (loop != invariant.end()) {
            // The terminator follows any guards inserted in the predecessor.
            // A skipped access must not trap. Give a missing capability zero
            // bytes and keep the nonempty range test at the access itself.
            auto at = out().before_terminator(loop->second.entry->block);
            Inst* d = header_lower(at, get_cap_at(at, root));
            Inst* upper = at.load(Ty::I64, Ty::I64, at.offset(d, hdr_upper));
            bytes = at.make(Op::Sub, Ty::I64, {upper, d});
            // Count valid starting offsets once. A short object or a denied
            // store admits none, so one unsigned comparison covers all cases.
            if (!width->is_const(1)) {
                Inst* fits = at.cmp(Op::Uge, bytes, at.constant(Ty::I64, width->imm));
                bytes = at.select(fits, at.offset(bytes, 1 - width->imm), zero);
            }
            if (store) {
                Inst* aux = at.load(Ty::I64, Ty::I64, at.offset(d, hdr_aux));
                Inst* denied = at.make(Op::And, Ty::I64, {aux, at.constant(Ty::I64, i64(deny_write))});
                bytes = at.select(at.cmp(Op::Eq, denied, zero), bytes, zero);
            }
            Inst* off = bin(Op::Sub, addr, d);
            guard(out().cmp(Op::Ult, off, bytes));
            return off;
        } else {
            // Every access here is nonempty. Branch to the cold path rather
            // than making both header loads wait for a conditional move.
            Inst* d = get_cap(addr);
            guard(out().cmp(Op::Ne, d, zero));
            root = d;
            bytes = bin(Op::Sub, read(d, hdr_upper), d);
            if (store) writable = out().cmp(Op::Eq, bin(Op::And, read(d, hdr_aux), word(i64(deny_write))), zero);
        }
        Inst* off = bin(Op::Sub, addr, root);
        if (width->is_const(1)) {
            Inst* inside = out().cmp(Op::Ult, off, bytes);
            guard(writable ? both(inside, writable) : inside);
            return off;
        }
        // Unsigned subtraction rejects addresses below the base. Check the
        // width separately so a too-small object cannot wrap the upper bound.
        Inst* fits = out().cmp(Op::Uge, bytes, width);
        Inst* inside = out().cmp(Op::Ule, off, bin(Op::Sub, bytes, width));
        if (writable) fits = both(fits, writable);
        guard(both(fits, inside));
        return off;
    }

    // Walk a nonempty range of shadow words. The loop bound is in payload
    // bytes and may end partway through the last word.
    template<class Body> void words(Inst* first, Inst* end, Body body) {
        Block* loop = f.new_block();
        Block* done = f.new_block();
        out().branch(nullptr, loop);
        b = loop;
        Inst* pos = out().make(Op::Phi, Ty::I64, {first});
        body(pos);
        Inst* next = out().offset(pos, 8);
        add_operand(pos, next);
        out().branch(out().cmp(Op::Ult, next, end), loop, done);
        b = done;
    }

    void allocation(Inst* i, i64 orig_sz) {
        u64 align = max<u64>(16, i->align());
        i64 hdr_off = i64((24 + align - 1) & ~(align - 1));
        if (hdr_off + orig_sz > 0x7fffffff) fatal("--pizlo-stack: local allocation too large");
        Inst* raw = local(hdr_off + orig_sz, align);
        i->set_op(Op::Add);
        i->imm = 0;
        i->set_align(1);
        add_operand(i, raw);
        add_operand(i, word(hdr_off));
        b->append(i);
        known_size[i] = orig_sz;
        cap[i] = i;
        write(i, stack_depth_off, depth);
        write(i, hdr_upper, out().offset(i, orig_sz));
        if (images.slots && orig_sz >= 8 && !images.shadowless.contains(i)) {
            i64 nwords = (orig_sz + 7) / 8;
            if (8 + nwords * 8 > 0x7fffffff) fatal("--pizlo-stack: stack aux too large");
            Inst* sa = local(8 + nwords * 8, 8);
            write(sa, 0, word(nwords));
            i64 bytes = nwords * 8;
            if (bytes <= 32) {
                for (i64 k = 0; k < bytes; k += 8) write(sa, 8 + k, zero);
            } else {
                words(zero, word(bytes), [&](Inst* pos) { write(bin(Op::Add, sa, pos), 8, zero); });
            }
            Inst* aux_ptr = out().offset(sa, 8);
            write(i, hdr_aux, bin(Op::Or, aux_ptr, word(i64(flag_global | flag_glob_aux))));
            if (frame) write(frame, 16 + 8 * (num_ptr_slots + next_stack_aux++), sa);
        } else {
            write(i, hdr_aux, word(i64(flag_global)));
        }
    }

    // Only object shadows can hold a tagged box. Frame roots and the
    // destination of a byte copy must receive the contained lower instead.
    Inst* shadow_lower(Inst* slot) {
        Inst* entry = read(slot);
        if (!images.boxes) return entry;
        Inst* lower = out().make(Op::Call, Ty::I64, {entry});
        lower->callee = images.helper("__pz_unbox");
        return lower;
    }

    void pointer_store(Inst* addr, Inst* off, Inst* val_inst) {
        guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
        Inst* d = get_cap(addr);
        Inst* v = get_cap(val_inst);
        Inst* slots = bin(Op::And, read(d, hdr_aux), word(i64(addr_mask)));
        Block* present = f.new_block();
        Block* missing = f.new_block();
        missing->cold = true;
        Block* done = f.new_block();
        out().branch(out().cmp(Op::Ne, slots, zero), present, missing);
        b = present;
        Inst* tv = transfer_to_obj(v, d);
        store_barrier(tv);
        write(bin(Op::Add, slots, off), 0, tv);
        out().branch(nullptr, done);
        b = missing;
        // Storing a null capability into an object without an aux buffer is a no-op.
        Block* alloc_aux = f.new_block();
        out().branch(out().cmp(Op::Ne, v, zero), alloc_aux, done);
        b = alloc_aux;
        bool used0 = false, used1 = false;
        Inst* dslot = slot_addr(addr, d, scratch0, used0);
        Inst* vslot = slot_addr(val_inst, v, scratch1, used1);
        out().make(Op::Call, Ty::I64, {thread, addr, val_inst, dslot, vslot, zero, zero})->callee = images.helper("__pz_slow_store");
        if (used0) write(frame, 16 + 8 * scratch0, zero);
        if (used1) write(frame, 16 + 8 * scratch1, zero);
        out().branch(nullptr, done);
        b = done;
        on_safepoint();
    }

    void access(Inst* i) {
        bool atomic = i->op == Op::Syscall;
        bool store = atomic ? asm_kind(i) != AsmOp::AtomicLoad : i->op == Op::Store;
        Inst* addr = i->ops[atomic ? 1 : 0];
        if (addr->ty != Ty::Ptr) fatal("--pizlo-stack: %s: non-pointer access", f.name.c_str());
        u32 n = atomic ? u32(asm_arg(i)) : ty_size(i->mem);
        if (atomic ? (n != 1 && n != 2 && n != 4 && n != 8) : !n)
            fatal("--pizlo-stack: unknown access width");
        bool ptr = atomic ? (store ? i->ops[2]->ty == Ty::Ptr : i->ty == Ty::Ptr) : i->mem == Ty::Ptr;
        if (ptr && n != 8) fatal("--pizlo-stack: invalid pointer access width");
        Inst* off = check(addr, word(n), store, atomic ? nullptr : i);
        bool rmw = atomic && store && i->ty == Ty::Ptr;
        if (atomic && ptr && (images.boxes || rmw)) {
            guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
            Inst* result = zero;
            if (rmw) {
                // The expected address is only compared, never dereferenced.
                // The helper replaces it with the observed pointer's lower.
                result = local(16);
                write(result, 0, i->ops[0]);
                write(result, 8, word(is_asm(i, AsmOp::AtomicCas)));
            }
            // Replace the raw operation itself: a second read of the payload
            // could disagree with the pair returned by the native helper.
            i->set_op(Op::Call);
            i->imm = 0;
            if (store) {
                bool used0 = false, used1 = false;
                Inst* v = i->ops[2];
                set_operand(i, 0, thread);
                add_operand(i, slot_addr(addr, get_cap(addr), scratch0, used0));
                add_operand(i, slot_addr(v, get_cap(v), scratch1, used1));
                add_operand(i, word(images.boxes));
                add_operand(i, result);
                i->callee = images.helper("__pz_slow_store");
                b->append(i);
                if (used0) write(frame, 16 + 8 * scratch0, zero);
                if (used1) write(frame, 16 + 8 * scratch1, zero);
                on_safepoint();
                if (rmw) def_cap(i, read(result));
            } else {
                Inst* lower = local(8);
                set_operand(i, 0, get_cap(addr));
                add_operand(i, lower);
                i->callee = images.helper("__pz_gc_atomic_load");
                b->append(i);
                def_cap(i, read(lower));
            }
            return;
        }
        if (ptr && store) pointer_store(addr, off, i->ops[atomic ? 2 : 1]);
        else if (ptr) {
            guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
            Inst* d = get_cap(addr);
            Inst* slots = bin(Op::And, read(d, hdr_aux), word(i64(addr_mask)));
            Inst* c = shadow_lower(out().select(out().cmp(Op::Ne, slots, zero), bin(Op::Add, slots, off), empty_zero));
            def_cap(i, c);
        } else if (images.slots && store && !images.shadowless.contains(root_base(addr))) {
            clear_slots(addr, off, n);
        }
        if (!atomic) i->tbaa = 0;
        b->append(i);
    }

    // A byte store invalidates the entire slot, even if the bytes happen not
    // to change. An unaligned vector store can span three slots.
    void clear_slots(Inst* addr, Inst* off, u32 n) {
        Inst* d = get_cap(addr);
        Inst* slots = bin(Op::And, read(d, hdr_aux), word(i64(addr_mask)));
        Block* clear = f.new_block();
        Block* done = f.new_block();
        out().branch(out().cmp(Op::Ne, slots, zero), clear, done);
        b = clear;
        Inst* first = bin(Op::And, off, word(-8));
        if (n <= 8) {
            write(bin(Op::Add, slots, first), 0, zero);
            if (n > 1) {
                Inst* last = bin(Op::And, out().offset(off, n - 1), word(-8));
                write(bin(Op::Add, slots, last), 0, zero);
            }
        } else {
            words(first, out().offset(off, n), [&](Inst* pos) { write(bin(Op::Add, slots, pos), 0, zero); });
        }
        out().branch(nullptr, done);
        b = done;
    }

    void bulk(Inst* i, bool fill) {
        Inst* dst = i->ops[0];
        Inst* src = i->ops[1];
        Inst* n = i->op == Op::MemCopy ? word(i->imm) : i->ops[2];
        Inst* to = check(dst, n, true);
        Inst* from = fill ? nullptr : check(src, n, false);
        bool move = i->op == Op::Call && i->callee->name == "memmove";
        if (!fill && !move) {
            // The native memcpy is free to choose its copy direction. Never
            // let it disagree with the order used for overlapping shadow slots.
            Inst* apart = both(out().cmp(Op::Uge, bin(Op::Sub, dst, src), n),
                               out().cmp(Op::Uge, bin(Op::Sub, src, dst), n));
            guard(out().make(Op::Or, Ty::I32, {apart, out().cmp(Op::Eq, dst, src)}));
        }
        if (images.slots) {
            Inst* d0 = get_cap(dst);
            Inst* s0 = fill ? zero : get_cap(src);
            Inst* dest_slots0 = bin(Op::And, read(d0, hdr_aux), word(i64(addr_mask)));
            Inst* src_slots0 = fill ? zero : bin(Op::And, read(s0, hdr_aux), word(i64(addr_mask)));
            Inst* need_copy = out().cmp(Op::Ne, dest_slots0, zero);
            if (!fill) {
                // Only allocate a destination shadow when the copy spans at least
                // one whole 8-byte-aligned word at matching source alignment.
                // Shorter copies can target sub-8-byte globals/allocas that have
                // no collector root slot and can never hold a pointer.
                Inst* end0 = bin(Op::Add, to, n);
                Inst* aligned_to = bin(Op::And, out().offset(to, 7), word(-8));
                Inst* can_xfer = both(
                    out().cmp(Op::Ne, src_slots0, zero),
                    both(out().cmp(Op::Eq, bin(Op::And, bin(Op::Xor, to, from), word(7)), zero),
                         out().cmp(Op::Ule, out().offset(aligned_to, 8), end0)));
                need_copy = out().make(Op::Or, Ty::I32, {need_copy, can_xfer});
            }
            need_copy = both(out().cmp(Op::Ne, n, zero), need_copy);
            Block* copy = f.new_block();
            Block* done = f.new_block();
            out().branch(need_copy, copy, done);
            b = copy;
            Inst *d_cur = d0, *s_cur = s0, *dest_slots = dest_slots0, *src_slots = src_slots0;
            if (!fill) {
                Block* fast = b;
                Block* ensure = f.new_block();
                ensure->cold = true;
                Block* ready = f.new_block();
                out().branch(out().cmp(Op::Ne, dest_slots0, zero), ready, ensure);
                b = ensure;
                bool used0 = false, used1 = false;
                Inst* dslot = slot_addr(dst, d0, scratch0, used0);
                Inst* sslot = slot_addr(src, s0, scratch1, used1);
                out().make(Op::Call, Ty::None, {thread, dslot, dst, n, sslot, src})
                    ->callee = images.helper("__pz_ensure_bulk");
                Inst* d1 = read(dslot, 0);
                Inst* s1 = read(sslot, 0);
                if (used0) write(frame, 16 + 8 * scratch0, zero);
                if (used1) write(frame, 16 + 8 * scratch1, zero);
                out().branch(nullptr, ready);
                b = ready;
                (void)fast;
                d_cur = out().make(Op::Phi, Ty::I64, {d0, d1});
                s_cur = out().make(Op::Phi, Ty::I64, {s0, s1});
                dest_slots = bin(Op::And, read(d_cur, hdr_aux), word(i64(addr_mask)));
                src_slots = bin(Op::And, read(s_cur, hdr_aux), word(i64(addr_mask)));
            }
            Inst* end = bin(Op::Add, to, n);
            Inst* first = bin(Op::And, to, word(-8));
            Inst* backwards = move ? out().cmp(Op::Ugt, dst, src) : nullptr;
            Inst* last = move ? bin(Op::And, out().offset(end, -1), word(-8)) : nullptr;
            words(first, end, [&](Inst* pos) {
                if (move) pos = out().select(backwards, bin(Op::Sub, last, bin(Op::Sub, pos, first)), pos);
                if (fill) {
                    write(bin(Op::Add, dest_slots, pos), 0, zero);
                    return;
                }
                Inst* source = bin(Op::Add, from, bin(Op::Sub, pos, to));
                Inst* whole = both(out().cmp(Op::Uge, pos, to), out().cmp(Op::Ule, out().offset(pos, 8), end));
                Inst* aligned = out().cmp(Op::Eq, bin(Op::And, source, word(7)), zero);
                // A partial word may start before the source allocation.
                // Select a safe address before loading, not afterwards.
                Inst* slot = bin(Op::Add, src_slots, source);
                Inst* valid = both(both(whole, aligned), out().cmp(Op::Ne, src_slots, zero));
                Inst* raw_c = shadow_lower(out().select(valid, slot, empty_zero));
                Inst* c = transfer_to_obj(raw_c, d_cur);
                store_barrier(c);
                write(bin(Op::Add, dest_slots, pos), 0, c);
            });
            out().branch(nullptr, done);
            b = done;
            if (!fill) on_safepoint();
        }
    }

    bool is_safepoint_inst(const Inst* i) const {
        if (i->op == Op::Store && i->mem == Ty::Ptr) return true;
        if (atomic_pointer_store(i)) return true;
        if (i->op == Op::MemCopy && images.slots) return true;
        if (i->op != Op::Call) return false;
        Function* g = i->callee;
        if (images.collects.contains(g)) return true;
        if (g->is_runtime && !g->user_body) {
            if (images.slots && (g->name == "memcpy" || g->name == "memmove")) return true;
            if (exports_cursor(i)) return true;
        }
        return false;
    }

    bool needs_scratch_inst(const Inst* i) const {
        if (i->op == Op::Store && i->mem == Ty::Ptr) return true;
        if (atomic_pointer_store(i)) return true;
        if (i->op == Op::MemCopy && images.slots) return true;
        if (i->op != Op::Call) return false;
        Function* g = i->callee;
        if (!g->is_runtime || g->user_body) return false;
        if (g->name == "realloc") return true;
        if (images.slots && (g->name == "memcpy" || g->name == "memmove")) return true;
        if (exports_cursor(i)) return true;
        if (collecting_os(g->name) && g->name != "fork" && g->name != "getcwd") return true;
        return false;
    }

    void add_rooted(Inst* v) {
        Inst* base = root_base(v);
        if (base == main_argv_orig) return;
        if (base->op == Op::Const || base->op == Op::IntToPtr ||
            base->op == Op::GlobalAddr || base->op == Op::StrAddr) return;
        if (base->op == Op::Alloca && !borrowed.contains(base)) return;
        if (!root_slot.contains(base)) root_slot[base] = num_ptr_slots++;
    }

    // Compute which pointer values are live across any safepoint (including
    // loop-header pollchecks) so each gets a dedicated writable slot in
    // frame->lowers[] and is reloaded after every safepoint.
    void find_roots() {
        // __ftl_sink_close uses the destination buffer from its paired
        // __ftl_sink_open after our rewrite; keep that buffer live across the
        // whole open..close span (including loop pollchecks in format helpers).
        UnorderedMap<Inst*, Inst*> sink_dst;
        for (Block* block : f.blocks) {
            Inst* open = nullptr;
            for (Inst* i : block->insts) {
                if (i->op != Op::Call || !i->callee->is_runtime) continue;
                if (i->callee->name == "__ftl_sink_open" && i->ops.size() == 3) open = i;
                else if (i->callee->name == "__ftl_sink_close" && open) {
                    sink_dst[i] = open->ops[1];
                    open = nullptr;
                }
            }
        }
        BlockMap<Vec<Inst*>> exits(f);
        bool changed;
        do {
            changed = false;
            for (usize k = f.blocks.size(); k--;) {
                Block* block = f.blocks[k];
                auto live = exits[block];
                auto add = [](Vec<Inst*>& list, Inst* v) {
                    if (v->ty != Ty::Ptr || find(list, v) != list.end()) return false;
                    list.push_back(v);
                    return true;
                };
                for (usize j = block->insts.size(); j--;) {
                    Inst* i = block->insts[j];
                    if (auto at = find(live, i); at != live.end()) live.erase(at);
                    if (i->op == Op::Phi) {
                        for (usize n = 0; n < i->ops.size(); ++n)
                            changed |= add(exits[block->preds[n]], i->ops[n]);
                    } else {
                        for (Inst* v : i->ops) add(live, v);
                        if (auto it = sink_dst.find(i); it != sink_dst.end()) add(live, it->second);
                    }
                }
                for (Block* pred : block->preds)
                    for (Inst* v : live) changed |= add(exits[pred], v);
            }
        } while (changed);

        bool need_scratch = false, need_alloca_root = false;
        for (Inst* a : borrowed) add_rooted(a);
        for (usize k = 0; k < f.blocks.size(); ++k) {
            Block* block = f.blocks[k];
            auto live = exits[block];
            auto add = [](Vec<Inst*>& list, Inst* v) {
                if (v->ty != Ty::Ptr || find(list, v) != list.end()) return;
                list.push_back(v);
            };
            for (usize j = block->insts.size(); j--;) {
                Inst* i = block->insts[j];
                if (i->op == Op::Phi) break;
                if (auto at = find(live, i); at != live.end()) live.erase(at);
                if (is_safepoint_inst(i)) {
                    for (Inst* v : live) add_rooted(v);
                }
                need_scratch |= needs_scratch_inst(i);
                if (i->op == Op::Call && i->callee->is_runtime && !i->callee->user_body &&
                    i->callee->name == "__ftl_alloca")
                    need_alloca_root = true;
                for (Inst* v : i->ops) add(live, v);
                if (auto it = sink_dst.find(i); it != sink_dst.end()) add(live, it->second);
                if (i->op == Op::Call && images.waits(i->callee))
                    for (Inst* v : live) add_rooted(v);
            }
            if (is_loop_header[k]) {
                for (Inst* v : live) add_rooted(v);
            }
        }
        if (need_scratch) {
            scratch0 = num_ptr_slots++;
            scratch1 = num_ptr_slots++;
        }
        if (need_alloca_root) alloca_slot = num_ptr_slots++;
    }

    // FTLC represents a FILE as fd + 1, never as an address to dereference.
    // Accept the standard streams and the indices in its native stream table.
    void stream(Inst* fp) {
        if (fp->ty != Ty::Ptr) fatal("--pizlo-stack: invalid stream argument");
        guard(out().cmp(Op::Ule, bin(Op::Sub, fp, word(1)), word(255)));
    }

    Inst* target(Inst* p) {
        if (auto it = code_token_id.find(p); it != code_token_id.end()) return word(it->second);
        // Read all incoming arguments before the first decoder call. Only
        // an argument stays constant across iterations, not a reload or phi.
        bool stable = p->op == Op::Arg;
        if (stable && targets.contains(p)) return targets[p];
        auto at = stable ? out().at_index(f.blocks[0], f.blocks[0]->index_of(args_end) + 1) : out();
        Inst* c = stable ? cap[p] : get_cap(p);
        Inst* id = at.make(Op::Call, Ty::I64, {p, c});
        id->callee = images.helper("__pz_target");
        if (stable) targets[p] = id;
        return id;
    }

    void call(Inst* i) {
        bool safepoint = images.waits(i->callee);
        rewrite_call(i);
        if (safepoint) on_safepoint();
    }

    void rewrite_call(Inst* i) {
        Function* g = i->callee;
        if (images.threaded && g->is_runtime && (g->name == "fork" || g->name == "__pz_pause" ||
            g->name == "setjmp" || g->name == "longjmp"))
            fatal("--pizlo-object: unsupported threaded call to %s", g->name.c_str());
        if (!checked(g)) {
            if (f.is_runtime && !f.user_body && g->is_runtime && g->name.starts_with("__pz_fugc_")) {
                b->append(i);
                on_safepoint();
                return;
            }
            bool required = required_alloc(g->name);
            bool aligned = g->name == "aligned_alloc" || g->name == "__ftl_alloc_aligned";
            if (g->is_runtime && i->ty == Ty::Ptr &&
                ((((required && !aligned) || g->name == "malloc") && i->ops.size() == 1) || ((g->name == "calloc" || aligned) && i->ops.size() == 2) ||
                 (g->name == "realloc" && i->ops.size() == 2 && i->ops[0]->ty == Ty::Ptr))) {
                bool used0 = false;
                if (g->name == "realloc") {
                    Inst* old_c = get_cap(i->ops[0]);
                    slot_addr(i->ops[0], old_c, scratch0, used0);
                    add_operand(i, old_c);
                }
                i->callee = images.helper(g->name == "realloc" ? "__pz_realloc" : aligned ? "__pz_aligned" : "__pz_alloc");
                if (i->ops.size() == 1) add_operand(i, word(1));
                add_operand(i, thread);
                add_operand(i, out().constant(Ty::I32, images.stress));
                b->append(i);
                if (used0) write(frame, 16 + 8 * scratch0, zero);
                on_safepoint();
                if (required) guard(out().cmp(Op::Ne, i, zero));
                def_cap(i, i);
                return;
            }
            // Each pointer in these helpers spans 16 bytes. A void result
            // means the first parameter is the destination, except for printf.
            if (g->is_runtime && (g->name == "__ftl_ld_bits" || g->name == "__ftl_ld_from_u64" ||
                g->name == "__ftl_ld_from_i64" || g->name == "__ftl_ld_from_f64" ||
                g->name == "__ftl_ld_add" || g->name == "__ftl_ld_sub" || g->name == "__ftl_ld_mul" ||
                g->name == "__ftl_ld_neg" || g->name == "__ftl_ld_to_i64" || g->name == "__ftl_ld_to_u64" ||
                g->name == "__ftl_ld_div" || g->name == "__ftl_ld_cmp" || g->name == "__ftl_ld_cmps" ||
                g->name == "__ftl_ld_to_f32" || g->name == "__ftl_x87_isfinite" ||
                g->name == "__ftl_x87_signbit" || g->name == "__ftl_x87_isnan" ||
                g->name == "__ftl_ld_to_f64" || g->name == "__ftl_put_fmt_ld" || g->name == "__ftl_x87_put_fmt" || g->name == "nexttoward" ||
                g->name == "__ftl_x87_nextafterl" || g->name == "__ftl_u128_from" || g->name == "__ftl_u128_mul" ||
                g->name == "__ftl_u128_udiv" || g->name == "__ftl_u128_urem" ||
                g->name == "__ftl_u128_shl" || g->name == "__ftl_u128_lshr" || g->name == "__ftl_u128_ashr" ||
                g->name == "__ftl_u128_add" || g->name == "__ftl_u128_sub" || g->name == "__ftl_u128_neg" ||
                g->name == "__ftl_u128_and" || g->name == "__ftl_u128_or" || g->name == "__ftl_u128_xor" ||
                g->name == "__ftl_u128_not" || g->name == "__ftl_u128_ucmp" || g->name == "__ftl_u128_scmp" ||
                g->name == "_mm_loadu_si128" || g->name == "_mm_load_si128" || g->name == "_mm_storeu_si128" ||
                g->name == "_mm_set1_epi8" || g->name == "_mm_cmpeq_epi8" || g->name == "_mm_movemask_epi8" ||
                g->name == "_mm_set_epi64x" || g->name == "_mm_set1_epi32" || g->name == "_mm_set_epi32" ||
                g->name == "_mm_add_epi64" || g->name == "_mm_xor_si128" || g->name == "_mm_mul_epu32" ||
                g->name == "_mm_shuffle_epi32" || g->name == "_mm_slli_epi64" || g->name == "_mm_srli_epi64")) {
                if (i->ops.size() != g->params.size() || i->ty != g->ret_ty || i->ty == Ty::Ptr)
                    fatal("--pizlo-stack: invalid 128-bit call");
                for (usize k = 0; k < i->ops.size(); ++k) {
                    if (i->ops[k]->ty != g->params[k]) fatal("--pizlo-stack: invalid 128-bit argument");
                    if (g->params[k] != Ty::Ptr) continue;
                    bool store = !k && i->ty == Ty::None && g->name != "__ftl_put_fmt_ld" && g->name != "__ftl_x87_put_fmt";
                    Inst* off = check(i->ops[k], word(16), store);
                    if (images.slots && store) clear_slots(i->ops[k], off, 16);
                }
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "free" && i->ops.size() == 1 && i->ops[0]->ty == Ty::Ptr) {
                i->callee = images.helper("__pz_free");
                add_operand(i, get_cap(i->ops[0]));
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "__ftlc_collect" && i->ops.empty()) {
                i->callee = images.helper("__pz_collect");
                add_operand(i, thread);
                b->append(i);
                on_safepoint();
                return;
            }
            if (g->is_runtime && g->name == "__ftl_alloca" && i->ops.size() == 2 &&
                i->ops[0]->ty == Ty::I64 && i->ops[1]->ty == Ty::I64 && i->ty == Ty::Ptr) {
                if (!frame || alloca_slot < 0) fatal("--pizlo-stack: %s: missing alloca root slot", f.name.c_str());
                i->callee = images.helper("__pz_alloca");
                add_operand(i, thread);
                add_operand(i, depth);
                add_operand(i, out().constant(Ty::I32, images.stress));
                add_operand(i, out().offset(frame, 16 + 8 * alloca_slot));
                b->append(i);
                on_safepoint();
                def_cap(i, i);
                return;
            }
            if (g->is_runtime && g->name == "__ftl_alloca_mark" && i->ops.empty() && i->ty == Ty::I64) {
                i->callee = images.helper("__pz_alloca_mark");
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "__ftl_alloca_release" && i->ops.size() == 1 &&
                i->ops[0]->ty == Ty::I64 && i->ty == Ty::None) {
                i->callee = images.helper("__pz_alloca_release");
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "setjmp" && i->ops.size() == 1 && i->ops[0]->ty == Ty::Ptr && i->ty == Ty::I32) {
                if (!frame) fatal("--pizlo-stack: %s: missing jump frame", f.name.c_str());
                i64 site = next_setjmp++;
                Inst* priv = out().make(Op::Call, Ty::I64, {
                    thread, i->ops[0], get_cap(i->ops[0]), frame, word(site),
                    out().constant(Ty::I32, images.stress)
                });
                priv->callee = images.helper("__pz_setjmp_prep");
                set_operand(i, 0, priv);
                b->append(i);
                on_safepoint();
                return;
            }
            if (g->is_runtime && g->name == "longjmp" && i->ops.size() == 2 && i->ops[0]->ty == Ty::Ptr && i->ops[1]->ty == Ty::I32) {
                Inst* priv = out().make(Op::Call, Ty::I64, {thread, i->ops[0], get_cap(i->ops[0])});
                priv->callee = images.helper("__pz_longjmp_prep");
                set_operand(i, 0, priv);
                b->append(i);
                return;
            }
            if (g->is_runtime) {
                auto it = images.helpers.find("__pz_os_" + g->name);
                if (it != images.helpers.end()) {
                    Function* wrapper = it->second;
                    usize n = i->ops.size();
                    if (n != g->params.size() || n > wrapper->params.size() || i->ty != wrapper->ret_ty)
                        fatal("--pizlo-stack: invalid call to %s", g->name.c_str());
                    bool os_collects = collecting_os(g->name);
                    bool used0 = false;
                    for (usize k = 0; k < n; ++k) {
                        Inst* arg = i->ops[k];
                        if (arg->ty != wrapper->params[k]) fatal("--pizlo-stack: invalid argument to %s", g->name.c_str());
                        if (arg->ty == Ty::Ptr) {
                            Inst* ac = get_cap(arg);
                            // Keep tm output buffer rooted across __pz_gc_ensure_aux in __pz_export_tm.
                            if (os_collects && g->name != "fork" && g->name != "getcwd" && k + 1 == n && !used0)
                                slot_addr(arg, ac, scratch0, used0);
                            add_operand(i, ac);
                        }
                    }
                    Inst* ret = i->ty == Ty::Ptr ? local(8) : nullptr;
                    if (ret) add_operand(i, ret);
                    if (i->ops.size() != wrapper->params.size()) fatal("--pizlo-stack: invalid wrapper for %s", g->name.c_str());
                    i->callee = wrapper;
                    b->append(i);
                    if (used0) write(frame, 16 + 8 * scratch0, zero);
                    if (os_collects) on_safepoint();
                    if (ret) def_cap(i, read(ret));
                    return;
                }
            }
            if (parses_number(i)) {
                // The native parser sees a private copy of the number and a
                // private cursor. Only a checked store can export it to C.
                usize input = number_input(i);
                if (input) {
                    if (i->ops[0]->ty != Ty::Ptr || i->ty != Ty::None) fatal("--pizlo-stack: invalid strtold result");
                    Inst* off = check(i->ops[0], word(16), true);
                    if (images.slots) clear_slots(i->ops[0], off, 16);
                }
                Inst* s = i->ops[input];
                Inst* end = i->ops.size() > 1 ? i->ops[input + 1] : nullptr;
                if (s->ty != Ty::Ptr || (end && end->ty != Ty::Ptr) || i->ops.size() != g->params.size())
                    fatal("--pizlo-stack: invalid numeric conversion");
                Inst* text = out().make(Op::Call, Ty::I64, {get_cap(s), s});
                text->callee = images.helper("__pz_number");
                set_operand(i, input, text);
                if (!end || end->op == Op::Const) { b->append(i); return; }
                Inst* cursor = local(8);
                set_operand(i, input + 1, cursor);
                b->append(i);
                Block* store = f.new_block();
                Block* done = f.new_block();
                out().branch(out().cmp(Op::Ne, end, zero), store, done);
                b = store;
                pointer_store(end, check(end, word(8), true), s);
                write(end, 0, bin(Op::Add, s, bin(Op::Sub, read(cursor), text)));
                out().branch(nullptr, done);
                b = done;
                on_safepoint();
                return;
            }
            if (g->is_runtime && (g->name == "fread" || g->name == "fwrite") && i->ops.size() == 4) {
                stream(i->ops[3]);
                i->callee = images.helper("__pz_file");
                add_operand(i, get_cap(i->ops[0]));
                add_operand(i, out().constant(Ty::I32, g->name == "fread"));
                b->append(i);
                return;
            }
            // The front end emits a straight-line open/output/close sequence.
            // Substitute private storage: the user must never get a pointer
            // to a saved formatter state or supply one of their own.
            if (g->is_runtime && (g->name == "__ftl_sink_open" || g->name == "__ftl_fprint_open")) {
                if (capture || i->ops.size() != (g->name == "__ftl_sink_open" ? 3 : 1))
                    fatal("--pizlo-stack: invalid format opener");
                capture = i;
                save = local(32); // struct __ftl_fprint_save
                out().make(Op::Call, Ty::None, {save})->callee = images.helper("__pz_begin");
                return;
            }
            if (g->is_runtime && (g->name == "__ftl_sink_close" || g->name == "__ftl_fprint_close")) {
                bool sink = g->name == "__ftl_sink_close";
                if (!capture || i->ops.size() != (sink ? 1 : 2) || capture->ops.size() != (sink ? 3 : 1) ||
                    capture->ops[0] != i->ops[0]) fatal("--pizlo-stack: unmatched format close");
                i->ops[0] = save;
                if (sink) {
                    i->callee = images.helper("__pz_finish");
                    add_operand(i, capture->ops[1]);
                    add_operand(i, capture->ops[2]);
                    add_operand(i, get_cap(capture->ops[1]));
                } else i->callee = images.helper("__pz_close_format");
                capture = nullptr;
                b->append(i);
                return;
            }
            // Unwinding below level zero would pop past the native capture stack.
            if (g->is_runtime && g->name == "__ftl_cap_unwind") {
                if (i->ops.size() != 1 || i->ops[0]->ty != Ty::I32) fatal("invalid capture level");
                guard(out().cmp(Op::Ule, i->ops[0], out().constant(Ty::I32, 0x7fffffff)));
                b->append(i);
                return;
            }
            // These runtime routines take only scalars and cannot call back
            // into checked code. Keep pointer-bearing intrinsics out of here.
            if (g->is_runtime && (g->name == "__ftl_out_begin" || g->name == "__ftl_out_end" || g->name == "__ftl_put_char" || g->name == "__ftl_put_i32" ||
                g->name == "__ftl_put_i64" || g->name == "__ftl_put_u64" || g->name == "putchar" ||
                g->name == "__ftl_put_fmt_f64" || g->name == "__ftl_put_fmt_int" || g->name == "__ftl_put_fmt_i32" ||
                g->name == "__ftl_put_fmt_ptr" || g->name == "__ftl_put_fmt_char" || g->name == "__ftl_put_fmt_hexf" ||
                g->name == "__ftl_pad" || g->name == "close" || g->name == "lseek" || g->name == "isatty" ||
                g->name == "inotify_init" || g->name == "inotify_init1" || g->name == "inotify_rm_watch" ||
                g->name == "tcflow" || g->name == "tcflush" ||
                g->name == "setpgid" || g->name == "tcsetpgrp" || g->name == "tcgetpgrp" ||
                g->name == "msgget" || g->name == "semget" || g->name == "endprotoent" || g->name == "endservent" ||
                g->name == "socket" || g->name == "listen" || g->name == "shutdown" ||
                g->name == "__builtin_unreachable" || g->name == "_exit" || g->name == "getpid" || g->name == "getppid" ||
                g->name == "getuid" || g->name == "geteuid" || g->name == "getgid" || g->name == "getegid" ||
                g->name == "seteuid" || g->name == "setegid" ||
                g->name == "setreuid" || g->name == "setregid" || g->name == "setuid" || g->name == "setgid" ||
                g->name == "getpgid" || g->name == "setpgrp" ||
                g->name == "dup" || g->name == "dup2" || g->name == "dup3" || g->name == "umask" || g->name == "S_ISDIR" ||
                g->name == "S_ISLNK" || g->name == "alarm" || g->name == "setpriority" || g->name == "getpriority" ||
                g->name == "major" || g->name == "minor" ||
                g->name == "bswap_16" || g->name == "bswap_32" || g->name == "bswap_64" ||
                g->name == "__ftl_flush" || g->name == "__ftl_flush_synced" || g->name == "__ftl_cap_level" ||
                g->name == "__ftl_before_stderr" ||
                g->name == "__ftl_pure_virtual" || g->name == "__ftl_out_of_memory" || g->name == "__ftl_endl_lazy" ||
                g->name == "__builtin_is_constant_evaluated" || g->name == "__builtin_ctzl" ||
                g->name == "__ftl_throw_point" || g->name.ends_with("::__dcoff_void") ||
                g->name == "clock" || g->name == "difftime" || g->name == "sysconf" || g->name == "usleep" ||
                g->name == "getpgrp" || g->name == "setsid" || g->name == "makedev" || g->name == "fchdir" ||
                g->name == "fdatasync" || g->name == "posix_fallocate" || g->name == "posix_fadvise" || g->name == "getpagesize" ||
                (f.is_runtime && (g->name == "__pz_install" || g->name == "__pz_take" ||
                    g->name == "__pz_go_threaded" || g->name == "__pz_hold_stream" || g->name == "__pz_drop_stream" || g->name == "__pz_next" ||
                    g->name == "__pz_raise" || g->name == "__pz_kill" || g->name == "__pz_sleep" || g->name == "__pz_pause")) ||
                g->name == "__builtin_rotateleft64" || g->name == "__builtin_rotateleft32" ||
                g->name == "htonl" || g->name == "ntohl" || g->name == "htons" || g->name == "ntohs" ||
                g->name == "__builtin_bswap32" || g->name == "__builtin_bswap64" || g->name == "__builtin_bswap16" ||
                g->name == "__builtin_popcount" || g->name == "__builtin_popcountll" ||
                g->name == "fchmod" || g->name == "fchown" ||
                g->name == "ftruncate" || g->name == "fsync" || g->name == "sync" || g->name == "flock" ||
                g->name == "S_ISBLK" || g->name == "S_ISCHR" || g->name == "S_ISSOCK" ||
                g->name == "WIFEXITED" || g->name == "WEXITSTATUS" || g->name == "WIFSIGNALED" || g->name == "WTERMSIG" ||
                g->name == "WIFCONTINUED" || g->name == "WIFSTOPPED" || g->name == "WSTOPSIG" ||
                g->name == "sched_yield" || g->name == "gettid" ||
                g->name == "__ftl_stdc" || g->name == "tzset" ||
                g->name == "S_ISREG" || g->name == "S_ISFIFO" || g->name == "llabs" ||
                g->name == "iswspace" || g->name == "iswprint" || g->name == "__ftl_mb_cur_max" ||
                g->name == "isspace" || g->name == "isdigit" || g->name == "isalpha" || g->name == "isalnum" ||
                g->name == "isupper" || g->name == "islower" || g->name == "toupper" || g->name == "tolower" ||
                g->name == "iswalnum" || g->name == "iswcntrl" || g->name == "iswlower" || g->name == "iswupper" ||
                g->name == "iswalpha" || g->name == "iswdigit" || g->name == "iswctype" ||
                g->name == "iswgraph" || g->name == "iswpunct" || g->name == "iswblank" || g->name == "iswxdigit" ||
                g->name == "btowc" || g->name == "wctob" ||
                g->name == "towlower" || g->name == "towupper" || g->name == "wcwidth" ||
                g->name == "isxdigit" || g->name == "isblank" || g->name == "iscntrl" || g->name == "ispunct" ||
                g->name == "isprint" || g->name == "isgraph" || g->name == "isascii" || g->name == "toascii" ||
                g->name == "__builtin_expect" || g->name == "__builtin_clzll" || g->name == "__builtin_ctzll" ||
                g->name == "__builtin_clzl" || g->name == "__ftl_isinf_sign" ||
                g->name == "__builtin_clz" || g->name == "__builtin_ctz" || g->name == "exit" || g->name == "abort" ||
                g->name == "acos" || g->name == "asin" || g->name == "atan" || g->name == "atan2" ||
                g->name == "ceil" || g->name == "cos" || g->name == "exp" || g->name == "fabs" ||
                g->name == "floor" || g->name == "fmod" || g->name == "ldexp" || g->name == "log" ||
                g->name == "log10" || g->name == "log2" || g->name == "pow" || g->name == "sin" ||
                g->name == "sqrt" || g->name == "tan" || g->name == "cbrtf" || g->name == "trunc" ||
                g->name == "cosh" || g->name == "sinh" || g->name == "tanh" ||
                g->name == "acosh" || g->name == "asinh" || g->name == "atanh" || g->name == "cbrt" ||
                g->name == "copysign" || g->name == "erf" || g->name == "erfc" || g->name == "exp2" ||
                g->name == "expm1" || g->name == "fma" || g->name == "hypot" || g->name == "log1p" ||
                g->name == "nice" || g->name == "fpathconf" || g->name == "sockatmark" ||
                g->name == "tcdrain" || g->name == "tcsendbreak" || g->name == "ualarm" ||
                g->name == "fegetround" || g->name == "fesetround" || g->name == "fdim" ||
                g->name == "ilogb" || g->name == "lgamma" || g->name == "logb" || g->name == "tgamma" ||
                g->name == "lrint" || g->name == "lrintf" || g->name == "roundf" || g->name == "lround" || g->name == "nearbyint" || g->name == "rint" ||
                g->name == "remainder" || g->name == "scalbn" || g->name == "isnormal" ||
                g->name == "isgreater" || g->name == "isgreaterequal" || g->name == "isless" ||
                g->name == "islessequal" || g->name == "islessgreater" || g->name == "isunordered" ||
                g->name == "nextafter" || g->name == "round" ||
                g->name == "isfinite" || g->name == "isnan" || g->name == "isinf" || g->name == "signbit" ||
                g->name == "getchar")) {
                if (i->ty == Ty::Ptr || i->ops.size() != g->params.size())
                    fatal("--pizlo-stack: invalid scalar call to %s", g->name.c_str());
                for (Inst* arg : i->ops) if (arg->ty == Ty::Ptr)
                    fatal("--pizlo-stack: pointer argument to %s", g->name.c_str());
                b->append(i);
                return;
            }
            if (g->is_runtime && ((g->name == "__ftl_put_str" && i->ops.size() == 2) ||
                ((g->name == "read" || g->name == "write" || g->name == "__ftl_write_fd" || g->name == "memcmp") && i->ops.size() == 3))) {
                Inst* p = i->ops[i->ops.size() - 2];
                Inst* n = i->ops.back();
                if (p->ty != Ty::Ptr || n->ty != Ty::I64) fatal("--pizlo-stack: invalid buffer arguments");
                Block* work = f.new_block();
                Block* done = f.new_block();
                auto saved_caps = local_cap;
                out().branch(out().cmp(Op::Ne, n, zero), work, done);
                b = work;
                check(p, n, g->name == "read");
                if (g->name == "memcmp") check(i->ops[0], n, false);
                out().branch(nullptr, done);
                b = done;
                local_cap = std::move(saved_caps);
                if (g->name == "read") {
                    i->callee = images.helper("__pz_read");
                    add_operand(i, get_cap(p));
                }
                b->append(i);
                return;
            }
            if (g->is_runtime && (g->name == "memcpy" || g->name == "memset" || g->name == "memmove")
                && i->ops.size() == 3
                && i->ops[0]->ty == Ty::Ptr && i->ops[2]->ty == Ty::I64
                && (g->name == "memset" || i->ops[1]->ty == Ty::Ptr)) {
                bool fill = g->name == "memset";
                Block* work = f.new_block();
                Block* done = f.new_block();
                auto saved_caps = local_cap;
                out().branch(out().cmp(Op::Ne, i->ops[2], zero), work, done);
                b = work;
                // Skip shadow work for zero bytes. The data operation remains
                // in the join block so its return value dominates all uses.
                bulk(i, fill);
                out().branch(nullptr, done);
                b = done;
                if (!fill && images.slots) on_safepoint();
                else local_cap = std::move(saved_caps);
                b->append(i);
                if (i->ty == Ty::Ptr) def_cap(i, get_cap(i->ops[0]));
                return;
            }
            fatal("--pizlo-stack: %s: unsupported Call @%s", f.name.c_str(), g->name.c_str());
        }
        if (g == images.m.main || i->ops.size() != g->params.size())
            fatal("--pizlo-stack: %s: incompatible call to %s", f.name.c_str(), g->name.c_str());
        // A one-byte fgets writes the terminator without calling fgetc.
        if (g->is_runtime && g->name == "__pz_checked_fgets") stream(i->ops.back());
        add_operand(i, thread);
        add_operand(i, out().offset(depth, 1));
        for (usize k = 0; k < g->params.size(); ++k)
            if (cap_param(*g, k)) add_operand(i, get_cap(i->ops[k]));
        if (g->dispatch_arg >= 0) set_operand(i, g->dispatch_arg, target(i->ops[g->dispatch_arg]));
        Inst* ret = i->ty == Ty::Ptr ? local(8) : nullptr;
        if (ret) add_operand(i, ret);
        b->append(i);
        if (images.collects.contains(g)) on_safepoint();
        if (ret) def_cap(i, read(ret));
    }

    void run(bool optimize) {
        // A worker or a signal handler can revoke an object at a loop poll.
        if (optimize && !images.threaded && !images.sig_deliver) find_loop_bounds();
        if (auto it = images.borrows.find(&f); it != images.borrows.end()) borrowed = it->second;
        is_loop_header.assign(f.blocks.size(), 0);
        for (usize k = 1; k < f.blocks.size(); ++k)
            if (loop_header(f.blocks[k])) is_loop_header[k] = 1;
        if (&f == images.m.main) {
            for (Inst* i : f.blocks[0]->insts)
                if (i->op == Op::Arg && i->imm == 1) main_argv_orig = i;
        }
        bool has_frame = images.collects.contains(&f);
        if (has_frame) {
            find_roots();
            if (images.slots) {
                for (Inst* i : f.blocks[0]->insts)
                    if (i->op == Op::Alloca && !borrowed.contains(i) && i->imm >= 8 &&
                        !images.shadowless.contains(i)) ++num_stack_auxes;
            }
            for (Inst* i : insts_of(f))
                if (i->op == Op::Call && i->callee->is_runtime && i->callee->name == "setjmp" &&
                    i->ops.size() == 1 && i->ops[0]->ty == Ty::Ptr && i->ty == Ty::I32)
                    ++num_setjmps;
            origin_gid = images.make_origin(f.name, u32(num_ptr_slots + num_stack_auxes + num_setjmps),
                                            u32(num_setjmps), u32(num_stack_auxes));
        }

        // Preserve the original argument indices. Only the native entry can
        // import argument storage from the kernel.
        usize original = f.blocks.size();
        for (usize k = 0; k < original; ++k) {
            Block* start = b = f.blocks[k];
            local_cap.clear();
            Vec<Inst*> old;
            old.swap(b->insts);
            BlockList successors = b->succs;
            if (!k) {
                zero = word(0);
                Inst* emp = local(24, 8);
                empty_zero = emp;
                empty_lower = out().offset(emp, 24);
                write(emp, 0, zero);
                write(emp, 8, empty_lower);
                write(emp, 16, word(i64(flag_global | flag_readonly | flag_free)));

                usize next = f.params.size();
                auto hidden = [&] {
                    Inst* a = out().make(Op::Arg, Ty::I64);
                    a->imm = next++;
                    return a;
                };
                Vec<Inst*> args(f.params.size(), zero);
                if (&f != images.m.main) {
                    thread = hidden();
                    depth = hidden();
                    for (usize j = 0; j < f.params.size(); ++j) if (cap_param(f, j)) args[j] = hidden();
                    if (f.ret_ty == Ty::Ptr) result = hidden();
                }

                Inst *argc = nullptr, *argv = nullptr, *envp = nullptr;
                Vec<Inst*> ptr_args;
                Vec<std::pair<Inst*, i64>> allocas;
                for (Inst*& i : old) {
                    if (i->op == Op::Arg) {
                        b->append(i);
                        if (i->ty == Ty::Ptr) {
                            cap[i] = args[i->imm];
                            ptr_args.push_back(i);
                        }
                        if (i->imm == 0) argc = i;
                        if (i->imm == 1) argv = i;
                        if (i->imm == 2) envp = i;
                        i = nullptr;
                    } else if (i->op == Op::Alloca) {
                        allocas.push_back({i, i->imm});
                        i = nullptr;
                    }
                }
                // The startup ABI supplies argv even for main(void).
                if (&f == images.m.main && f.params.empty() && images.helpers.contains("__pz_checked_progname")) {
                    f.params = {Ty::I32, Ty::Ptr};
                    argc = out().make(Op::Arg, Ty::I32);
                    argc->imm = 0;
                    argv = out().make(Op::Arg, Ty::Ptr);
                    argv->imm = 1;
                }
                args_end = b->insts.back();

                if (&f == images.m.main) {
                    thread = out().make(Op::Call, Ty::I64, {});
                    thread->callee = images.helper("__pz_thread_get");
                    depth = word(4);
                    Inst* bss_ptr = zero;
                    if (images.bss_table >= 0) {
                        bss_ptr = out().make(Op::GlobalAddr, Ty::I64);
                        bss_ptr->imm = images.bss_table;
                    }
                    Inst* root_ptr = zero;
                    if (images.root_table >= 0) {
                        root_ptr = out().make(Op::GlobalAddr, Ty::I64);
                        root_ptr->imm = images.root_table;
                    }
                    Inst* gate = zero;
                    if (images.threaded) {
                        gate = out().make(Op::Call, Ty::I64);
                        gate->callee = images.helper("__pz_fugc_gate");
                    }
                    out().make(Op::Call, Ty::None, {
                        thread, bss_ptr, word(i64(images.bss_inits.size())),
                        root_ptr, word(i64(images.init_roots.size())), gate
                    })->callee = images.helper("__pz_init");
                    auto replace_argument = [&](Inst* arg, Inst* copy) {
                        if (!arg) return;
                        cap[copy] = copy;
                        auto replace = [&](Inst* inst) {
                            if (!inst) return;
                            for (usize m = 0; m < inst->ops.size(); ++m)
                                if (inst->ops[m] == arg) set_operand(inst, m, copy);
                        };
                        for (Inst* inst : old) replace(inst);
                        for (usize bj = 1; bj < original; ++bj)
                            for (Inst* inst : f.blocks[bj]->insts) replace(inst);
                        for (auto& [_, la] : invariant)
                            if (la.origin == arg) la.origin = copy;
                    };
                    if (argv) {
                        if (!argc || argc->ty != Ty::I32 || argv->ty != Ty::Ptr || f.params.size() > 3 ||
                            (envp && (envp->ty != Ty::Ptr || !images.environment)))
                            fatal("--pizlo-stack: unsupported main signature");
                        Inst* copy = out().make(Op::Call, Ty::Ptr, {thread, argc, argv});
                        copy->callee = images.helper("__pz_start");
                        replace_argument(argv, copy);
                        if (auto it = images.helpers.find("__pz_checked_progname"); it != images.helpers.end())
                            out().make(Op::Call, Ty::None, {argc, copy, thread, out().offset(depth, 1), copy})->callee = it->second;
                    }
                    if (images.environment) {
                        Inst* copy = out().make(Op::Call, Ty::Ptr, {thread});
                        copy->callee = images.helper("__pz_environment");
                        replace_argument(envp, copy);
                    }
                }

                // __pz_init selects the collector's marking state. Reading the
                // pointer earlier would disable every store barrier in main.
                Inst* mp_addr = out().make(Op::GlobalAddr, Ty::I64);
                mp_addr->imm = images.marking_global;
                marking_ptr = read(mp_addr, 0);
                if (images.threaded) {
                    Inst* gate_addr = out().make(Op::GlobalAddr, Ty::I64);
                    gate_addr->imm = images.gate_global;
                    gate_ptr = read(gate_addr, 0);
                }

                if (has_frame) {
                    i64 total = num_ptr_slots + num_stack_auxes + num_setjmps;
                    frame = local(16 + 8 * total, 8);
                    Inst* orig = out().make(Op::GlobalAddr, Ty::I64);
                    orig->imm = origin_gid;
                    write(frame, 8, orig);
                    if (total <= 4) {
                        for (i64 s = 0; s < total; ++s) write(frame, 16 + 8 * s, zero);
                    } else {
                        words(zero, word(total * 8), [&](Inst* pos) { write(bin(Op::Add, frame, pos), 16, zero); });
                    }
                    // Push frame onto thread->top_frame (offset 16).
                    write(frame, 0, read(thread, 16));
                    write(thread, 16, frame);
                    // Store incoming rooted pointer arguments before any safepoint.
                    for (Inst* i : ptr_args)
                        if (root_slot.contains(i))
                            def_cap(i, cap[i]);
                }

                if (!borrowed.empty()) {
                    scope = local(16, 8); // struct __pz_scope
                    out().make(Op::Call, Ty::None, {scope, thread, word(i64(borrowed.size())), out().constant(Ty::I32, images.stress)})
                        ->callee = images.helper("__pz_enter");
                    on_safepoint();
                }

                for (auto [a, sz] : allocas) {
                    if (borrowed.contains(a)) {
                        u64 align = max<u64>(16, a->align());
                        Inst* slot = out().offset(frame, 16 + 8 * root_slot.at(a));
                        a->set_op(Op::Call);
                        a->imm = 0;
                        a->set_align(1);
                        a->callee = images.helper("__pz_borrow");
                        add_operand(a, thread);
                        add_operand(a, word(sz));
                        add_operand(a, word(i64(align)));
                        add_operand(a, depth);
                        add_operand(a, scope);
                        add_operand(a, slot);
                        add_operand(a, local(40, 8)); // struct __pz_handler
                        b->append(a);
                        on_safepoint();
                        def_cap(a, a);
                    } else {
                        allocation(a, sz);
                    }
                }
            }

            // Emit leading Phis first so all Phis stay contiguous at the start
            // of the block, then store rooted Phis and emit loop pollcheck.
            usize idx = 0;
            Vec<Inst*> ptr_phis;
            while (idx < old.size() && (!old[idx] || old[idx]->op == Op::Phi)) {
                Inst* i = old[idx++];
                if (!i) continue;
                b->append(i);
                if (i->ty == Ty::Ptr) {
                    cap[i] = out().make(Op::Phi, Ty::I64);
                    joins.push_back(i);
                    ptr_phis.push_back(i);
                }
            }
            for (Inst* phi : ptr_phis) {
                if (auto it = root_slot.find(phi); it != root_slot.end()) {
                    write(frame, 16 + 8 * it->second, cap[phi]);
                    local_cap[phi] = cap[phi];
                }
            }
            if (is_loop_header[k] && frame) {
                Inst* st = out().load(Ty::I8, Ty::I8, out().offset(thread, 8));
                Inst* st32 = out().make(Op::ZExt, Ty::I32, {st});
                Inst* gc_need = out().make(Op::And, Ty::I32, {st32, out().constant(Ty::I32, 14)});
                if (images.threaded) gc_need = out().make(Op::Or, Ty::I32, {gc_need, out().load(Ty::I32, Ty::I32, gate_ptr)});
                Inst* masked = gc_need;
                Inst* sig_addr = nullptr;
                if (images.sig_deliver && images.pending_global >= 0 && &f != images.sig_deliver) {
                    sig_addr = out().make(Op::GlobalAddr, Ty::I64);
                    sig_addr->imm = images.pending_global;
                    masked = out().make(Op::Or, Ty::I32, {masked, out().load(Ty::I32, Ty::I32, sig_addr)});
                }
                Inst* need = out().cmp(Op::Ne, masked, out().constant(Ty::I32, 0));
                Block* slow = f.new_block();
                slow->cold = true;
                Block* cont = f.new_block();
                out().branch(need, slow, cont);
                b = slow;
                if (sig_addr) {
                    Block* do_gc = f.new_block();
                    Block* check_sig = f.new_block();
                    Block* do_sig = f.new_block();
                    out().branch(out().cmp(Op::Ne, gc_need, out().constant(Ty::I32, 0)), do_gc, check_sig);
                    b = do_gc;
                    Inst* orig = out().make(Op::GlobalAddr, Ty::I64);
                    orig->imm = origin_gid;
                    out().make(Op::Call, Ty::None, {thread, orig})
                        ->callee = images.helper(images.threaded ? "__pz_fugc_poll" : "__pz_gc_poll");
                    out().branch(nullptr, check_sig);
                    b = check_sig;
                    Inst* sig_flag = out().load(Ty::I32, Ty::I32, sig_addr);
                    out().branch(out().cmp(Op::Ne, sig_flag, out().constant(Ty::I32, 0)), do_sig, cont);
                    b = do_sig;
                    out().make(Op::Call, Ty::None, {thread, out().offset(depth, 1)})->callee = images.sig_deliver;
                    out().branch(nullptr, cont);
                } else {
                    Inst* orig = out().make(Op::GlobalAddr, Ty::I64);
                    orig->imm = origin_gid;
                    out().make(Op::Call, Ty::None, {thread, orig})
                        ->callee = images.helper(images.threaded ? "__pz_fugc_poll" : "__pz_gc_poll");
                    out().branch(nullptr, cont);
                }
                b = cont;
                on_safepoint();
            }

            for (; idx < old.size(); ++idx) {
                Inst* i = old[idx];
                if (!i) continue;
                switch (i->op) {
                    case Op::Arg: case Op::Alloca: continue;
                    case Op::Call: call(i); continue;
                    case Op::MemCopy: bulk(i, false); break;
                    case Op::Load: case Op::Store: access(i); continue;
                    case Op::GlobalAddr: {
                        i32 gid = i32(i->imm);
                        u32 hoff = images.wrap_global(gid);
                        Inst* raw = out().make(Op::GlobalAddr, Ty::I64);
                        raw->imm = gid;
                        i->set_op(Op::Add);
                        i->imm = 0;
                        i->set_align(1);
                        add_operand(i, raw);
                        add_operand(i, word(hoff));
                        b->append(i);
                        cap[i] = i;
                        known_size[i] = images.glob_orig_size[gid];
                        const Global& g = images.m.globals[gid];
                        if (images.glob_ro[gid]) known_ro.insert(i);
                        if (g.code_token) code_token_id[i] = images.code_ids[gid];
                        continue;
                    }
                    case Op::StrAddr: {
                        i32 sidx = i32(i->imm);
                        i32 sg = images.wrap_string(sidx);
                        Inst* raw = out().make(Op::GlobalAddr, Ty::I64);
                        raw->imm = sg;
                        i->set_op(Op::Add);
                        i->imm = 0;
                        i->set_align(1);
                        add_operand(i, raw);
                        add_operand(i, word(16));
                        b->append(i);
                        cap[i] = i;
                        known_size[i] = i64(images.m.strings[sidx].size() + 1);
                        known_ro.insert(i);
                        continue;
                    }
                    case Op::Ret:
                        if (result) write(result, 0, transfer_ret(get_cap(i->ops[0])));
                        if (scope) out().make(Op::Call, Ty::None, {scope})->callee = images.helper("__pz_leave");
                        if (frame) write(thread, 16, read(frame, 0));
                        break;
                    case Op::Syscall: {
                        AsmOp kind = asm_kind(i);
                        if (kind == AsmOp::Trap && i->ops.empty()) break;
                        if (kind == AsmOp::Barrier && i->ty == Ty::I64) break;
                        if (kind == AsmOp::Mfence && i->ops.empty() && i->ty == Ty::I64) break;
                        if (kind == AsmOp::ConstantP) break;
                        if ((kind == AsmOp::CpuidAB || kind == AsmOp::CpuidCD) && i->ops.size() == 2) break;
                        if (atomic_access(i)) {
                            access(i);
                            continue;
                        }
                        fatal("--pizlo-stack: %s: unsupported %s kind %d", f.name.c_str(), op_name(i->op), int(kind));
                    }
                    case Op::VMem:
                        // Discard speculative cache hints. Their addresses may be out of bounds.
                        if (is_prefetch(i)) continue;
                        fatal("--pizlo-stack: %s: unsupported %s", f.name.c_str(), op_name(i->op));
                    default: break;
                }
                b->append(i);
                if (i->ty != Ty::Ptr) continue;
                switch (i->op) {
                    case Op::Const: case Op::IntToPtr: cap[i] = zero; break;
                    case Op::Add: case Op::Sub:
                        i->drop_ub_flags();
                        cap[i] = get_cap(i->ops[0]);
                        break;
                    case Op::Select:
                        def_cap(i, out().select(i->ops[0], get_cap(i->ops[1]), get_cap(i->ops[2])));
                        break;
                    default: fatal("--pizlo-stack: %s: unsupported %s", f.name.c_str(), op_name(i->op));
                }
            }
            if (capture) fatal("--pizlo-stack: format output crosses a block boundary");
            if (b != start) {
                b->succs = successors;
                for (Block* s : successors) s->preds.replace(start, b);
            }
        }
        // Loop backedges can name pointers defined after their phi. Reload
        // rooted incoming values at the end of each predecessor so capabilities
        // rewritten at safepoints inside the predecessor propagate across joins.
        for (Inst* phi : joins) {
            for (usize n = 0; n < phi->ops.size(); ++n) {
                Block* pred = phi->block->preds[n];
                add_operand(cap[phi], get_cap_at(IRBuilder(f).before_terminator(pred), phi->ops[n]));
            }
        }
    }
};
}

static void pizlo_stack(Module& m, bool stress, bool optimize, bool object_mode = false) {
    // The lowerer's cached load locations point into blocks we split below.
    m.global_uses_ready = false;
    usize orig_globals = m.globals.size();
    Pizlo::Images images{
        m, false, orig_globals,
        Vec<u32>(orig_globals, 0), Vec<i64>(orig_globals, 0), Vec<u8>(orig_globals, 0), Vec<i64>(orig_globals, 0),
        Vec<i32>(m.strings.size(), -1), {}, {}, -1, -1, -1, -1, -1, -1, stress
    };
    for (usize i = 0; i < orig_globals; ++i) {
        if (m.globals[i].name == "__pz_marking_ptr") images.marking_global = i32(i);
        else if (m.globals[i].name == "__pz_gate_ptr") images.gate_global = i32(i);
        else if (m.globals[i].name == "__pz_stack_lo") images.stack_lo_global = i32(i);
        else if (m.globals[i].name == "__pz_stack_size") images.stack_size_global = i32(i);
        else if (m.globals[i].name == "__pz_pending_any") images.pending_global = i32(i);
    }
    Vec<int> cxx_slots;
    for (auto& g : m.globals) cxx_slots.push_back(Pizlo::Images::cxx_tls(g));
    if (images.marking_global < 0 || images.stack_lo_global < 0 || images.stack_size_global < 0)
        fatal("--pizlo-stack: missing runtime state globals");
    for (Function* f : m.funcs)
        if (f->is_runtime && !f->user_body && f->name.starts_with("__pz_")) images.helpers[f->name] = f;
    // Other wrappers can pull in the delivery routine, but only these two
    // register the native handler that sets __pz_pending_any. Without them
    // loop polls need only check the collector.
    if (!optimize || images.helpers.contains("__pz_checked_signal") || images.helpers.contains("__pz_checked_sigaction")) {
        if (auto it = images.helpers.find("__pz_checked_deliver"); it != images.helpers.end())
            images.sig_deliver = it->second;
    }
    images.threaded = images.helpers.contains("__pz_checked_worker");
    m.shared_memory = images.threaded;
    if (images.threaded && !object_mode) fatal("pthread_create requires --pizlo-object and ftlc-ptr-link fugc");
    if (images.threaded) {
        images.adapt_libc();
        // A function never moves to another worker, so it can reuse the address.
        images.helper("__pz_fugc_tls")->attrs |= FnAttr::Const;
    }

    // FTLC emits these leaves for both the C++ prelude and user code. Keep
    // their scalar ABI only when the generated body is independent of memory.
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f) || (f->name != "__ftl_throw_point" && !f->name.ends_with("::__dcoff_void"))) continue;
        promote_allocas(*f);
        bool scalar = !f->naked_asm && f->fnptr_table.empty() && f->ret_ty != Ty::Ptr;
        for (Ty t : f->params) if (t == Ty::Ptr) scalar = false;
        for (Inst* i : insts_of(*f))
            if (i->ty == Ty::Ptr || i->op == Op::Call || i->op == Op::Syscall || i->op == Op::VMem ||
                i->op == Op::Load || i->op == Op::Store || i->op == Op::MemCopy) scalar = false;
        if (scalar) f->is_runtime = f->c_runtime = true;
    }

    UnorderedMap<Function*, usize> uses;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) {
            for (Function* g : f->fnptr_table)
                if (g && Pizlo::checked(g)) fatal("--pizlo-stack: native callback into %s", g->name.c_str());
            for (Inst* i : insts_of(*f))
                if (i->op == Op::Call && Pizlo::checked(i->callee))
                    fatal("--pizlo-stack: %s: native callback into %s", f->name.c_str(), i->callee->name.c_str());
            continue;
        }
        if (!f->fnptr_table.empty() || f->naked_asm)
            fatal("--pizlo-stack: %s: unsupported control transfer", f->name.c_str());
        // Run user callbacks on the checked side of the ABI, before libc
        // flushes streams. Insert the calls before computing live roots.
        if (auto it = images.helpers.find("__pz_checked_run_exits"); it != images.helpers.end()) {
            Vec<Inst*> exits;
            for (Inst* i : insts_of(*f))
                if ((f == m.main && i->op == Op::Ret) || (i->op == Op::Call && i->callee->is_runtime &&
                    !i->callee->user_body && i->callee->name == "exit")) exits.push_back(i);
            for (Inst* i : exits) IRBuilder(*f).before(i).make(Op::Call, Ty::None)->callee = it->second;
        }
        verify_ptr(*f);
        if (optimize && !f->calls_setjmp) Pizlo::scalar_copies(*f);
        promote_allocas(*f);
        compute_rpo(*f);
        bool reads_arg = false, writes_or_calls = false;
        for (Inst* i : insts_of(*f)) {
            // The builtin casts its address to a machine word. Recover the
            // pointer before liveness analysis, never through an integer round trip.
            if (Pizlo::atomic_access(i) && i->ops[1]->op == Op::PtrToInt)
                set_operand(i, 1, i->ops[1]->ops[0]);
            if (i->op == Op::Load && i->ops[0]->op == Op::Arg) reads_arg = true;
            if (i->op == Op::Store || i->op == Op::MemCopy || i->op == Op::Call || is_asm(i, AsmOp::AtomicStore))
                writes_or_calls = true;
            if (i->op != Op::Call) continue;
            Function* g = i->callee;
            if (g->is_runtime && !g->user_body) {
                StringView name = g->name;
                if (name == "__ftl_memeq32" || name == "__ftl_memeq_long") name = "__ftl_memeq";
                // The aligned helper passes the low bit of the element size.
                // The checked allocator extracts that same bit again.
                if (name == "__ftl_vec_alloc_aligned") name = "__ftl_vec_alloc";
                auto it = images.helpers.find(pizlo_libc(name));
                if (it != images.helpers.end()) i->callee = it->second;
            }
            if (optimize && !i->callee->is_runtime) ++uses[i->callee];
        }
        // Generic checks inflate a reader's cost before FTLC sees its caller's
        // constant bounds. Let the native inliner use its loop hint budget.
        if (optimize && !f->is_runtime && reads_arg && !writes_or_calls) f->declared_inline = true;
        verify_ptr(*f);
        images.slots |= f->calls_setjmp || any_inst(*f, [](const Inst* i) {
            return i->mem == Ty::Ptr ||
                   (is_asm(i, AsmOp::AtomicLoad) && i->ty == Ty::Ptr) ||
                   Pizlo::atomic_pointer_store(i) ||
                   Pizlo::exports_cursor(i);
        });
        // Register packing would separate an aggregate from its shadow.
        f->arg_pieces.clear();
        f->reg_ret = false;
        f->attrs &= ~(FnAttr::Pure | FnAttr::Const);
        f->restrict_params.clear();
        f->deref_params.clear();
    }
    // A helper that fills a caller's local can hide a promotable slot. Inline
    // before instrumentation, but never extend a callee allocation's lifetime.
    // Leave target-specific decisions to FTLC's normal inliner.
    if (optimize) for (Function* f : m.funcs) {
        if (!Pizlo::checked(f) || f->is_runtime || f->low_isa || f->no_popcnt) continue;
        Vec<Inst*> calls;
        for (Inst* i : insts_of(*f)) {
            if (i->op != Op::Call) continue;
            Function* g = i->callee;
            // Expose a constant comparator before lowering the search loop.
            // The signature switch still decides which IDs match.
            bool search = g->is_runtime && g->name == "__pz_checked_bsearch" && i->ops.size() == 5 &&
                          i->ops.back()->op == Op::GlobalAddr && m.globals[i->ops.back()->imm].code_token;
            if (!search && (g->is_runtime || uses[g] != 1 || g->ret_ty != Ty::None)) continue;
            // Keep dispatcher calls intact until their targets are decoded.
            if (g == f || g == m.main || g->calls_setjmp || g->dispatch_arg >= 0 || !Pizlo::checked(g) ||
                g->raises_isa || g->avx512_target || (g->attrs & FnAttr::NoInline) ||
                i->ops.size() != g->params.size() ||
                any_inst(*g, [](const Inst* v) { return v->op == Op::Alloca || v->ty == Ty::V512 ||
                    (v->op == Op::Call && v->callee->is_runtime && v->callee->name == "__ftl_alloca"); }) ||
                !any_inst(*g, [](const Inst* v) { return v->op == Op::Ret; })) continue;
            if (search || any_of(i->ops, [](Inst* arg) { return arg->op == Op::Alloca; })) calls.push_back(i);
        }
        if (calls.empty()) continue;
        inline_call_sites(*f, calls);
        compute_rpo(*f);
        promote_allocas(*f);
        verify_ptr(*f);
    }

    // Trace escaping allocas and capturing pointer parameters across checked
    // functions. Locals that only flow to non-capturing calls stay on the C
    // stack; escaping locals use revocable heap borrows via __pz_borrow.
    UnorderedMap<Function*, Vec<u8>> captures;
    UnorderedMap<Function*, Vec<Function*>> callers;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) continue;
        captures[f].assign(f->params.size(), 0);
        for (Inst* i : insts_of(*f))
            if (i->op == Op::Call) callers[i->callee].push_back(f);
    }
    auto trace_back = [](Inst* start, auto&& hit) {
        Vec<Inst*> stack{start};
        UnorderedSet<Inst*> seen;
        while (!stack.empty()) {
            Inst* v = take_back(stack);
            if (!seen.insert(v).second) continue;
            if (v->op == Op::Alloca || v->op == Op::Arg) {
                hit(v);
                continue;
            }
            if (v->op == Op::Add || v->op == Op::Sub || v->op == Op::Phi) {
                for (Inst* op : v->ops)
                    if (op->ty == Ty::Ptr) stack.push_back(op);
            } else if (v->op == Op::Select) {
                for (usize j = 1; j < v->ops.size(); ++j)
                    if (v->ops[j]->ty == Ty::Ptr) stack.push_back(v->ops[j]);
            } else if (v->op == Op::Call && v->callee->is_runtime && !v->callee->user_body &&
                       (v->callee->name == "memcpy" || v->callee->name == "memmove" || v->callee->name == "memset")) {
                // These return their destination with its capability.
                stack.push_back(v->ops[0]);
            }
        }
    };
    auto runtime_non_capturing = [&](const Inst* i) {
        const Function* g = i->callee;
        if (!g->is_runtime || g->user_body) return false;
        const auto& n = g->name;
        if (n == "read" || n == "write" || n == "memcmp" || n == "memcpy" || n == "memset" ||
            n == "memmove" || n == "fread" || n == "fwrite" || n == "free" || n == "realloc" ||
            n == "setjmp" || n == "longjmp" || n == "__ftl_put_str" ||
            n == "__ftl_sink_open" || n == "__ftl_sink_close" ||
            n == "__ftl_fprint_open" || n == "__ftl_fprint_close" ||
            n == "fclose" || n == "fflush" || n == "feof" || n == "ferror" ||
            n == "fgetc" || n == "fputc" || n == "ungetc" || n == "getc" || n == "putc" ||
            n == "fileno" || n == "clearerr" || n == "rewind" || n == "ftell" || n == "fseek")
            return true;
        if (i->ty != Ty::Ptr && images.helpers.contains("__pz_os_" + n)) return true;
        return false;
    };
    auto resolve_dispatch = [&](const Inst* i) -> Function* {
        Function* g = i->callee;
        if (g->dispatch_arg < 0 || usize(g->dispatch_arg) >= i->ops.size()) return nullptr;
        const Inst* tok = i->ops[g->dispatch_arg];
        if (tok->op != Op::GlobalAddr || tok->imm < 0 || usize(tok->imm) >= m.globals.size()) return nullptr;
        const Global& gl = m.globals[tok->imm];
        if (!gl.code_token || gl.data.size() < sizeof(i64)) return nullptr;
        i64 id = 0;
        std::memcpy(&id, gl.data.data(), sizeof id);
        auto call_in = [&](Block* tgt) -> Function* {
            for (Inst* s : tgt->insts) {
                if (s->op == Op::Call && captures.contains(s->callee) &&
                    s->callee->params.size() + 1 == i->ops.size())
                    return s->callee;
            }
            return nullptr;
        };
        for (Block* blk : g->blocks) {
            if (blk->insts.empty()) continue;
            Inst* term = blk->insts.back();
            if (term->op == Op::Switch) {
                for (auto [c, end] = switch_cases(*g, term); c != end; ++c) {
                    if (c->lo != id || c->hi != id || c->succ >= blk->succs.size()) continue;
                    return call_in(blk->succs[c->succ]);
                }
            } else if (term->op == Op::CondBr && blk->succs.size() == 2 && term->ops.size() >= 1) {
                Inst* cond = term->ops[0];
                if (cond->op == Op::Eq && cond->ops.size() == 2) {
                    Inst* a = cond->ops[0];
                    Inst* b = cond->ops[1];
                    if (b->op == Op::Arg && a->op == Op::Const) std::swap(a, b);
                    if (a->op == Op::Arg && a->imm == g->dispatch_arg && b->op == Op::Const && b->imm == id)
                        return call_in(blk->succs[0]);
                }
            }
        }
        return nullptr;
    };
    // Ensure constant-target dispatchers propagate target capture summaries back to callers.
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) continue;
        for (Inst* i : insts_of(*f))
            if (i->op == Op::Call)
                if (Function* t = resolve_dispatch(i))
                    callers[t].push_back(f);
    }
    auto call_arg_captures = [&](const Inst* i, usize k) -> bool {
        Function* g = i->callee;
        if (g->dispatch_arg >= 0) {
            if (Function* t = resolve_dispatch(i)) {
                if (k == usize(g->dispatch_arg)) return false;
                usize tk = k < usize(g->dispatch_arg) ? k : k - 1;
                const auto& tcap = captures[t];
                return tk >= tcap.size() || tcap[tk];
            }
            return true;
        }
        auto it = captures.find(g);
        return (it == captures.end()) || (k >= it->second.size()) || it->second[k];
    };
    // An argument may need a shadow without escaping: a callee can write
    // through it. Propagate this separate effect back over the same call graph.
    UnorderedMap<Function*, Vec<u8>> shadow_args;
    UnorderedSet<Inst*> needs_shadow;
    if (optimize && images.slots)
        for (auto& [fn, params] : captures) shadow_args[fn].assign(params.size(), 0);
    Vec<Function*> cap_work;
    UnorderedSet<Function*> in_cap_work;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) continue;
        cap_work.push_back(f);
        in_cap_work.insert(f);
    }
    while (!cap_work.empty()) {
        Function* f = take_back(cap_work);
        in_cap_work.erase(f);
        auto& fcap = captures[f];
        bool changed = false;
        auto require_shadow = [&](Inst* root) {
            if (root->op == Op::Alloca) needs_shadow.insert(root);
            else if (root->op == Op::Arg && !shadow_args[f][root->imm]) {
                shadow_args[f][root->imm] = 1;
                changed = true;
            }
        };
        auto mark = [&](Inst* root) {
            if (root->op == Op::Arg && usize(root->imm) < fcap.size() && !fcap[root->imm]) {
                fcap[root->imm] = 1;
                changed = true;
            }
        };
        for (Inst* i : insts_of(*f)) {
            if (optimize && images.slots) {
                // Only follow addresses through operations understood by
                // trace_back. A stored or returned address can acquire aliases
                // we cannot follow. Treat opaque calls and atomics likewise.
                if (i->op == Op::Call) {
                    auto it = shadow_args.find(i->callee);
                    for (usize k = 0; k < i->ops.size(); ++k) {
                        if (i->ops[k]->ty != Ty::Ptr) continue;
                        if (it == shadow_args.end() || k >= it->second.size() || it->second[k])
                            trace_back(i->ops[k], require_shadow);
                    }
                } else if (i->op == Op::MemCopy || i->op == Op::Syscall || i->op == Op::Ret ||
                           (i->op == Op::Store && i->mem == Ty::Ptr)) {
                    for (Inst* v : i->ops) if (v->ty == Ty::Ptr) trace_back(v, require_shadow);
                }
            }
            if (i->op == Op::Store && i->mem == Ty::Ptr && i->ops.size() >= 2)
                trace_back(i->ops[1], mark);
            else if (Pizlo::atomic_pointer_store(i))
                trace_back(i->ops[2], mark);
            else if (i->op == Op::Ret && !i->ops.empty() && i->ops[0]->ty == Ty::Ptr)
                trace_back(i->ops[0], mark);
            else if (i->op == Op::Call) {
                if (Pizlo::parses_number(i)) {
                    if (Pizlo::exports_cursor(i)) trace_back(i->ops[Pizlo::number_input(i)], mark);
                    continue;
                }
                if (runtime_non_capturing(i)) continue;
                for (usize k = 0; k < i->ops.size(); ++k) {
                    if (i->ops[k]->ty != Ty::Ptr) continue;
                    if (call_arg_captures(i, k)) trace_back(i->ops[k], mark);
                }
            }
        }
        if (changed) {
            for (Function* caller : callers[f]) {
                if (in_cap_work.insert(caller).second) cap_work.push_back(caller);
            }
        }
    }

    // Wrap every global and string reachable from checked code and propagate
    // safepoints (allocations, collections, aux allocations, loop pollchecks)
    // backwards across the closed checked call graph.
    if ((m.main && m.main->params.size() == 3) || images.helpers.contains("__pz_os_setenv") ||
        images.helpers.contains("__pz_os_unsetenv") || images.helpers.contains("__pz_os_clearenv"))
        for (usize j = 0; j < orig_globals; ++j)
            if (m.globals[j].runtime_data && m.globals[j].name == "environ") images.wrap_global(i32(j));
    Vec<Function*> work;
    auto seed = [&](Function* fn) {
        if (images.collects.insert(fn).second) work.push_back(fn);
    };
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) continue;
        auto& fborrows = images.borrows[f];
        auto borrow = [&](Inst* root) {
            if (root->op == Op::Alloca) fborrows.insert(root);
        };
        if (f->calls_setjmp) seed(f);
        for (usize k = 1; k < f->blocks.size(); ++k)
            if (loop_header(f->blocks[k])) seed(f);
        for (Inst* i : insts_of(*f)) {
            if (i->op == Op::GlobalAddr) images.wrap_global(i32(i->imm));
            else if (i->op == Op::StrAddr) images.wrap_string(i32(i->imm));
            if (is_asm(i, AsmOp::AtomicLoad) && i->ty == Ty::Ptr) images.boxes = object_mode;
            if (i->op == Op::Store && i->mem == Ty::Ptr) {
                seed(f);
                if (i->ops.size() >= 2) trace_back(i->ops[1], borrow);
            } else if (Pizlo::atomic_pointer_store(i)) {
                images.boxes = object_mode;
                seed(f);
                trace_back(i->ops[2], borrow);
            } else if (i->op == Op::MemCopy && images.slots) {
                seed(f);
            } else if (i->op == Op::Ret && !i->ops.empty() && i->ops[0]->ty == Ty::Ptr) {
                trace_back(i->ops[0], borrow);
            }
            if (i->op != Op::Call) continue;
            Function* g = i->callee;
            if (g->is_runtime && !g->user_body) {
                const auto& name = g->name;
                if (images.waits(g)) seed(f);
                if (name == "malloc" || name == "calloc" || name == "realloc" || name == "aligned_alloc" ||
                    name == "__ftl_alloca" || Pizlo::required_alloc(name) ||
                    name == "__ftlc_collect" || name == "setjmp" || name.starts_with("__pz_fugc_") || Pizlo::collecting_os(name))
                    seed(g);
                if (images.slots && (name == "memcpy" || name == "memmove")) seed(f);
                if (Pizlo::exports_cursor(i)) {
                    seed(f);
                    trace_back(i->ops[Pizlo::number_input(i)], borrow);
                }
            }
            if (!runtime_non_capturing(i) && !Pizlo::parses_number(i)) {
                for (usize k = 0; k < i->ops.size(); ++k) {
                    if (i->ops[k]->ty != Ty::Ptr) continue;
                    if (call_arg_captures(i, k)) trace_back(i->ops[k], borrow);
                }
            }
        }
        if (optimize && images.slots)
            for (Inst* a : f->blocks[0]->insts)
                if (a->op == Op::Alloca && !fborrows.contains(a) && !needs_shadow.contains(a))
                    images.shadowless.insert(a);
        if (!fborrows.empty()) seed(f);
    }
    while (!work.empty())
        for (Function* caller : callers[take_back(work)])
            seed(caller);
    // Even a non-collecting call can free an alias. Remove every function
    // that can reach native code, including through recursive dispatchers.
    if (optimize && !images.threaded && !images.sig_deliver) {
        for (auto& [fn, params] : captures)
            if (!images.collects.contains(fn)) images.stable_bounds.insert(fn);
        for (auto& [callee, sites] : callers)
            if (!images.stable_bounds.contains(callee)) work.push_back(callee);
        while (!work.empty())
            for (Function* caller : callers.at(take_back(work)))
                if (images.stable_bounds.erase(caller) && callers.contains(caller)) work.push_back(caller);
    }
    images.build_init_tables();

    // Promotion can leave cycles of phis that only feed each other. Keeping
    // them would allocate dead frame slots at every safepoint. Keep all
    // non-phis: even an unused load still needs its check.
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f) || !images.collects.contains(f)) continue;
        InstMap<u8> live(*f);
        Vec<Inst*> pending;
        auto mark_inputs = [&](Inst* i) {
            for (Inst* v : i->ops) if (v->op == Op::Phi && !live[v]) {
                live[v] = 1;
                pending.push_back(v);
            }
        };
        for (Inst* i : insts_of(*f)) if (i->op != Op::Phi) mark_inputs(i);
        while (!pending.empty()) mark_inputs(take_back(pending));
        for (Block* b : f->blocks)
            b->erase_if([&](Inst* i) { return i->op == Op::Phi && !live[i]; });
    }

    for (Function* f : m.funcs)
        if (Pizlo::checked(f)) Pizlo::Pass{images, *f}.run(optimize);

    // Check the actual native call graph after replacing the C++ allocation
    // helpers. The original vector and string bodies still exist in the module,
    // but only reachable calls can mix FTLC allocations with the host's free.
    if (images.threaded) {
        UnorderedSet<Function*> seen;
        Vec<Function*> todo{m.main, images.helper("__pz_checked_worker"), images.helper("__pz_flush_atexit")};
        while (!todo.empty()) {
            Function* f = take_back(todo);
            if (!f || !seen.insert(f).second) continue;
            for (Function* g : f->fnptr_table) todo.push_back(g);
            for (Inst* i : insts_of(*f)) if (i->op == Op::Call) {
                Function* g = i->callee;
                const auto& n = g->name;
                if (g->is_runtime && !g->user_body && (Pizlo::required_alloc(n) || n == "aligned_alloc" || n == "malloc_usable_size"))
                    fatal("--pizlo-object: %s: unsupported threaded call to %s", f->name.c_str(), n.c_str());
                todo.push_back(g);
            }
        }
    }

    // Shift references to wrapped globals inside unchecked runtime code and
    // unchecked globals so both checked and unchecked code see the same payload.
    for (usize idx = 0; idx < orig_globals; ++idx) {
        if (images.glob_hdr_off[idx]) continue;
        for (auto& r : m.globals[idx].relocs)
            if (r.global_index >= 0 && usize(r.global_index) < orig_globals && images.glob_hdr_off[r.global_index])
                r.addend += i64(images.glob_hdr_off[r.global_index]);
    }
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) {
            for (Block* blk : f->blocks) {
                for (usize idx = 0; idx < blk->insts.size(); ++idx) {
                    Inst* i = blk->insts[idx];
                    if (i->op == Op::GlobalAddr && i->imm >= 0 &&
                        usize(i->imm) < orig_globals && images.glob_hdr_off[i->imm]) {
                        i32 gid = i32(i->imm);
                        u32 hoff = images.glob_hdr_off[gid];
                        IRBuilder ib = IRBuilder(*f).at(blk, idx);
                        Inst* raw = ib.make(Op::GlobalAddr, Ty::I64);
                        raw->imm = gid;
                        Inst* off = ib.constant(Ty::I64, i64(hoff));
                        i->set_op(Op::Add);
                        i->imm = 0;
                        i->set_align(1);
                        add_operand(i, raw);
                        add_operand(i, off);
                    }
                }
            }
        }
        if (Pizlo::checked(f) && f != m.main) {
            usize extra = 2 + (f->ret_ty == Ty::Ptr);
            for (usize k = 0; k < f->params.size(); ++k) extra += Pizlo::cap_param(*f, k);
            f->params.resize(f->params.size() + extra, Ty::I64);
        }
        if (f->ret_ty == Ty::Ptr) f->ret_ty = Ty::I64;
        for (Ty& t : f->params) if (t == Ty::Ptr) t = Ty::I64;
        Replacer casts(*f);
        for (Inst* i : insts_of(*f)) {
            if (i->ty == Ty::Ptr) i->ty = Ty::I64;
            if (i->mem == Ty::Ptr) i->mem = Ty::I64;
            if (i->op == Op::PtrToInt || i->op == Op::IntToPtr) {
                casts.set(i, i->ops[0]);
                kill(i);
            }
        }
        if (!casts.to.empty()) casts.apply(*f, true);
        if (Pizlo::checked(f)) {
            compute_rpo(*f);
            compute_dominators(*f);
            verify(*f);
            verify_dominance(*f, "stack checks");
        }
    }
    if (object_mode) {
        // The host owns %fs. Redirect runtime TLS and stack bookkeeping to
        // the shim before dropping FTLC's standalone TLS layout.
        if (images.threaded) {
            Vec<i64> offsets(orig_globals, -1);
            i64 next = 64;
            for (usize j = 0; j < orig_globals; ++j) {
                auto& g = m.globals[j];
                if (g.name == "__pz_stack_lo") offsets[j] = 0;
                else if (g.name == "__pz_stack_size") offsets[j] = 8;
                else if (g.runtime_data && g.name == "errno") offsets[j] = images.glob_hdr_off[j] ? 16 : 32;
                else if (cxx_slots[j] >= 0 && images.glob_hdr_off[j]) offsets[j] = cxx_slots[j];
                else if (g.tls || g.name == "__pz_top" || g.name == "__pz_alloca_top") {
                    next = (next + g.align - 1) & -i64(g.align);
                    offsets[j] = next;
                    next += g.size;
                }
            }
            if (next > 65536) fatal("ftlc: runtime TLS exceeds 64 KiB");
            // A new constant moves the instructions behind it. An iterator would
            // stop early and leave workers sharing the last addresses of a block.
            for (Function* f : m.funcs) for (Block* b : f->blocks) for (usize k = 0; k < b->insts.size(); ++k) {
                Inst* i = b->insts[k];
                if (i->op != Op::GlobalAddr || usize(i->imm) >= orig_globals || offsets[i->imm] < 0) continue;
                i64 off = offsets[i->imm];
                i->set_op(Op::Call);
                i->imm = 0;
                i->callee = images.helper("__pz_fugc_tls");
                add_operand(i, IRBuilder(*f).before(i).constant(Ty::I64, off));
            }
        }
        for (Global& g : m.globals) g.tls = false;
        Function* user_main = m.main;
        if (user_main) {
            Function* entry = arena().make<Function>();
            entry->name = "__pz_program_main";
            entry->is_runtime = true;
            entry->params = {Ty::I32, Ty::I64, Ty::I64};
            entry->ret_ty = Ty::I32;
            Block* b = entry->new_block();
            Inst* a0 = entry->new_inst(Op::Arg, Ty::I32); a0->imm = 0; b->append(a0);
            Inst* a1 = entry->new_inst(Op::Arg, Ty::I64); a1->imm = 1; b->append(a1);
            Inst* a2 = entry->new_inst(Op::Arg, Ty::I64); a2->imm = 2; b->append(a2);
            if (images.threaded) {
                // Only the shim enters with a negative argc and a slot number.
                IRBuilder ib(*entry, b);
                Block* worker = entry->new_block();
                Block* start = entry->new_block();
                ib.branch(ib.cmp(Op::Eq, a0, ib.constant(Ty::I32, -1)), worker, start);
                IRBuilder wb(*entry, worker);
                Inst* t = wb.make(Op::Call, Ty::I64);
                t->callee = images.helper("__pz_thread_get");
                wb.make(Op::Call, Ty::None, {a1, t, wb.constant(Ty::I64, 1)})->callee = images.helper("__pz_checked_worker");
                wb.make(Op::Ret, Ty::None, {wb.constant(Ty::I32, 0)});
                b = start;
            }
            IRBuilder ib(*entry, b);
            for (usize gid = 0; gid < orig_globals; ++gid) {
                if (m.globals[gid].name == "environ" || m.globals[gid].name == "__ftl_envp") {
                    Inst* ga = ib.make(Op::GlobalAddr, Ty::I64);
                    ga->imm = i64(gid);
                    if (images.glob_hdr_off[gid])
                        ga = ib.make(Op::Add, Ty::I64, {ga, ib.constant(Ty::I64, i64(images.glob_hdr_off[gid]))});
                    ib.store(Ty::I64, ga, a2);
                }
            }
            Inst* call = ib.make(Op::Call, user_main->ret_ty);
            call->callee = user_main;
            if (user_main->params.size() >= 1) call->ops.push_back(a0);
            if (user_main->params.size() >= 2) call->ops.push_back(a1);
            if (user_main->params.size() >= 3) call->ops.push_back(a2);
            ib.make(Op::Call, Ty::None)->callee = images.helper("__pz_flush_atexit");
            Inst* ret_val = user_main->ret_ty == Ty::I32 ? call : ib.constant(Ty::I32, 0);
            ib.make(Op::Ret, Ty::None, {ret_val});
            compute_rpo(*entry);
            compute_dominators(*entry);
            verify(*entry);
            m.funcs.push_back(entry);
            m.main = entry;
        }
        auto is_gc_hook = [](const String& n) {
            return n == "__pz_thread_get" || n == "__pz_gc_marking_ptr" ||
                   n == "__pz_gc_collect" || n == "__pz_gc_alloc" ||
                   n == "__pz_gc_alloc_aligned" ||
                   n == "__pz_gc_atomic_load" || n == "__pz_gc_atomic_store" || n == "__pz_gc_atomic_rmw" ||
                   n == "__pz_gc_ensure_aux" || n == "__pz_gc_free" ||
                   n == "__pz_gc_realloc" || n == "__pz_gc_store_barrier" ||
                   n == "__pz_gc_poll" || n == "__pz_gc_register_global" ||
                   n == "__pz_gc_fork" || n.starts_with("__pz_fugc_");
        };
        erase_if(m.funcs, [&](Function* f) {
            if (!f->is_runtime || f->user_body || !is_gc_hook(f->name)) return false;
            f->blocks.clear();
            f->undefined = true;
            return true;
        });
    }
}

}
