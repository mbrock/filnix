// FTLC keeps the address in the C object. A second SSA value identifies the
// allocation that authorizes access. The native optimizer sees ordinary IR.
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {
namespace Pizlo {

static bool checked(const Function* f) {
    // FTLC also synthesizes native dispatchers for runtime-only callbacks.
    return !f->blocks.empty() && (!f->is_runtime || f->user_body) && f->dispatch_arg < 0 && !f->fnptr_thunk;
}

// One descriptor per allocation, followed by one capability per eight bytes
// of payload. Only compiler-generated operations can address these words.
constexpr i64 base = 0, size = 8, owner = 16, shadow = 24;

// Allocate the shadow image before resolving its references. A static list
// can point back to itself, and an interior pointer still names the descriptor
// of the entire allocation, not one shifted by the relocation's addend.
struct Images {
    Module& m;
    bool slots;
    Vec<i32> globals, strings;

    i32 get(bool literal, i32 index) {
        auto& ids = literal ? strings : globals;
        if (usize(index) >= ids.size() || (!literal && m.globals[index].tls))
            fatal("--pizlo-stack: unsupported static address");
        if (ids[index] >= 0) return ids[index];
        i32 id = ids[index] = i32(m.globals.size());
        i64 bytes = literal ? m.strings[index].size() + 1 : m.globals[index].size;
        i64 bytes_needed = shadow + (slots ? (bytes + 7) & ~7LL : 0);
        if (bytes_needed > 0x7fffffff) fatal("--pizlo-stack: descriptor too large");
        Global d;
        d.name = ".pizlo." + std::to_string(id);
        d.zero = false;
        d.size = u32(bytes_needed);
        d.data.resize(d.size, 0);
        std::memcpy(d.data.data() + size, &bytes, sizeof(bytes));
        d.data[owner] = !literal && !m.globals[index].readonly;
        d.relocs.push_back({0, literal ? index : -1, literal ? -1 : index});
        m.globals.push_back(std::move(d));
        if (slots && !literal) {
            // Appending a descriptor can move the module's vector of globals.
            auto relocs = m.globals[index].relocs;
            for (const auto& r : relocs) {
                if (r.offset % 8 || i64(r.offset) + 8 > bytes)
                    fatal("--pizlo-stack: unaligned static pointer");
                i32 target = get(r.global_index < 0, r.global_index < 0 ? r.string_index : r.global_index);
                m.globals[id].relocs.push_back({u32(shadow + r.offset), -1, target});
            }
        }
        return id;
    }
};

struct Pass {
    Images& images;
    Function& f;
    InstMap<Inst*> cap;
    Vec<Inst*> joins;
    Block *b, *trap = nullptr;
    Inst *zero, *depth, *result = nullptr, *empty;

    IRBuilder out() { return IRBuilder(f, b); }
    Inst* word(i64 n) { return out().constant(Ty::I64, n); }
    Inst* bin(Op op, Inst* a, Inst* c) { return out().make(op, Ty::I64, {a, c}); }
    Inst* both(Inst* a, Inst* c) { return out().make(Op::And, Ty::I32, {a, c}); }
    Inst* read(Inst* p, i64 off = 0) { return out().load(Ty::I64, Ty::I64, out().offset(p, off)); }
    void write(Inst* p, i64 off, Inst* v) { out().store(Ty::I64, out().offset(p, off), v); }
    Inst* local(i64 bytes) {
        Inst* a = IRBuilder(f).at_index(f.blocks[0], 0).make(Op::Alloca, Ty::I64);
        a->imm = bytes;
        a->set_align(8);
        return a;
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

    // A zero shadow word means no authority. Never dereference it, even when
    // checking the owner of a null pointer that is legal to store or return.
    Inst* descriptor(Inst* c) { return out().select(out().cmp(Op::Ne, c, zero), c, empty); }
    Inst* transfer(Inst* c, Inst* max_depth) {
        Inst* live = out().cmp(Op::Ule, read(descriptor(c), owner), max_depth);
        return out().select(live, c, zero);
    }

    Inst* check(Inst* addr, Inst* width, bool store) {
        // Keep known bounds in SSA. Only a join, a load or a call needs the
        // header in memory. Never follow a cast back to its original object.
        Inst* root = addr;
        while (root->op == Op::Add || root->op == Op::Sub) root = root->ops[0];
        Inst* bytes;
        Inst* writable = nullptr;
        if (root->op == Op::Alloca) bytes = word(root->imm);
        else if (root->op == Op::StrAddr) {
            bytes = word(images.m.strings[root->imm].size() + 1);
            if (store) writable = out().constant(Ty::I32, 0);
        } else if (root->op == Op::GlobalAddr) {
            const Global& g = images.m.globals[root->imm];
            bytes = word(g.size);
            if (store && g.readonly) writable = out().constant(Ty::I32, 0);
        } else {
            Inst* d = descriptor(cap[addr]);
            root = read(d, base);
            bytes = read(d, size);
            if (store) writable = out().cmp(Op::Ne, read(d, owner), zero);
        }
        Inst* off = bin(Op::Sub, addr, root);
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

    void allocation(Inst* i) {
        i64 bytes = images.slots ? (i->imm + 7) & ~7LL : 0;
        if (bytes + shadow > 0x7fffffff) fatal("--pizlo-stack: descriptor too large");
        Inst* d = cap[i] = local(shadow + bytes);
        write(d, base, i);
        write(d, size, word(i->imm));
        write(d, owner, depth);
        if (bytes <= 32) {
            for (i64 k = 0; k < bytes; k += 8) write(d, shadow + k, zero);
        } else {
            words(zero, word(bytes), [&](Inst* pos) { write(bin(Op::Add, d, pos), shadow, zero); });
        }
    }

    void access(Inst* i) {
        bool store = i->op == Op::Store;
        Inst* addr = i->ops[0];
        Inst* d = cap[addr];
        u32 n = ty_size(i->mem);
        if (!n) fatal("--pizlo-stack: unknown access width");
        Inst* off = check(addr, word(n), store);
        if (i->mem == Ty::Ptr) {
            guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
            Inst* slot = bin(Op::Add, d, off);
            if (store) write(slot, shadow, transfer(cap[i->ops[1]], read(d, owner)));
            else cap[i] = read(slot, shadow);
        } else if (images.slots && store) {
            // A byte store invalidates the entire slot, even if the bytes
            // happen not to change. An unaligned write can span two slots.
            Inst* first = bin(Op::And, off, word(-8));
            if (n <= 8) {
                write(bin(Op::Add, d, first), shadow, zero);
                if (n > 1) {
                    Inst* last = bin(Op::And, out().offset(off, n - 1), word(-8));
                    write(bin(Op::Add, d, last), shadow, zero);
                }
            } else {
                words(first, out().offset(off, n), [&](Inst* pos) { write(bin(Op::Add, d, pos), shadow, zero); });
            }
        }
        i->tbaa = 0;
        b->append(i);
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
            Inst* end = bin(Op::Add, to, n);
            Inst* limit = read(cap[dst], owner);
            Inst* first = bin(Op::And, to, word(-8));
            Inst* backwards = move ? out().cmp(Op::Ugt, dst, src) : nullptr;
            Inst* last = move ? bin(Op::And, out().offset(end, -1), word(-8)) : nullptr;
            words(first, end, [&](Inst* pos) {
                if (move) pos = out().select(backwards, bin(Op::Sub, last, bin(Op::Sub, pos, first)), pos);
                Inst* c = zero;
                if (!fill) {
                    Inst* source = bin(Op::Add, from, bin(Op::Sub, pos, to));
                    Inst* whole = both(out().cmp(Op::Uge, pos, to), out().cmp(Op::Ule, out().offset(pos, 8), end));
                    Inst* aligned = out().cmp(Op::Eq, bin(Op::And, source, word(7)), zero);
                    // A partial word may start before the source allocation.
                    // Select a safe address before loading, not afterwards.
                    Inst* slot = out().offset(bin(Op::Add, cap[src], source), shadow);
                    c = transfer(read(out().select(both(whole, aligned), slot, empty)), limit);
                }
                write(bin(Op::Add, cap[dst], pos), shadow, c);
            });
        }
    }

    void call(Inst* i) {
        Function* g = i->callee;
        if (!checked(g)) {
            if (g->is_runtime && (g->name == "memcpy" || g->name == "memset" || g->name == "memmove")
                && i->ops.size() == 3
                && i->ops[0]->ty == Ty::Ptr && i->ops[2]->ty == Ty::I64
                && (g->name == "memset" || i->ops[1]->ty == Ty::Ptr)) {
                Block* work = f.new_block();
                Block* done = f.new_block();
                out().branch(out().cmp(Op::Ne, i->ops[2], zero), work, done);
                b = work;
                // Skip shadow work for zero bytes. The data operation remains
                // in the join block so its return value dominates all uses.
                bulk(i, g->name == "memset");
                out().branch(nullptr, done);
                b = done;
                b->append(i);
                if (i->ty == Ty::Ptr) cap[i] = cap[i->ops[0]];
                return;
            }
            fatal("--pizlo-stack: %s: unsupported Call @%s", f.name.c_str(), g->name.c_str());
        }
        if (g == images.m.main || i->ops.size() != g->params.size())
            fatal("--pizlo-stack: %s: incompatible call to %s", f.name.c_str(), g->name.c_str());
        add_operand(i, out().offset(depth, 1));
        for (usize k = 0; k < g->params.size(); ++k)
            if (g->params[k] == Ty::Ptr) add_operand(i, cap[i->ops[k]]);
        Inst* ret = i->ty == Ty::Ptr ? local(8) : nullptr;
        if (ret) add_operand(i, ret);
        b->append(i);
        if (ret) cap[i] = read(ret);
    }

    void run() {
        // Preserve the original argument indices. Only main still receives
        // native arguments; its argv has no authority until startup supplies it.
        usize original = f.blocks.size();
        for (usize k = 0; k < original; ++k) {
            Block* start = b = f.blocks[k];
            Vec<Inst*> old;
            old.swap(b->insts);
            BlockList successors = b->succs;
            if (!k) {
                zero = word(0);
                empty = local(shadow);
                for (i64 off : {base, size, owner}) write(empty, off, zero);
                usize next = f.params.size();
                auto hidden = [&] {
                    Inst* a = out().make(Op::Arg, Ty::I64);
                    a->imm = next++;
                    return a;
                };
                depth = &f == images.m.main ? word(2) : hidden();
                Vec<Inst*> args(f.params.size(), zero);
                if (&f != images.m.main) {
                    for (usize j = 0; j < f.params.size(); ++j) if (f.params[j] == Ty::Ptr) args[j] = hidden();
                    if (f.ret_ty == Ty::Ptr) result = hidden();
                }
                for (Inst* i : old) {
                    if (i->op == Op::Arg || i->op == Op::Alloca) b->append(i);
                    if (i->op == Op::Arg && i->ty == Ty::Ptr) cap[i] = args[i->imm];
                }
                for (Inst* i : old) if (i->op == Op::Alloca) allocation(i);
            }
            for (Inst* i : old) {
                switch (i->op) {
                    case Op::Arg: case Op::Alloca: continue;
                    case Op::Call: call(i); continue;
                    case Op::MemCopy: bulk(i, false); break;
                    case Op::Load: case Op::Store: access(i); continue;
                    case Op::Ret:
                        if (result) write(result, 0, transfer(cap[i->ops[0]], out().offset(depth, -1)));
                        break;
                    case Op::Syscall: case Op::VMem:
                        fatal("--pizlo-stack: %s: unsupported %s", f.name.c_str(), op_name(i->op));
                    default: break;
                }
                b->append(i);
                if (i->ty != Ty::Ptr) continue;
                switch (i->op) {
                    case Op::Const: case Op::IntToPtr: cap[i] = zero; break;
                    case Op::GlobalAddr: case Op::StrAddr:
                        cap[i] = out().make(Op::GlobalAddr, Ty::I64);
                        cap[i]->imm = images.get(i->op == Op::StrAddr, i32(i->imm));
                        break;
                    case Op::Add: case Op::Sub:
                        i->drop_ub_flags();
                        cap[i] = cap[i->ops[0]];
                        break;
                    case Op::Phi:
                        cap[i] = out().make(Op::Phi, Ty::I64);
                        joins.push_back(i);
                        break;
                    case Op::Select: cap[i] = out().select(i->ops[0], cap[i->ops[1]], cap[i->ops[2]]); break;
                    default: fatal("--pizlo-stack: %s: unsupported %s", f.name.c_str(), op_name(i->op));
                }
            }
            if (b != start) {
                b->succs = successors;
                for (Block* s : successors) s->preds.replace(start, b);
            }
        }
        // Loop backedges can name pointers defined after their phi.
        for (Inst* phi : joins) for (Inst* v : phi->ops) add_operand(cap[phi], cap[v]);
    }
};
}

static void pizlo_stack(Module& m) {
    // The lowerer's cached load locations point into blocks we split below.
    m.global_uses_ready = false;
    bool slots = false;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) {
            for (Function* g : f->fnptr_table)
                if (g && Pizlo::checked(g)) fatal("--pizlo-stack: native callback into %s", g->name.c_str());
            for (Inst* i : insts_of(*f))
                if (i->op == Op::Call && Pizlo::checked(i->callee) && i->callee != m.main)
                    fatal("--pizlo-stack: native callback into %s", i->callee->name.c_str());
            continue;
        }
        if (f->calls_setjmp || !f->fnptr_table.empty() || f->naked_asm)
            fatal("--pizlo-stack: %s: unsupported control transfer", f->name.c_str());
        verify_ptr(*f);
        promote_allocas(*f);
        compute_rpo(*f);
        verify_ptr(*f);
        slots |= any_inst(*f, [](const Inst* i) { return i->mem == Ty::Ptr; });
        // Register packing would separate an aggregate from its shadow.
        f->arg_pieces.clear();
        f->reg_ret = false;
        f->attrs &= ~(FnAttr::Pure | FnAttr::Const);
        f->restrict_params.clear();
        f->deref_params.clear();
    }
    // Keep the typed signatures intact until all callers have been rewritten.
    Pizlo::Images images{m, slots, Vec<i32>(m.globals.size(), -1), Vec<i32>(m.strings.size(), -1)};
    for (Function* f : m.funcs)
        if (Pizlo::checked(f)) Pizlo::Pass{images, *f, InstMap<Inst*>(*f)}.run();

    for (Function* f : m.funcs) {
        if (Pizlo::checked(f) && f != m.main) {
            usize extra = 1 + (f->ret_ty == Ty::Ptr);
            for (Ty t : f->params) extra += t == Ty::Ptr;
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
}

}
