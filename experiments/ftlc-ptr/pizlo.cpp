// This experimental pass checks scalar accesses to local objects. It runs
// after promotion, while pointers still have their own type. Only ordinary
// FTLC operations reach the native optimizer and code generator.
#include "ir/passes.h"
#include "ir/util.h"

namespace Ftl::IR {

static void check_stack(Function& f) {
    if (f.calls_setjmp) fatal("--pizlo-stack: %s: setjmp is unsupported", f.name.c_str());
    verify_ptr(f);
    promote_allocas(f);
    compute_rpo(f);
    verify_ptr(f);

    // The base and size live in SSA, never in the program's address space.
    // A zero size denies every access, even if the address itself is valid.
    struct Bounds { Inst *base, *size; };
    InstMap<Bounds> bounds(f);
    Vec<Inst*> joins;
    Inst* zero = IRBuilder(f).entry_const(Ty::I64, 0);
    Block* trap = nullptr;
    usize original = f.blocks.size();
    for (usize k = 0; k < original; ++k) {
        Block* start = f.blocks[k];
        Block* b = start;
        Vec<Inst*> old;
        old.swap(b->insts);
        BlockList successors = b->succs;
        for (Inst* i : old) {
            IRBuilder out(f, b);
            auto unsupported = [&] {
                fatal("--pizlo-stack: %s %%%d: unsupported %s", f.name.c_str(), i->id, op_name(i->op));
            };
            // Do not silently pass pointers to uninstrumented code or discard
            // their metadata in memory. The runtime still uses the native ABI.
            switch (i->op) {
                case Op::Call:
                    if (i->callee->is_runtime && !i->callee->user_body) unsupported();
                    for (Inst* arg : i->ops) if (arg->ty == Ty::Ptr) unsupported();
                    if (i->ty == Ty::Ptr) unsupported();
                    break;
                case Op::Ret:
                    if (!i->ops.empty() && i->ops[0]->ty == Ty::Ptr) unsupported();
                    break;
                case Op::MemCopy: case Op::Syscall: case Op::VMem: unsupported(); break;
                case Op::Load: case Op::Store: {
                    if (i->mem == Ty::Ptr || !ty_size(i->mem)) unsupported();
                    Inst* addr = i->ops[0];
                    auto [base, size] = bounds[addr];
                    Inst* width = out.constant(Ty::I64, ty_size(i->mem));
                    // Unsigned subtraction rejects addresses below the base.
                    // Guard the second subtraction against a too-small object.
                    Inst* offset = out.make(Op::Sub, Ty::I64, {addr, base});
                    Inst* last = out.make(Op::Sub, Ty::I64, {size, width});
                    Inst* fits = out.cmp(Op::Uge, size, width);
                    Inst* inside = out.cmp(Op::Ule, offset, last);
                    Inst* ok = out.make(Op::And, Ty::I32, {fits, inside});
                    if (!trap) {
                        trap = f.new_block();
                        trap->cold = true;
                        IRBuilder fail(f, trap);
                        fail.make(Op::Syscall, Ty::I64)->imm = asm_imm(AsmOp::Trap);
                        fail.make(Op::Unreachable, Ty::None);
                    }
                    Block* next = f.new_block();
                    out.branch(ok, next, trap);
                    b = next;
                    break;
                }
                default: break;
            }
            b->append(i);
            if (i->ty != Ty::Ptr) continue;
            Bounds& cap = bounds[i];
            switch (i->op) {
                case Op::Alloca: cap = {i, out.constant(Ty::I64, i->imm)}; break;
                case Op::Const: case Op::IntToPtr: case Op::Arg: cap = {zero, zero}; break;
                case Op::Add: case Op::Sub:
                    i->drop_ub_flags();
                    cap = bounds[i->ops[0]];
                    break;
                case Op::Phi:
                    cap = {out.make(Op::Phi, Ty::I64), out.make(Op::Phi, Ty::I64)};
                    joins.push_back(i);
                    break;
                case Op::Select: {
                    Bounds a = bounds[i->ops[1]], c = bounds[i->ops[2]];
                    cap = {out.select(i->ops[0], a.base, c.base), out.select(i->ops[0], a.size, c.size)};
                    break;
                }
                default: unsupported();
            }
        }
        if (b != start) {
            b->succs = successors;
            for (Block* s : successors) s->preds.replace(start, b);
        }
    }
    // Backedges can name pointers defined after their phi. Copy the original
    // operand order so all three phis select the same incoming edge.
    for (Inst* phi : joins) {
        for (Inst* v : phi->ops) {
            bounds[phi].base->ops.push_back(bounds[v].base);
            bounds[phi].size->ops.push_back(bounds[v].size);
        }
    }
}

static void pizlo_stack(Module& m) {
    // Keep every callee's original signature until all callers have been checked.
    for (Function* f : m.funcs)
        if (!f->blocks.empty() && (!f->is_runtime || f->user_body)) check_stack(*f);

    for (Function* f : m.funcs) {
        // Runtime bodies and checked user bodies share the native word ABI.
        // Resolve casts only after the pass has recorded which ones lose bounds.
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
        if (!f->blocks.empty() && (!f->is_runtime || f->user_body)) {
            compute_rpo(*f);
            compute_dominators(*f);
            verify(*f);
            verify_dominance(*f, "stack checks");
        }
    }
}

}
