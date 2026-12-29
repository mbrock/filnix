// Export FTLC's unoptimized C functions to Nanofil's unchecked IR.
// The extracted Rocq backend validates the result of Pizlonation.
#include "filc.h"
namespace Ftl::IR {
namespace Nanofil {
using namespace FilC;

String symbol(const Function& f) {
    check_function(f);
    const Type* result = f.source->ty->base;
    if (result->is_integer() && result->size < 4) fatal("Nanofil: unsupported narrow result");
    return "'" + f.name + "'";
}

String value(const Inst* i) {
    if (i->op == Op::Const) return "const(" + std::to_string(i->imm) + ")";
    if (i->op == Op::Arg) return "tmp(a" + std::to_string(i->imm) + ")";
    return "tmp(v" + std::to_string(i->id) + ")";
}

String label(const Block* b) { return "b" + std::to_string(b->id); }

String literal(i64 index) { return "'.str" + std::to_string(index) + "'"; }

String memory(const Inst* i) {
    if (i->pointer_mem) return "p";
    if (i->mem == Ty::I64) return "l";
    if (i->mem == Ty::I32) return i->op == Op::Store ? "w" : i->mem_signed ? "sw" : "uw";
    fatal("Nanofil: unsupported memory width");
}

String instruction(const Function& f, const Inst* i) {
    auto arg = [&](usize n) { return value(i->ops[n]); };
    String dst = value(i);
    if (i->op == Op::Store) return "store(" + memory(i) + "," + arg(1) + "," + arg(0) + ")";
    if (i->op == Op::Call) {
        const Function& g = *i->callee;
        String name = symbol(g);
        const Type* t = g.source->ty;
        // Bind these ordinary C interfaces to Fil-C libc, never FTLC's syscall wrappers.
        if ((g.is_runtime && g.name != "puts" && g.name != "malloc" && g.name != "free") ||
            t->params.size() != i->ops.size()) fatal("Nanofil: unsupported call to {}", name);
        String ret = abi(t->base);
        String result = ret == "void" ? "void" : "result(" + dst + "," + ret + ")";
        String args;
        for (usize k = 0; k < i->ops.size(); ++k) {
            if (k) args += ",";
            args += "arg(" + abi(t->params[k]) + "," + arg(k) + ")";
        }
        return "call(" + result + ",global(" + name + "),[" + args + "])";
    }
    if (i->ty != Ty::I32 && i->ty != Ty::I64) fatal("Nanofil: unsupported result of {}", op_name(i->op));
    String kind = pointer(f, i) ? "p" : i->ty == Ty::I32 ? "w" : "l";
    String op, args, prefix;
    if (i->op == Op::StrAddr) {
        op = "copy";
        args = "global(" + literal(i->imm) + ")";
    } else if (i->op == Op::Alloca) {
        op = "alloc(" + std::to_string(max<u32>(4, i->align())) + ")";
        args = "const(" + std::to_string(i->imm) + ")";
    } else if (i->op == Op::Load) {
        op = "load(" + memory(i) + ")";
        args = arg(0);
    } else if (i->op == Op::SExt || i->op == Op::ZExt) {
        op = i->op == Op::SExt ? "ext(sw)" : "ext(uw)";
        args = arg(0);
    } else if (is_int_compare(i->op)) {
        String cond = op_name(i->op);
        cond[0] += 'a' - 'A';
        op = "cmp(" + cond + (i->ops[0]->ty == Ty::I64 ? ",l)" : ",w)");
        for (usize k = 0; k < 2; ++k) {
            if (k) args += ",";
            if (pointer(f, i->ops[k])) {
                String addr = "tmp(addr" + std::to_string(i->id) + "_" + std::to_string(k) + ")";
                prefix += "let(" + addr + ",l,ptoi,[" + arg(k) + "]),";
                args += addr;
            } else args += arg(k);
        }
    } else {
        switch (i->op) {
            case Op::Add: case Op::Sub: case Op::Mul:
            case Op::And: case Op::Or: case Op::Xor:
                op = op_name(i->op);
                op[0] += 'a' - 'A';
                args = arg(0) + "," + arg(1);
                break;
            default: fatal("Nanofil: unsupported {} in {}", op_name(i->op), f.name);
        }
    }
    return prefix + "let(" + dst + "," + kind + "," + op + ",[" + args + "])";
}

String jump(const Block* b) {
    const Inst* i = b->terminator();
    switch (i->op) {
        case Op::Ret: return i->ops.empty() ? "ret" : "ret(" + value(i->ops[0]) + ")";
        case Op::Br: return "goto(" + label(b->succs[0]) + ")";
        case Op::CondBr:
            return "branch(" + value(i->ops[0]) + "," + label(b->succs[0]) + "," + label(b->succs[1]) + ")";
        case Op::Unreachable: return "unreachable";
        default: fatal("Nanofil: unsupported terminator {}", op_name(i->op));
    }
}

} // namespace Nanofil

void emit_filc(const Module& mod, const Program&) {
    using namespace Nanofil;
    String out;
    Vec<u8> literals(mod.strings.size(), 0);
    for (const Function* f : mod.funcs) {
        if (f->is_runtime || f->source->dispatcher) continue;
        String linkage = f->source->attrs & FnAttr::Internal ? "local" : "export";
        const Type* t = f->source->ty;
        out += "func(" + symbol(*f) + "," + linkage + "," + abi(t->base) + ",[";
        for (usize k = 0; k < t->params.size(); ++k) {
            if (k) out += ",";
            out += "param(" + abi(t->params[k]) + ",tmp(a" + std::to_string(k) + "))";
        }
        out += "],[\n";
        for (const Block* b : f->blocks) {
            if (b != f->blocks.front()) out += ",\n";
            out += "  block(" + label(b) + ",[],[";
            bool first = true;
            for (const Inst* i : b->insts) {
                if (i->op == Op::Const || i->op == Op::Arg || i == b->terminator()) continue;
                if (i->op == Op::StrAddr) literals[i->imm] = 1;
                out += first ? "\n    " : ",\n    ";
                first = false;
                out += instruction(*f, i);
            }
            out += "]," + jump(b) + ")";
        }
        out += "]).\n";
    }
    if (out.empty()) fatal("Nanofil: no C functions to export");
    for (usize k = 0; k < literals.size(); ++k) {
        if (!literals[k]) continue;
        out += "data(" + literal(k) + ",ro(local),1,[";
        for (u8 byte : mod.strings[k]) out += "item(b,const(" + std::to_string(byte) + ")),";
        out += "item(b,const(0))]).\n";
    }
    std::fputs(out.c_str(), stdout);
}
} // namespace Ftl::IR
