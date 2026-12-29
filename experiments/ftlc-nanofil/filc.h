// Both emitters read the same typed, unoptimized FTLC instructions.
namespace Ftl::IR::FilC {

#ifdef FTLC_DIRECT
// FTLC models x87 values as a struct, with a copy-in reference for
// by-value parameters and a hidden destination for results.
bool extended(const Type* t) {
    if (t->kind == TypeKind::Ref && t->copy_in) t = t->base;
    return t->is_struct() && t->sd && interner().name(t->sd->name) == "__ftl_ld";
}
#endif

String abi(const Type* t) {
    switch (t->kind) {
        case TypeKind::Void: return "void";
        case TypeKind::Bool: case TypeKind::Char: case TypeKind::UChar:
        case TypeKind::Short: case TypeKind::UShort:
        case TypeKind::Int: case TypeKind::UInt: return "w";
        case TypeKind::Long: case TypeKind::ULong: return "l";
#ifdef FTLC_DIRECT
        case TypeKind::Float: return "s";
        case TypeKind::Double: return "d";
        case TypeKind::Ptr: return "p";
        case TypeKind::Ref: case TypeKind::Struct:
            if (extended(t)) return "x";
            break;
#else
        case TypeKind::Ptr:
            if (t->base->kind != TypeKind::Func) return "p";
            break;
#endif
        default: break;
    }
    fatal("Fil-C: unsupported C signature");
}

bool valid_name(const String& name) {
    return !name.empty() && name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") == String::npos;
}

void check_function(const Function& f) {
    if (!f.source || !valid_name(f.name)) fatal("Fil-C: unsupported function '{}'", f.name);
#ifdef FTLC_DIRECT
    if (f.source->hidden != int(extended(f.source->ty->base)))
#else
    if (f.source->va || f.source->ty->variadic || f.source->hidden)
#endif
        fatal("Fil-C: unsupported function '{}'", f.name);
}

// Mutable locals still live in allocas. No phi inference is needed:
// pointer values come from typed sources or offsets.
bool pointer(const Function& f, const Inst* i) {
    switch (i->op) {
        case Op::GlobalAddr: case Op::StrAddr: case Op::Alloca: return true;
        case Op::Arg: {
            const Type* t = f.source->params[i->imm]->ty;
            return t->kind == TypeKind::Ref || t->kind == TypeKind::Ptr;
        }
        case Op::Load: return i->pointer_mem;
        case Op::Call: return abi(i->callee->source->ty->base) == "p";
        case Op::Add: return pointer(f, i->ops[0]) || pointer(f, i->ops[1]);
        case Op::Sub: return pointer(f, i->ops[0]) && !pointer(f, i->ops[1]);
        default: return false;
    }
}

} // namespace Ftl::IR::FilC
