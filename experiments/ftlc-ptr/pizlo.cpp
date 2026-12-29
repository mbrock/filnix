// FTLC keeps the address in the C object. A second SSA value identifies the
// allocation that authorizes access. The native optimizer sees ordinary IR.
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
           (!f->is_runtime || f->user_body || f->name.starts_with("__pz_checked_"));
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
        case 3: return name == "strtol" || name == "strtoll" || name == "strtoimax" ||
                       name == "strtoul" || name == "strtoull" || name == "strtoumax";
        default: return false;
    }
}

// Match __pz_desc in runtime.c. Stack and global shadows follow the header.
// A heap shadow can be freed separately while aliases still name the header.
constexpr i64 base = 0, size = 8, owner = 16, shadow = 24, header = 32;

// Allocate the shadow image before resolving its references. A static list
// can point back to itself, and an interior pointer still names the descriptor
// of the entire allocation, not one shifted by the relocation's addend.
struct Images {
    Module& m;
    bool slots;
    Vec<i32> globals, strings;
    bool stress;
    UnorderedMap<String, Function*> helpers;
    UnorderedSet<Function*> collects;

    Function* helper(const String& name) {
        auto it = helpers.find(name);
        if (it == helpers.end()) fatal("--pizlo-stack: missing runtime helper %s", name.c_str());
        return it->second;
    }

    static bool errno_cell(const Global& g) {
        return g.runtime_data && g.name == "errno" && g.size == 4;
    }

    static bool writable(const Global& g) {
        // FTLC lowers simple printf calls to reads of two output counters.
        return !g.readonly && (!g.runtime_data || g.name == "__pz_token" || g.name == "__pz_signals" || errno_cell(g));
    }

    i32 get(bool literal, i32 index) {
        auto& ids = literal ? strings : globals;
        if (usize(index) >= ids.size()) fatal("--pizlo-stack: invalid static address");
        if (!literal) {
            auto& g = m.globals[index];
            // The single-threaded backend also lowers errno to ordinary data.
            // Do it before creating the relocation to its four-byte cell.
            if (errno_cell(g)) g.tls = false;
            else if (g.tls || (g.runtime_data && g.name != "__ftl_olen" && g.name != "__ftl_oflushed" &&
                g.name != "__pz_token" && g.name != "__pz_signals" &&
                g.name != "stdin" && g.name != "stdout" && g.name != "stderr"))
                fatal("--pizlo-stack: unsupported static address %s", g.name.c_str());
        }
        if (ids[index] >= 0) return ids[index];
        i32 id = ids[index] = i32(m.globals.size());
        bool code = !literal && m.globals[index].code_token;
        i64 bytes = literal ? m.strings[index].size() + 1 : code ? 0 : m.globals[index].size;
        bool writes = !literal && writable(m.globals[index]);
        // A read-only object can hold only the pointers in its initializer.
        bool has_shadow = slots && !literal && ((writes && bytes >= 8) || !m.globals[index].relocs.empty());
        i64 bytes_needed = header + (has_shadow ? (bytes + 7) & ~7LL : 0);
        if (bytes_needed > 0x7fffffff) fatal("--pizlo-stack: descriptor too large");
        Global d;
        d.name = ".pizlo." + std::to_string(id);
        d.zero = false;
        d.size = u32(bytes_needed);
        d.data.resize(d.size, 0);
        std::memcpy(d.data.data() + size, &bytes, sizeof(bytes));
        d.data[owner] = code ? 3 : writes ? 2 : 0;
        // Inlining can expose the descriptor after we emit a generic check.
        // Only a writable object's inline shadow can change this image.
        d.readonly = !writes || !has_shadow;
        d.relocs.push_back({0, literal ? index : -1, literal ? -1 : index});
        if (has_shadow) d.relocs.push_back({shadow, -1, id, header});
        m.globals.push_back(std::move(d));
        if (has_shadow) {
            // Appending a descriptor can move the module's vector of globals.
            auto relocs = m.globals[index].relocs;
            for (const auto& r : relocs) {
                if (r.offset % 8 || i64(r.offset) + 8 > bytes)
                    fatal("--pizlo-stack: unaligned static pointer");
                i32 target = get(r.global_index < 0, r.global_index < 0 ? r.string_index : r.global_index);
                m.globals[id].relocs.push_back({u32(header + r.offset), -1, target});
            }
        }
        return id;
    }
};

struct Pass {
    Images& images;
    Function& f;
    InstMap<Inst*> cap;
    UnorderedMap<Inst*, Inst*> targets;
    struct LoopAccess { Inst *origin, *entry; };
    UnorderedMap<Inst*, LoopAccess> invariant;
    Inst* args_end = nullptr;
    Vec<Inst*> joins;
    Block *b, *trap = nullptr;
    Inst *zero, *depth, *result = nullptr, *empty;
    InstMap<Vec<Inst*>> roots;
    Inst* frame = nullptr;
    Inst* scope = nullptr;
    UnorderedSet<Inst*> borrowed;
    Inst *capture = nullptr, *save = nullptr;
    i64 permanent = 0;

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
    Inst* descriptor(IRBuilder at, Inst* c) { return at.select(at.cmp(Op::Ne, c, zero), c, empty); }
    Inst* transfer(Inst* c, Inst* max_depth) {
        // Heap and global objects can retain code and revocable borrowed handlers,
        // never ordinary stack storage. Bit 63 marks a borrowed handler while its
        // low bits still keep its frame depth for stores into the handler itself.
        max_depth = bin(Op::And, max_depth, word(0x7fffffffffffffffLL));
        max_depth = out().select(out().cmp(Op::Ult, max_depth, word(3)), word(3), max_depth);
        Inst* live = out().cmp(Op::Sle, read(descriptor(out(), c), owner), max_depth);
        return out().select(live, c, zero);
    }

    static Inst* origin(Inst* p) {
        while (p->op == Op::Add || p->op == Op::Sub) p = p->ops[0];
        return p;
    }

    // Analyze the original graph before guards split its blocks. A call can
    // free an alias, resize a buffer or collect. A plain store can change a
    // shadow slot, but never the bounds of the descriptor itself.
    void find_loop_bounds() {
        compute_dominators(f);
        Vec<Block*> latches, outside, body;
        Vec<u8> inside(f.blocks.size(), 0);
        for (Block* h : f.blocks) {
            loop_entries(h, latches, outside);
            if (latches.empty() || outside.size() != 1) continue;
            loop_body(h, latches, body, inside);
            bool calls = false;
            for (Block* x : body) {
                inside[x->id] = 0;
                for (Inst* i : x->insts) calls |= i->op == Op::Call;
            }
            if (calls) continue;
            Block* pre = outside[0];
            for (Block* x : body) for (Inst* i : x->insts) {
                if (i->op != Op::Load && i->op != Op::Store) continue;
                Inst* p = origin(i->ops[0]);
                // A cursor can advance on the backedge without changing
                // allocation. Never follow a reload or a cast through a phi.
                if (p->op == Op::Phi && p->block == h && p->ops.size() == 2) {
                    usize entry = h->preds[0] == pre ? 0 : 1;
                    if (origin(p->ops[1 - entry]) == p) p = origin(p->ops[entry]);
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
        Inst* root = loop == invariant.end() ? origin(addr) : loop->second.origin;
        Inst* bytes;
        Inst* writable = nullptr;
        if (root->op == Op::Alloca) bytes = word(root->imm);
        else if (root->op == Op::StrAddr) {
            bytes = word(images.m.strings[root->imm].size() + 1);
            if (store) writable = out().constant(Ty::I32, 0);
        } else if (root->op == Op::GlobalAddr) {
            const Global& g = images.m.globals[root->imm];
            bytes = word(g.code_token ? 0 : g.size);
            if (store && !Images::writable(g)) writable = out().constant(Ty::I32, 0);
        } else if (loop != invariant.end()) {
            // The terminator follows any guards inserted in the predecessor.
            // A skipped access must not trap. Give a missing capability zero
            // bytes and keep the nonempty range test at the access itself.
            auto at = out().before_terminator(loop->second.entry->block);
            Inst* d = descriptor(at, cap[root]);
            root = at.load(Ty::I64, Ty::I64, d);
            bytes = at.load(Ty::I64, Ty::I64, at.offset(d, size));
            // Count valid starting offsets once. A short object or a denied
            // store admits none, so one unsigned comparison covers all cases.
            if (!width->is_const(1)) {
                Inst* fits = at.cmp(Op::Uge, bytes, at.constant(Ty::I64, width->imm));
                bytes = at.select(fits, at.offset(bytes, 1 - width->imm), zero);
            }
            if (store) {
                Inst* permit = at.load(Ty::I64, Ty::I64, at.offset(d, owner));
                bytes = at.select(at.cmp(Op::Ne, permit, zero), bytes, zero);
            }
            Inst* off = bin(Op::Sub, addr, root);
            guard(out().cmp(Op::Ult, off, bytes));
            return off;
        } else {
            // Every access here is nonempty. Branch to the cold path rather
            // than making both header loads wait for a conditional move.
            Inst* d = cap[addr];
            guard(out().cmp(Op::Ne, d, zero));
            root = read(d, base);
            bytes = read(d, size);
            if (store) writable = out().cmp(Op::Ne, read(d, owner), zero);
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

    void allocation(Inst* i) {
        i64 bytes = images.slots && i->imm >= 8 ? (i->imm + 7) & ~7LL : 0;
        if (bytes + header > 0x7fffffff) fatal("--pizlo-stack: descriptor too large");
        Inst* d = cap[i] = local(header + bytes);
        write(d, base, i);
        write(d, size, word(i->imm));
        write(d, owner, depth);
        write(d, shadow, bytes ? out().offset(d, header) : zero);
        if (bytes <= 32) {
            for (i64 k = 0; k < bytes; k += 8) write(d, header + k, zero);
        } else {
            words(zero, word(bytes), [&](Inst* pos) { write(bin(Op::Add, d, pos), header, zero); });
        }
    }

    void store_cap(Inst* d, Inst* off, Inst* value) {
        Inst* slots = read(d, shadow);
        Block* present = f.new_block();
        Block* missing = f.new_block();
        Block* done = f.new_block();
        out().branch(out().cmp(Op::Ne, slots, zero), present, missing);
        b = present;
        write(bin(Op::Add, slots, off), 0, value);
        out().branch(nullptr, done);
        b = missing;
        out().make(Op::Call, Ty::None, {d, off, value})->callee = images.helper("__pz_first_store");
        out().branch(nullptr, done);
        b = done;
    }

    void pointer_store(Inst* addr, Inst* off, Inst* value_cap) {
        guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
        Inst* d = cap[addr];
        store_cap(d, off, transfer(value_cap, read(d, owner)));
    }

    void access(Inst* i) {
        bool atomic = i->op == Op::Syscall;
        bool store = atomic ? asm_kind(i) == AsmOp::AtomicStore : i->op == Op::Store;
        Inst* addr = i->ops[atomic ? 1 : 0];
        if (addr->ty != Ty::Ptr) fatal("--pizlo-stack: %s: non-pointer access", f.name.c_str());
        Inst* d = cap[addr];
        u32 n = atomic ? u32(asm_arg(i)) : ty_size(i->mem);
        if (atomic ? (n != 1 && n != 2 && n != 4 && n != 8) : !n)
            fatal("--pizlo-stack: unknown access width");
        bool ptr = atomic ? (store ? i->ops[2]->ty == Ty::Ptr : i->ty == Ty::Ptr) : i->mem == Ty::Ptr;
        if (ptr && n != 8) fatal("--pizlo-stack: invalid pointer access width");
        Inst* off = check(addr, word(n), store, atomic ? nullptr : i);
        if (ptr && store) pointer_store(addr, off, cap[i->ops[atomic ? 2 : 1]]);
        else if (ptr) {
            guard(out().cmp(Op::Eq, bin(Op::And, off, word(7)), zero));
            Inst* slots = read(d, shadow);
            cap[i] = read(out().select(out().cmp(Op::Ne, slots, zero), bin(Op::Add, slots, off), empty));
        } else if (images.slots && store) {
            // A byte store invalidates the entire slot, even if the bytes
            // happen not to change. An unaligned write can span two slots.
            Inst* slots = read(d, shadow);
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
        if (!atomic) i->tbaa = 0;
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
            Inst* dest_slots = read(cap[dst], shadow);
            Inst* src_slots = fill ? zero : read(cap[src], shadow);
            Block* copy = f.new_block();
            Block* done = f.new_block();
            out().branch(out().cmp(Op::Ne, bin(Op::Or, src_slots, dest_slots), zero), copy, done);
            b = copy;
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
                    Inst* slot = bin(Op::Add, src_slots, source);
                    Inst* valid = both(both(whole, aligned), out().cmp(Op::Ne, src_slots, zero));
                    c = transfer(read(out().select(valid, slot, empty)), limit);
                }
                if (fill) write(bin(Op::Add, dest_slots, pos), 0, zero);
                else store_cap(cap[dst], pos, c);
            });
            out().branch(nullptr, done);
            b = done;
        }
    }

    // Compute live pointers before splitting blocks. A phi uses each input
    // only on its own incoming edge, not on every path to the join.
    void find_roots() {
        roots.resize(f.next_id);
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
                        if (i->op == Op::Call && images.collects.contains(i->callee)) roots[i] = live;
                    }
                }
                for (Block* pred : block->preds)
                    for (Inst* v : live) changed |= add(exits[pred], v);
            }
        } while (changed);
    }

    void publish(Inst* i) {
        if (!frame || !images.collects.contains(i->callee)) fatal("--pizlo-stack: missing collection edge");
        i64 count = permanent;
        for (Inst* v : roots[i]) write(frame, 16 + 8 * count++, cap[v]);
        write(frame, 8, word(count));
        frame->imm = max<i64>(frame->imm, 16 + 8 * count);
    }

    // FTLC represents a FILE as fd + 1, never as an address to dereference.
    // Accept the standard streams and the indices in its native stream table.
    void stream(Inst* fp, bool nullable = false) {
        if (fp->ty != Ty::Ptr) fatal("--pizlo-stack: invalid stream argument");
        Inst* index = nullable ? fp : bin(Op::Sub, fp, word(1));
        guard(out().cmp(Op::Ule, index, word(nullable ? 256 : 255)));
    }

    Inst* target(Inst* p) {
        if (p->op == Op::GlobalAddr && images.m.globals[p->imm].code_token) {
            i64 id;
            std::memcpy(&id, images.m.globals[p->imm].data.data(), sizeof id);
            return word(id);
        }
        // Read all incoming arguments before the first decoder call. Only
        // an argument stays constant across iterations, not a reload or phi.
        bool stable = p->op == Op::Arg;
        if (stable && targets.contains(p)) return targets[p];
        auto at = stable ? out().at_index(f.blocks[0], f.blocks[0]->index_of(args_end) + 1) : out();
        Inst* id = at.make(Op::Call, Ty::I64, {p, cap[p]});
        id->callee = images.helper("__pz_target");
        if (stable) targets[p] = id;
        return id;
    }

    void call(Inst* i) {
        Function* g = i->callee;
        if (capture && images.collects.contains(g)) fatal("--pizlo-stack: collection inside format output");
        if (!checked(g)) {
            if (g->is_runtime && i->ty == Ty::Ptr &&
                ((g->name == "malloc" && i->ops.size() == 1) || (g->name == "calloc" && i->ops.size() == 2) ||
                 (g->name == "realloc" && i->ops.size() == 2 && i->ops[0]->ty == Ty::Ptr))) {
                publish(i);
                Inst* ret = local(8);
                i->callee = images.helper(g->name == "realloc" ? "__pz_realloc" : "__pz_alloc");
                if (g->name == "realloc") add_operand(i, cap[i->ops[0]]);
                if (i->ops.size() == 1) add_operand(i, word(1));
                add_operand(i, frame);
                add_operand(i, ret);
                add_operand(i, out().constant(Ty::I32, images.stress));
                b->append(i);
                cap[i] = read(ret);
                return;
            }
            if (g->is_runtime && g->name == "free" && i->ops.size() == 1 && i->ops[0]->ty == Ty::Ptr) {
                i->callee = images.helper("__pz_free");
                add_operand(i, cap[i->ops[0]]);
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "__ftlc_collect" && i->ops.empty()) {
                publish(i);
                i->callee = images.helper("__pz_collect");
                add_operand(i, frame);
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "setjmp" && i->ops.size() == 1 && i->ops[0]->ty == Ty::Ptr && i->ty == Ty::I32) {
                if (!scope) fatal("--pizlo-stack: %s: missing jump scope", f.name.c_str());
                publish(i);
                Inst* priv = out().make(Op::Call, Ty::I64, {i->ops[0], cap[i->ops[0]], frame});
                priv->callee = images.helper("__pz_jump_buffer");
                set_operand(i, 0, priv);
                b->append(i);
                return;
            }
            if (g->is_runtime && g->name == "longjmp" && i->ops.size() == 2 && i->ops[0]->ty == Ty::Ptr && i->ops[1]->ty == Ty::I32) {
                Inst* priv = out().make(Op::Call, Ty::I64, {i->ops[0], cap[i->ops[0]], zero});
                priv->callee = images.helper("__pz_jump_buffer");
                set_operand(i, 0, priv);
                b->append(i);
                return;
            }
            // Native wrappers cannot collect. Their original arguments are
            // followed by pointer bounds and, for pointer returns, a slot.
            if (g->is_runtime) {
                auto it = images.helpers.find("__pz_os_" + g->name);
                if (it != images.helpers.end()) {
                    Function* wrapper = it->second;
                    usize n = i->ops.size();
                    if (n != g->params.size() || n > wrapper->params.size() || i->ty != wrapper->ret_ty)
                        fatal("--pizlo-stack: invalid call to %s", g->name.c_str());
                    for (usize k = 0; k < n; ++k) {
                        Inst* arg = i->ops[k];
                        if (arg->ty != wrapper->params[k]) fatal("--pizlo-stack: invalid argument to %s", g->name.c_str());
                        if (arg->ty == Ty::Ptr) add_operand(i, cap[arg]);
                    }
                    Inst* ret = i->ty == Ty::Ptr ? local(8) : nullptr;
                    if (ret) add_operand(i, ret);
                    if (i->ops.size() != wrapper->params.size()) fatal("--pizlo-stack: invalid wrapper for %s", g->name.c_str());
                    i->callee = wrapper;
                    b->append(i);
                    if (ret) cap[i] = read(ret);
                    return;
                }
            }
            if (parses_number(i)) {
                // The native parser sees a terminated string and a private
                // cursor. Only a checked store can export the cursor to C.
                Inst* s = i->ops[0];
                Inst* end = i->ops.size() > 1 ? i->ops[1] : nullptr;
                if (s->ty != Ty::Ptr || (end && end->ty != Ty::Ptr) || i->ops.size() != g->params.size())
                    fatal("--pizlo-stack: invalid numeric conversion");
                out().make(Op::Call, Ty::I64, {cap[s], s})->callee = images.helper("__pz_string");
                if (!end || end->op == Op::Const) { b->append(i); return; }
                Inst* cursor = local(8);
                set_operand(i, 1, cursor);
                b->append(i);
                Block* store = f.new_block();
                Block* done = f.new_block();
                out().branch(out().cmp(Op::Ne, end, zero), store, done);
                b = store;
                pointer_store(end, check(end, word(8), true), cap[s]);
                write(end, 0, read(cursor));
                out().branch(nullptr, done);
                b = done;
                return;
            }
            if (g->is_runtime && (g->name == "fread" || g->name == "fwrite") && i->ops.size() == 4) {
                stream(i->ops[3]);
                i->callee = images.helper("__pz_file");
                add_operand(i, cap[i->ops[0]]);
                add_operand(i, out().constant(Ty::I32, g->name == "fread"));
                b->append(i);
                return;
            }
            if (g->is_runtime && (g->name == "fclose" || g->name == "fflush" || g->name == "feof" ||
                g->name == "ferror" || g->name == "fgetc" || g->name == "fputc" || g->name == "ungetc" ||
                g->name == "getc" || g->name == "putc" || g->name == "fileno" || g->name == "clearerr" ||
                g->name == "rewind" || g->name == "ftell" || g->name == "fseek")) {
                if (i->ops.empty() || i->ops.size() != g->params.size()) fatal("--pizlo-stack: invalid stream call");
                stream(i->ops[0]->ty == Ty::Ptr ? i->ops[0] : i->ops.back(), g->name == "fflush");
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
                    add_operand(i, cap[capture->ops[1]]);
                } else stream(i->ops[1]);
                capture = nullptr;
                b->append(i);
                return;
            }
            // These runtime routines take only scalars and cannot call back
            // into checked code. Keep pointer-bearing intrinsics out of here.
            if (g->is_runtime && (g->name == "__ftl_put_char" || g->name == "__ftl_put_i32" ||
                g->name == "__ftl_put_i64" || g->name == "__ftl_put_u64" || g->name == "putchar" ||
                g->name == "__ftl_put_fmt_f64" || g->name == "__ftl_put_fmt_int" || g->name == "__ftl_put_fmt_i32" ||
                g->name == "__ftl_put_fmt_ptr" || g->name == "__ftl_put_fmt_char" || g->name == "__ftl_put_fmt_hexf" ||
                g->name == "__ftl_pad" || g->name == "close" || g->name == "lseek" || g->name == "isatty" ||
                g->name == "__builtin_unreachable" || g->name == "_exit" || g->name == "getpid" || g->name == "getppid" ||
                g->name == "getuid" || g->name == "geteuid" || g->name == "getgid" || g->name == "getegid" ||
                g->name == "dup" || g->name == "dup2" || g->name == "umask" || g->name == "S_ISDIR" ||
                g->name == "S_ISLNK" || g->name == "alarm" ||
                g->name == "clock" || g->name == "difftime" || g->name == "sysconf" || g->name == "usleep" ||
                g->name == "getpgrp" || g->name == "setsid" || g->name == "makedev" || g->name == "fchdir" ||
                g->name == "fdatasync" || g->name == "posix_fallocate" || g->name == "getpagesize" ||
                (f.is_runtime && (g->name == "__pz_install" || g->name == "__pz_take" ||
                    g->name == "__pz_raise" || g->name == "__pz_kill" || g->name == "__pz_sleep" || g->name == "__pz_pause")) ||
                g->name == "__builtin_rotateleft64" || g->name == "__builtin_rotateleft32" ||
                g->name == "__builtin_bswap32" || g->name == "__builtin_bswap64" || g->name == "__builtin_bswap16" ||
                g->name == "__builtin_popcount" || g->name == "__builtin_popcountll" ||
                g->name == "fchmod" || g->name == "fchown" ||
                g->name == "ftruncate" || g->name == "fsync" || g->name == "sync" || g->name == "flock" ||
                g->name == "S_ISBLK" || g->name == "S_ISCHR" || g->name == "S_ISSOCK" ||
                g->name == "WIFEXITED" || g->name == "WEXITSTATUS" || g->name == "WIFSIGNALED" || g->name == "WTERMSIG" ||
                g->name == "S_ISREG" || g->name == "S_ISFIFO" || g->name == "llabs" ||
                g->name == "isspace" || g->name == "isdigit" || g->name == "isalpha" || g->name == "isalnum" ||
                g->name == "isupper" || g->name == "islower" || g->name == "toupper" || g->name == "tolower" ||
                g->name == "isxdigit" || g->name == "isblank" || g->name == "iscntrl" || g->name == "ispunct" ||
                g->name == "isprint" || g->name == "isgraph" || g->name == "isascii" || g->name == "toascii" ||
                g->name == "__builtin_expect" || g->name == "__builtin_clzll" || g->name == "__builtin_ctzll" ||
                g->name == "__builtin_clz" || g->name == "__builtin_ctz" || g->name == "exit" || g->name == "abort" ||
                g->name == "acos" || g->name == "asin" || g->name == "atan" || g->name == "atan2" ||
                g->name == "ceil" || g->name == "cos" || g->name == "exp" || g->name == "fabs" ||
                g->name == "floor" || g->name == "fmod" || g->name == "ldexp" || g->name == "log" ||
                g->name == "log10" || g->name == "log2" || g->name == "pow" || g->name == "sin" ||
                g->name == "sqrt" || g->name == "tan" ||
                g->name == "rand" || g->name == "srand" || g->name == "getchar")) {
                if (i->ty == Ty::Ptr || i->ops.size() != g->params.size())
                    fatal("--pizlo-stack: invalid scalar call to %s", g->name.c_str());
                for (Inst* arg : i->ops) if (arg->ty == Ty::Ptr)
                    fatal("--pizlo-stack: pointer argument to %s", g->name.c_str());
                b->append(i);
                return;
            }
            if (g->is_runtime && ((g->name == "__ftl_put_str" && i->ops.size() == 2) ||
                ((g->name == "read" || g->name == "write" || g->name == "memcmp") && i->ops.size() == 3))) {
                Inst* p = i->ops[i->ops.size() - 2];
                Inst* n = i->ops.back();
                if (p->ty != Ty::Ptr || n->ty != Ty::I64) fatal("--pizlo-stack: invalid buffer arguments");
                Block* work = f.new_block();
                Block* done = f.new_block();
                out().branch(out().cmp(Op::Ne, n, zero), work, done);
                b = work;
                check(p, n, g->name == "read");
                if (g->name == "memcmp") check(i->ops[0], n, false);
                if (g->name == "read") {
                    i->callee = images.helper("__pz_read");
                    add_operand(i, cap[p]);
                }
                out().branch(nullptr, done);
                b = done;
                b->append(i);
                return;
            }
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
        // A one-byte fgets writes the terminator without calling fgetc.
        if (g->is_runtime && g->name == "__pz_checked_fgets") stream(i->ops.back());
        if (images.collects.contains(g)) {
            publish(i);
            add_operand(i, frame);
        }
        add_operand(i, out().offset(depth, 1));
        for (usize k = 0; k < g->params.size(); ++k)
            if (cap_param(*g, k)) add_operand(i, cap[i->ops[k]]);
        if (g->dispatch_arg >= 0) set_operand(i, g->dispatch_arg, target(i->ops[g->dispatch_arg]));
        Inst* ret = i->ty == Ty::Ptr ? local(8) : nullptr;
        if (ret) add_operand(i, ret);
        b->append(i);
        if (ret) cap[i] = read(ret);
    }

    void run(bool optimize) {
        if (optimize) find_loop_bounds();
        if (f.calls_setjmp) {
            for (Inst* i : insts_of(f))
                if (i->op == Op::Call && i->callee->is_runtime && i->callee->name == "setjmp" && !i->ops.empty())
                    if (Inst* a = origin(i->ops[0]); a->op == Op::Alloca) borrowed.insert(a);
        }
        bool collects = images.collects.contains(&f);
        if (collects) find_roots();
        // Preserve the original argument indices. Only the native entry can
        // import argument storage from the kernel.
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
                Inst* caller = collects && &f != images.m.main ? hidden() : zero;
                depth = &f == images.m.main ? word(4) : hidden();
                Vec<Inst*> args(f.params.size(), zero);
                if (&f != images.m.main) {
                    for (usize j = 0; j < f.params.size(); ++j) if (cap_param(f, j)) args[j] = hidden();
                    if (f.ret_ty == Ty::Ptr) result = hidden();
                }
                Inst *argc = nullptr, *argv = nullptr;
                for (Inst* i : old) {
                    if (i->op == Op::Arg || i->op == Op::Alloca) b->append(i);
                    if (i->op != Op::Arg) continue;
                    if (i->ty == Ty::Ptr) cap[i] = args[i->imm];
                    if (i->imm == 0) argc = i;
                    if (i->imm == 1) argv = i;
                }
                if (&f == images.m.main && argv) {
                    if (!argc || argc->ty != Ty::I32 || argv->ty != Ty::Ptr || f.params.size() != 2)
                        fatal("--pizlo-stack: unsupported main signature");
                    cap[argv] = out().make(Op::Call, Ty::I64, {argc, argv});
                    cap[argv]->callee = images.helper("__pz_start");
                }
                args_end = b->insts.back();
                if (f.calls_setjmp) {
                    scope = local(24); // struct __pz_scope
                    out().make(Op::Call, Ty::None, {scope, caller, word(i64(borrowed.size())), out().constant(Ty::I32, images.stress)})
                        ->callee = images.helper("__pz_enter");
                }
                for (Inst* i : old) if (i->op == Op::Alloca) {
                    if (borrowed.contains(i)) {
                        cap[i] = out().make(Op::Call, Ty::I64, {i, word(i->imm), depth, scope});
                        cap[i]->callee = images.helper("__pz_borrow");
                    } else {
                        allocation(i);
                    }
                }
                if (collects) {
                    frame = local(16);
                    write(frame, 0, caller);
                    if (images.slots) {
                        for (Inst* i : old) if (i->op == Op::Alloca)
                            write(frame, 16 + 8 * permanent++, cap[i]);
                        if (&f == images.m.main) for (i32 id : images.globals) if (id >= 0) {
                            Inst* d = out().make(Op::GlobalAddr, Ty::I64);
                            d->imm = id;
                            write(frame, 16 + 8 * permanent++, d);
                        }
                    }
                    frame->imm = 16 + 8 * permanent;
                }
            }
            for (Inst* i : old) {
                switch (i->op) {
                    case Op::Arg: case Op::Alloca: continue;
                    case Op::Call: call(i); continue;
                    case Op::MemCopy: bulk(i, false); break;
                    case Op::Load: case Op::Store: access(i); continue;
                    case Op::Ret:
                        if (result) write(result, 0, transfer(cap[i->ops[0]], out().offset(depth, -1)));
                        if (scope) out().make(Op::Call, Ty::None, {scope})->callee = images.helper("__pz_leave");
                        break;
                    case Op::Syscall: {
                        AsmOp k = asm_kind(i);
                        if (k == AsmOp::Trap && i->ops.empty()) break;
                        if (k == AsmOp::Barrier && i->ty == Ty::I64) break;
                        if ((k == AsmOp::AtomicLoad && i->ops.size() == 2) ||
                            (k == AsmOp::AtomicStore && i->ops.size() == 3 && i->ty == Ty::I64)) {
                            access(i);
                            continue;
                        }
                        fatal("--pizlo-stack: %s: unsupported %s", f.name.c_str(), op_name(i->op));
                    }
                    case Op::VMem:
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
            if (capture) fatal("--pizlo-stack: format output crosses a block boundary");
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

static void pizlo_stack(Module& m, bool stress, bool optimize) {
    // The lowerer's cached load locations point into blocks we split below.
    m.global_uses_ready = false;
    Pizlo::Images images{m, false, Vec<i32>(m.globals.size(), -1), Vec<i32>(m.strings.size(), -1), stress};
    for (Function* f : m.funcs)
        if (f->is_runtime && !f->user_body && f->name.starts_with("__pz_")) images.helpers[f->name] = f;

    UnorderedMap<Function*, usize> uses;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) {
            for (Function* g : f->fnptr_table)
                if (g && Pizlo::checked(g)) fatal("--pizlo-stack: native callback into %s", g->name.c_str());
            for (Inst* i : insts_of(*f))
                if (i->op == Op::Call && Pizlo::checked(i->callee))
                    fatal("--pizlo-stack: native callback into %s", i->callee->name.c_str());
            continue;
        }
        if (!f->fnptr_table.empty() || f->naked_asm)
            fatal("--pizlo-stack: %s: unsupported control transfer", f->name.c_str());
        verify_ptr(*f);
        if (!f->calls_setjmp) promote_allocas(*f);
        compute_rpo(*f);
        bool reads_arg = false, writes_or_calls = false;
        for (Inst* i : insts_of(*f)) {
            if (i->op == Op::Load && i->ops[0]->op == Op::Arg) reads_arg = true;
            if (i->op == Op::Store || i->op == Op::MemCopy || i->op == Op::Call || is_asm(i, AsmOp::AtomicStore))
                writes_or_calls = true;
            if (i->op != Op::Call) continue;
            Function* g = i->callee;
            if (g->is_runtime && !g->user_body) {
                auto it = images.helpers.find(pizlo_libc(g->name));
                if (it != images.helpers.end()) i->callee = it->second;
            }
            if (optimize && !i->callee->is_runtime) ++uses[i->callee];
        }
        // Generic checks inflate a reader's cost before FTLC sees its caller's
        // constant bounds. Let the native inliner use its loop hint budget.
        if (optimize && !f->is_runtime && reads_arg && !writes_or_calls) f->declared_inline = true;
        verify_ptr(*f);
        images.slots |= any_inst(*f, [](const Inst* i) {
            return i->mem == Ty::Ptr ||
                   (is_asm(i, AsmOp::AtomicLoad) && i->ty == Ty::Ptr) ||
                   (is_asm(i, AsmOp::AtomicStore) && i->ops.size() >= 3 && i->ops[2]->ty == Ty::Ptr) ||
                   (Pizlo::parses_number(i) && i->ops.size() > 1 && i->ops[1]->op != Op::Const);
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
        if (!Pizlo::checked(f) || f->is_runtime || f->calls_setjmp || f->low_isa || f->no_popcnt) continue;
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
                any_inst(*g, [](const Inst* v) { return v->op == Op::Alloca || v->ty == Ty::V512; }) ||
                !any_inst(*g, [](const Inst* v) { return v->op == Op::Ret; })) continue;
            if (search || any_of(i->ops, [](Inst* arg) { return arg->op == Op::Alloca; })) calls.push_back(i);
        }
        if (calls.empty()) continue;
        inline_call_sites(*f, calls);
        compute_rpo(*f);
        promote_allocas(*f);
        verify_ptr(*f);
    }
    // The checked call graph is closed. Propagate collection backwards from
    // the runtime entries, including through mutually recursive callers.
    UnorderedMap<Function*, Vec<Function*>> callers;
    Vec<Function*> work;
    for (Function* f : m.funcs) {
        if (!Pizlo::checked(f)) continue;
        for (Inst* i : insts_of(*f)) {
            if (i->op == Op::GlobalAddr) images.get(false, i32(i->imm));
            if (i->op != Op::Call) continue;
            Function* g = i->callee;
            if (g->is_runtime && !g->user_body) {
                const auto& name = g->name;
                if (name == "malloc" || name == "calloc" || name == "realloc" ||
                    name == "__ftlc_collect" || name == "setjmp")
                    if (images.collects.insert(g).second) work.push_back(g);
            }
            callers[g].push_back(f);
        }
    }
    while (!work.empty())
        for (Function* caller : callers[take_back(work)])
            if (images.collects.insert(caller).second) work.push_back(caller);

    // Promotion can leave cycles of phis that only feed each other. Publishing
    // their pointers as roots would keep those cycles live at every call.
    // Keep all non-phis: even an unused load still needs its check.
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
        if (Pizlo::checked(f)) Pizlo::Pass{images, *f, InstMap<Inst*>(*f)}.run(optimize);

    for (Function* f : m.funcs) {
        if (Pizlo::checked(f) && f != m.main) {
            usize extra = 1 + images.collects.contains(f) + (f->ret_ty == Ty::Ptr);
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
}

}
