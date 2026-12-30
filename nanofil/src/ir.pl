/*  The nanofil IR: modules of functions and data as ground Prolog
    terms, the contract between the frontend, the middle end, the
    interpreter and the backends. This module states its grammar and
    checks that a module is well formed.

    A function is a list of blocks; a block is phis, then instructions,
    then one jump. Temps are ground names; logic variables never appear
    in IR terms.

    ```diagram
    func(Name, Linkage, Ret, Params, Blocks)
    ┌───────────────────────────────┐
    │ entry block: first, no phis   │
    └───────────────┬───────────────┘
                    ▼
    ┌───────────────────────────────┐
    │ phis    phi(tmp(D), K, Pairs) │
    │ insts   let, store, call, loc │
    │ jump    goto, branch, ret ... │
    └───────────────────────────────┘
    ```

    ## Classes

    Every value has a class, one letter:

    | Class | Value |
    |---|---|
    | `w` | 32-bit integer (a word) |
    | `l` | 64-bit integer (a long) |
    | `s` | 32-bit float (single) |
    | `d` | 64-bit float (double) |
    | `x` | x87 80-bit extended float (C's `long double`; filc mode only, never a parameter, result, call argument or phi: docs/float.md) |
    | `p` | pointer: an address with its Fil-C capability (filc mode only) |
    | `a` | proven address: a pointer or named-local access that a check has cleared (checked stage only) |
    | `f` | proven function: a `p` that a function check has cleared (checked stage only) |

    A store's width may also be `b` (8 bits) or `h` (16 bits). A load
    and `ext` name the narrow types `sb` `ub` `sh` `uh` `sw` `uw`:
    signed or unsigned byte, halfword and word.

    ## Items

    The image checker reserves the atom `image_private(Owner,Name)` for a
    file-local function. Source modules must not supply this name.
    The checker adds the owner to distinguish function pointers across
    files and keeps the original spelling in the runtime's origin record.

    | Term | Means |
    |---|---|
    | `module(Items)` | Items are `func/5`, `data/4`, `alias/3` and optional `context/2` terms |
    | `func(Name, Linkage, Ret, Params, Blocks)` | a function, fields below |
    | `data(Name, Linkage, Align, Items)` | a data object, fields under Data |
    | `alias(Name, Linkage, Target)` | a second symbol Name, of linkage `export` or `weak`, for the function or data object Target the module defines (filc mode only; GNU's alias attribute) |
    | `context(Name, Records)` | explanatory binding, typed-origin, value, alias and site records; see provenance.pl |

    | Field of func | Is |
    |---|---|
    | Name | an atom, the symbol |
    | Linkage | `export`, `local`, or `weak` (filc mode only): exported, and a strong definition elsewhere replaces it |
    | Ret | `w`, `l`, `p`, `s`, `d`, `void`, `tuple([K1, K2])`, or `data` (filc mode only) |
    | Params | a list of `param(K, tmp(N))`, K one of `w` `l` `p` `s` `d` |
    | Blocks | a list of `block(Label, Phis, Insts, Jump)`, the entry block first |

    A `tuple([K1, K2])` return is two words, each Ki `l`, `p`, `s` or
    `d`: a struct of 9 to 16 bytes, its eightbytes as SysV classes them
    (filc mode only).

    A `data` function (Fil-C's `zreturn`, docs/zsys.md) returns by
    `ret(V)`, V of class `p`, the 8-byte words from V's address to its
    capability's upper bound, each with its capability, as libpizlo's
    `filc_prepare_to_return_with_data` does; a null V returns no words.
    It traps if V is not null and has no object, its object is freed, or
    V is not 8-aligned. A `data` function is variadic (variadic_func/1):
    it has only the generic entry. A call of one reads its result words
    from the returned ones, as through the generic entry, and traps if
    it reads more words than were returned.

    ## Phis and instructions

    | Term | Means |
    |---|---|
    | `phi(tmp(D), K, [Pred-Value])` | D is Value when control came from block Pred |
    | `let(tmp(D), K, Op, Args)` | D, of class K, is Op of Args (Ops below) |
    | `store(Width, Value, Addr)` | store Value at Addr; Width one of `b` `h` `w` `l` `p` `s` `d` |
    | `atomic_store(p, Value, Addr)` | (filc mode) store the pointer Value at Addr single-copy atomically, sequentially consistent (Fil-C's filc_store_ptr_atomic) |
    | `fence` | a sequentially consistent fence (`mfence`) |
    | `access(K, Addr, Size, Align)` | trap as a K (`read` or `write`) access of Size (8, 16, 32 or 64) bytes at Addr with alignment Align (1, 2, 4 or 8) would, and access nothing: a vector's full-width check before its chunks (docs/vector-access.md) |
    | `touch(tmp(Q))` | checked stage: use the proof Q of the check just before it, and do nothing else (pizlonated `access`) |
    | `asm_fixed(M, Ins, Outs)` | the fixed-register instruction M (asm_fixed_regs/3) on `w` inputs `R-V` in the registers M reads, defining `w` temporaries `R-tmp(D)` from registers it writes (docs/asm-fixed.md) |
    | `local_alloc(Name, Size)` | create a zeroed, exact-sized invocation-local object, without an address value |
    | `local_load(tmp(D), K, T, Name, Off)` | checked load semantics at the fixed byte offset Off in Name |
    | `local_store(Width, Value, Name, Off)` | checked store semantics at the fixed byte offset Off in Name |
    | `call(Res, Callee, [arg(K, Value)])` | call Callee: `global(F)`, or (filc mode) a `p` temp |
    | `loc(File, Line)` | does nothing: the instructions after it, up to the next loc, come from line Line of File |
    | `raw_store(Width, Off, Value, Addr)` | checked stage: a non-pointer store at Addr+Off that does not check (Stages, below) |
    | `raw_store_pointer(Off, Value, Addr, Effects)` | checked stage: a pointer store whose ordered aux/barrier effects are explicit |
    | `raw_call(Res, Callee, Args)` | checked stage: call the proven function Callee (class `f`); argument, result and exception handling are as for `call` |
    | `flight(tmp(D), Op, Args, Lower)` | checked stage: construct a `p` from a 64-bit address calculation and an independently selected capability |

    A call's Res is one of `result(tmp(D), K)`, `void`, or
    `tuple([result(tmp(D1), K1), result(tmp(D2), K2)])`.

    Named locals are Fil-C-only. Their ground names have a separate
    namespace from temporaries. Each is declared once in the entry
    block, before its uses, and lives until this invocation exits.
    Functions with setjmp cannot contain them. Off is a signed 64-bit
    integer; an access outside [0, Size) traps, including every access
    to a zero-sized object. Pointer contents have ordinary capabilities,
    but a local's own native address is never a `p` value or heap lower.

    `flight` computes its address with `copy`, `add` or `sub`, using
    unsigned 64-bit arithmetic. Each argument is an `l` value or
    `address(P)`, the address bits of a `p` value. Lower is `none` or
    `lower(P)`, exactly P's capability identity, not an integer bound.
    The donors may differ: constructing a pair proves nothing about
    access. No getter, check, memory access or safepoint occurs inside
    flight; both components become one rooted `p` result. Projections
    occur only here and cannot read globals or proof classes.

    ## Jumps

    | Jump | Means |
    |---|---|
    | `goto(L)` | go to L |
    | `branch(V, L1, L2)` | go to L1 if V is nonzero, else to L2 |
    | `ret(V)` | return V |
    | `rets([V1, V2])` | return a tuple |
    | `ret` | return from a `void` function |
    | `unreachable` | stop the program (a trap instruction) |

    A jump's target may be `poll(L)`: a pollcheck on the edge, after the
    phis' copies, then L. A pollcheck is a safepoint: the thread may run
    signal handlers and answer the collector.

    ## Ops

    The Op of a `let(tmp(D), K, Op, Args)`; op_kind/2 and valid_op/1
    state these sets once, op_result_ok/3 and op_arg_classes/4 the
    classes.

    | Op | Result K | Args | Means |
    |---|---|---|---|
    | `add` `sub` | any | `[K, K]`; at `p`, a `p` and an `l` offset | |
    | `mul` `div` | `w` `l` `s` `d` | `[K, K]` | |
    | `udiv` `rem` `urem` `and` `or` `xor` | `w` `l` | `[K, K]` | |
    | `sar` `shr` `shl` | `w` `l` | `[K, w]` | the count is read at `w` |
    | `neg` | `w` `l` `s` `d` | `[K]` | |
    | `select` | `w` `l` | `[w, K, K]`: C, X, Y | X if C is not 0, else Y; both are evaluated and the choice is not a branch |
    | `copy` | any | `[K]` | |
    | `cmp(Cond, K1)` | `w` `l`; `w` when K1 is a float | `[K1, K1]` | Cond for K1 `w` or `l`: `eq` `ne` `sle` `slt` `sge` `sgt` `ule` `ult` `uge` `ugt`; for `s` or `d`: `eq` `ne` `le` `lt` `ge` `gt` `o` `uo` |
    | `ext(T)` | `l` for `sw` `uw`; `w` or `l` for `sh` `uh` `sb` `ub` | `[w]` | extend the low bytes |
    | `ext(s)` | `d` | `[s]` | single to double |
    | `ext(s)` | `x` | `[s]` | single to extended |
    | `ext(d)` | `x` | `[d]` | double to extended |
    | `truncd` | `s` | `[d]` | double to single |
    | `truncx` | `s` `d` | `[x]` | extended to single or double |
    | `sqrt` | `s` `d` `x` | `[K]` | the square root, rounded to nearest (`sqrtss`, `sqrtsd`, `fsqrt`) |
    | `stosi` `stoui` / `dtosi` `dtoui` / `xtosi` `xtoui` | `w` `l` | `[s]` / `[d]` / `[x]` | float to signed or unsigned integer |
    | `swtof` `uwtof` / `sltof` `ultof` | `s` `d` | `[w]` / `[l]` | signed or unsigned integer to float |
    | `cast` | `w` `s` `l` `d` | `[s]` `[w]` `[d]` `[l]` | bitwise: `w` and `s`, `l` and `d` |
    | `load(T)` | as T: `l`, `p`, `s`, `d`; `w` or `l` for a narrow T | `[Addr]` | T one of `l` `sw` `uw` `sh` `uh` `sb` `ub` `p` `s` `d` |
    | `alloc(Align)` | the address class | `[l]`, the size | Align a power of two from 4 to 4096 |
    | `ptoi` | `l` | `[p]` | filc only |
    | `itop` | `p` | `[l]` | filc only |
    | `va_args` | `p` | `[const(N)]` | filc only: a cursor into the entry argument snapshot; N, non-negative, is the byte count of the fixed prefix |
    | `va_arg` | any | `[p]` | filc only: a load through a va_list address, advancing its cursor (reads and writes memory) |
    | `setjmp(Kind)` | `w` | `[p, w]`: Buf, SaveMask | filc only, below |
    | `check(Lo, Hi, Rights, Align)` | `a` | `[p]` | checked stage, below |
    | `check_ahead(Lo, Hi, Rights, Align, AHi)` | `a` | `[p]` | checked stage: `check(Lo, Hi, Rights, Align)` of which only [Lo, AHi) is its own access's requirement; the rest is anticipated (docs/schedule.md) |
    | `renew(Lo, Hi, Rights, Align)` | `a` | `[a, p]`: Q1, P | checked stage: renew an earlier heap proof's temporal facts (docs/m7.md, round 4) |
    | `renew_hull(Lo, Hi, Rights, Align)` | `a` | `[a, a, p]`: QL, QH, P | checked stage: a renew whose bounds the hull of two earlier heap proofs of P's object covers (docs/forward.md, multi-source renewal) |
    | `half_check(Bound, Lo, Hi, Rights, Align)` | `a` | `[a, p]`: Q1, P | checked stage: `check(Lo, Hi, Rights, Align)` of P, which tests only the bound Bound, `upper` or `lower`; Q1's earlier check of the same object proves the other (docs/half.md) |
    | `span_test(Lo, Hi)` | `w` | `[p]` | checked stage: 1 if the pointer's object contains [P+Lo, P+Hi), else 0; never traps (docs/m7.md, round 5) |
    | `renew_if(Lo, Hi, Rights, Align)` | `a` | `[p, w]`: P, G | checked stage: `check(Lo, Hi, Rights, Align)` of P, whose bounds part a passing span test G proves (docs/m7.md, round 5) |
    | `limit(Size)` | `l` | `[p]` | checked stage: an opaque snapshot of the pointer's bounds for Size-byte accesses; never traps (docs/bounds.md) |
    | `check_limit(Lo, Hi, Rights, Align)` | `a` | `[p, l]`: P, U | checked stage: `check(Lo, Hi, Rights, Align)` of P, its bounds tested against the limit U of P's lower (docs/bounds.md) |
    | `check_local(Name, Off, Bytes, Rights, Align)` | `a` | `[]` | checked stage: prove exact bounds and alignment for the named object, preserving its identity and offset |
    | `atomic_load(p)` | `p` | `[p]` | (filc mode) a single-copy atomic, sequentially consistent pointer load (Fil-C's filc_load_ptr_atomic) |
    | `cas(T)` | as `load(T)` | `[K, K, p]`: Expected, New, Addr | (filc mode) atomic compare-exchange, below; T one of `l` `sw` `uw` `sh` `uh` `sb` `ub` `p` |
    | `raw_cas(T, Off)` | as `cas(T)` | `[a, K, K]` | checked stage: `cas(T)` at A+Off, right after the check that covers it |
    | `raw_load(T, Off)` | as `load(T)`, except `p` | `[a]` | checked stage: a non-pointer load at A+Off that does not check |
    | `raw_load_pointer(Off, Effects)` | `p` | `[a]` | checked stage: read aux, resolve the lower, then read the primary address |
    | `check_function` | `f` | `[p]` | checked stage: trap unless the pointer designates a function object at its exact callable address |

    `cas(T)` takes `[Expected, New, Addr]`. In one sequentially
    consistent atomic step, it reads the old value of type T at Addr
    and writes New there if the old value equals Expected. It returns
    the old value with the same extension as `load(T)`. Equality compares
    the low bytes of T bit for bit.

    For `p`, equality compares only addresses. New can replace a pointer
    with the expected address and a different capability. The result
    includes both the old address and its capability, as in Fil-C's
    `filc_strong_cas_ptr`.

    An integer cas needs write rights and alignment to its width even
    when the comparison fails. The x86 instruction `lock cmpxchg` writes
    even on failure, and Fil-C traps a misaligned access to avoid a split
    lock. A pointer cas needs write rights to an aligned 8-byte slot.

    The checked form `raw_cas(T, Off)` immediately follows its own
    check. It cannot reuse a proof. A pointer cas operates only on the
    heap and has the effect list `[atomic_cas]`. Fil-C's helper checks
    again, ensures aux, applies the write barrier to New and boxes the
    slot. Ensuring aux may exit. New and Addr stay rooted throughout.

    Every cas ends every live proof. The C frontend lowers other atomic
    read-modify-write operations to cas loops in `c_lower.pl`.

    `setjmp(Kind)`: Kind is `setjmp`, `'_setjmp'` or `sigsetjmp`, and
    SaveMask must be `const(0)` except for `sigsetjmp`. It returns twice
    natively; the snapshot and restore contract is in docs/setjmp.md.

    `check(Lo, Hi, Rights, Align)` reads `[p P]`. It traps unless P's
    capability permits Rights (`read` or `write`) on [P+Lo, P+Hi) and
    P+Lo is Align-aligned (Align one of 1, 2, 4, 8, 16); otherwise its
    result is P, proven accessible.

    `check_ahead(Lo, Hi, Rights, Align, AHi)` reads `[p P]`, with
    Lo < AHi < Hi, and is exactly `check(Lo, Hi, Rights, Align)` of P:
    its access must lie in [Lo, AHi), and the bytes [AHi, Hi) are
    checked early. It is valid only where every path from its access
    reaches an access through P's base that needs those bytes, and
    reaches it first: before a call or other effect
    (ahead_transparent/1), a poll edge, an edge back or a return; its
    own access must be ahead_transparent/1 too (ahead_justified/3, docs/schedule.md). So it traps where the
    plain check would not only on executions that trap later anyway.

    `renew(Lo, Hi, Rights, Align)` reads `[a Q1, p P]`: Q1 is the proof
    of an earlier heap check of P1 that dominates it, whose bounds and
    alignment still hold since an object's bounds change only when it is
    freed, and P the pointer of the check it replaces, at a constant
    distance D from P1 through one base (pointer_distance/4; 0 is
    same_pointer/3), with its capability. Q1's check covers [Lo+D, Hi+D). It traps as `check(Lo, Hi, Rights,
    Align)` of P would if the object has been freed since, or if Rights
    is `write` and the object is read-only; otherwise its result is P,
    proven accessible. Q1 and P1 have one definition each, Q1's check
    covers [Lo, Hi) at Align, and the function has no setjmp
    (stage_func/6).

    `renew_hull(Lo, Hi, Rights, Align)` reads `[a QL, a QH, p P]` and is
    a renew of P whose bounds and alignment two earlier heap proofs
    give together: QL's check proves P's object from at or below P+Lo,
    QH's to at or above P+Hi, each of a pointer at an exact distance
    from P through one base (hull_renewable/8, docs/forward.md). It
    traps as the renew would.

    `half_check(Bound, Lo, Hi, Rights, Align)` reads `[a Q1, p P]` and
    is exactly `check(Lo, Hi, Rights, Align)` of P: it traps when the
    check would, with its reason, and is followed by the access it
    covers. Q1 is a single-definition heap proof of P1 (a renew's
    sources), P is at a distance D from P1 through one base
    (pointer_distance/4), taken signed modulo 2^64, and so has Q1's
    capability. Q1's check passed for [Lo1, Hi1) of P1. Bound `upper`
    needs Lo1 =< Lo + D: P's capability is not null and P+Lo is not
    below lower, so only the upper end is tested. Bound `lower` needs
    Hi + D =< Hi1: P+Hi is not above the upper that check saw, which
    changes only when the object is freed, so only the lower end and the
    free flag are tested. D + Lo - Lo1 and D + Hi - Hi1 lie within
    +-2^62 (near_offset/1) and the function has no setjmp (half_known/6,
    docs/half.md).

    `span_test(Lo, Hi)` reads `[p P0]`, with integers Lo < Hi. It is 1
    when P0's capability is an object's and lower =< P0+Lo < P0+Hi =<
    upper, addresses modulo 2^64 compared unsigned, and 0 otherwise (a
    null, function or external capability, a freed object). It never
    traps and reaches no safepoint.

    `renew_if(Lo, Hi, Rights, Align)` reads `[p P, w G]` and is exactly
    `check(Lo, Hi, Rights, Align)` of P: it traps when the check would,
    with its reason, and is followed by the access it covers. G has one
    definition, a span test of P0; P is P0 plus an offset through
    single-definition `add`, `sub` and `copy` flights with P0's lower;
    the offset's interval (guard_chain/3) shifted by [Lo, Hi) lies in
    the span test's [Lo, Hi); every name on the way has one definition
    and the function has no setjmp. When G is 1 only the free flag, the
    read-only flag for a write, and alignment are tested natively.

    `limit(Size)` reads `[p P0]`, with 0 < Size < 2^31. Its value is a
    snapshot of P0's capability and of its object's bounds, in an
    encoding the backend chooses; it never traps, reaches no safepoint,
    and is read only as a `check_limit`'s second argument
    (limit_reads/2). `check_limit(0, Size, Rights, Align)` reads
    `[p P, l U]` and is exactly `check(0, Size, Rights, Align)` of P,
    followed by the access it covers. U has one definition, a
    `limit(Size)` of P0 with one definition, P has P0's lower through
    single-definition flights (lower_chain/3), with any address, and
    the function has no setjmp. Natively the bounds are tested against
    the snapshot and the free flag (and for a write the read-only flag)
    at the access: an object's bounds change only when it is freed
    (docs/m7.md, round 4's lifetime lemma), which sets the free flag.

    `check_local` proves [Off, Off+Bytes) within the named object's
    exact size and 16-aligned base. Its adjacent raw access has offset
    zero. Pointer load/store effects are respectively
    `[aux_read, address_read]` and `[lower_write, address_write]`:
    explicit stack aux has neither a heap header nor a lower box.
    Validation selects this protocol by proof provenance, not list shape.

    ## Values

    | Value | Means |
    |---|---|
    | `tmp(Name)` | a temporary, defined once (SSA) |
    | `const(Integer)` | a number; at `s` or `d` an unsigned IEEE bit pattern (docs/float.md) |
    | `global(Name)` | the address of a function or data object, by its symbol |

    ## Data

    In `data(Name, Linkage, Align, Items)`, Align is a power of two
    from 1 to 4096, the payload's alignment, and Linkage is `export`,
    `local`, `ro(export)` or `ro(local)`, `ro` for read-only data (in
    .rodata), or `tls(export)` or `tls(local)` (filc mode only) for C's
    thread-local objects: each thread has its own instance, created
    and initialized with Items when that thread first takes the
    symbol's address. The interpreter runs one thread, so there it is
    an ordinary object. Linkage `init(ctor, Priority)` or
    `init(dtor, Priority)` (filc mode only) is an entry of the
    constructor (destructor) table, which the program runs before main
    (at exit) through the Fil-C runtime: Items is the one
    `item(p, sym(F, 0))` of a function F defined in the module, and
    Priority an integer from 0 to 65535, lower first, or `none`, after
    those with one. It is not an object: nothing may take its address,
    neither `global(Name)` nor another item's `sym(Name, _)`, and the
    interpreter does not run it. Linkage `weak` or `ro(weak)`
    (filc mode only) is `export` that a strong definition elsewhere
    replaces. Linkage `extern(weak)` (filc mode only), with Items `[]`,
    declares that Name, which the module does not define, is weak: if no
    object of the program defines it, `global(Name)` is a null pointer.
    It is not an object. Beside a definition of Name, `global(Name)` is
    the definition, which may not have local linkage: the declaration
    would make its symbols weak and global, and another object's Name
    could replace them.

    `data(Name, extern(variadic), 1, [])` keeps a directly called
    variadic function's [[thunk]] in the caller's file. The declaration
    defines no object. A separate `extern(weak)` declaration still
    requires a null check. Without the hint, external calls keep their
    shared thunks. Both forms check the function signature.

    Align is 1, 2, 4, 8 or 16. Items is a list of:

    | Item | Means |
    |---|---|
    | `item(W, const(N))` | N at width W |
    | `item(b, str(Chars))` | the bytes themselves, one character per byte (codes 0..255); a backend escapes them when it prints assembly |
    | `item(l, sym(Name, Off))` | the address of Name plus Off (plain mode) |
    | `item(p, sym(Name, Off))` | a pointer with the capability of Name (filc mode only) |
    | `zero(N)` | N zero bytes |

    Each item is one of these, with integer N and Off, an atom Name and
    W a width of width_bytes/2; a pointer item `item(p, sym(_, _))`
    starts at a multiple of 8 bytes into the object. Functions, data
    objects and aliases share a namespace (unique_names/1). External
    declarations do not define names.

    ## Modes

    A module is in one of two modes, told apart by what it uses
    (module_mode/2):

    | Mode | Means |
    |---|---|
    | `plain` | classes `w`, `l`, `s` and `d` only. Addresses are `l` values, and the plain backend (amd64.pl) compiles it to ordinary x86-64. |
    | `filc` | anything of class `p`, a tuple return, read-only data, a pointer-only op, or a call to a function the module does not define. Addresses are `p` values (flight pointers with a capability), `alloc` yields `p`, loads and stores take a `p` address, `p` arithmetic is `add` or `sub` of an `l` offset, and `ptoi` and `itop` convert. |

    In filc mode calls may name functions outside the module, or go
    through a `p` value. A call may name data the module defines; it
    traps (`not_a_function`), as the function check of native code does.
    It may not name an alias of data, nor, like a copy, a constructor or
    destructor table entry. A symbol `global(S)` is read only by
    `let(tmp(D), p, copy, [global(S)])`, which yields a pointer to the
    data or function object; S may be defined outside the module. See
    docs/m3.md and docs/m4.md.

    ## Stages

    A module is in one of two stages, told apart by its vocabulary:

    | Stage | Means |
    |---|---|
    | `unchecked` | as the frontend and the middle end write it. In filc mode, `load(T)` and `store` at a `p` address mean "Fil-C's access check, then the access". |
    | `checked` | after pizlonate.pl, what the Fil-C backend compiles: every check is explicit, and every cycle of the CFG has a poll edge. |

    In the checked stage a check yields a temporary of class `a`, a
    proven address, which only raw accesses read: `raw_load(T, Off)` and
    `raw_store(W, Off, V, A)`. The check that covers an access is its
    address operand's definition. A raw access its check does not cover
    is a bug of the pass, which the interpreter reports as the outcome
    `unchecked(Why)`.

    Pure pointer copies, add/sub and integer-to-pointer conversion use
    `flight` in checked IR; ordinary `p` copy remains only for getters.
    The middle end runs before pizlonation. Its entry point leaves a
    directly supplied checked module unchanged, even with `-O`.

    A `check_function` similarly yields class `f`, consumed only as
    the callee of the immediately following `raw_call`. It proves the
    target's identity, not a signature match: raw_call still selects
    fast or generic argument/result handling. A bad raw target reports
    `unchecked(not_a_function)`; traps from that handling or from the
    callee remain traps. Direct calls keep `call` and their ABI thunks.

    Pointer accesses carry the complete ordered list described by
    pointer_memory_effects/2. The list is executed, not an annotation.
    Each access is one instruction for liveness and layout, not an atomic
    transaction: aux_ensure may exit/re-enter or fail without returning.
    rooted_reload reloads the original p pair, not the ephemeral proof.
    The stored value also remains rooted through the whole instruction.

    Neither proof class crosses an intervening safepoint (a call, a
    pollcheck, alloc, setjmp, va_arg or getter), since a free may make it
    stale. Each check is followed immediately by its first use. The pointer
    store's internal ensure-aux/reload sequence is the existing Fil-C
    exception, not permission to move another effect between the pair.
    The atomic store's helper call (atomic_write), which may exit in its
    ensure-aux, is the same exception; both atomic effect lists are
    heap-only and end every live proof.

    A heap check's proof may also be read by later scalar raw accesses
    that it covers, while its evidence lasts (docs/m7.md): on every path
    from the check only evidence_preserving/1 instructions and unpolled
    edges come between, and neither the proof nor the checked pointer is
    redefined (a phi destination counts). Local and function proofs have
    one use.

    ## Variable names

    In the predicates below: M a module, Fn a function name, K a class,
    V an IR value, L a label.
*/
:- module(ir, [class_bits/2, modulus/2, half_modulus/2, op_arity/2,
               op_kind/2, valid_op/1, valid_module/1, repeated_getters/4, func_named/3, module_symbols/2,
               data_named/2, weak_defined/2, weak_declared/2, variadic_named/2, width_bytes/2,
               op_arg_classes/4, op_result_ok/3, call_result_ok/4,
               module_mode/2, module_stage/2, addr_class/2, variadic_func/1, setjmp_func/1,
               narrow_type/3, without_locs/2, access_size_align/3,
               jump_target/2, polls_every_cycle/1, temp_defs/3, implicit_flight/1, local_objects/2,
               pointer_memory_effects/2, single_definitions/3, guard_chain/3, lower_chain/3,
               asm_fixed_regs/3,
               same_pointer/3, pointer_distance/4, ahead_transparent/1]).

:- use_module(library(lists)).
:- use_module(library(assoc)).
:- use_module(library(ordsets)).
:- use_module(library(dcgs)).
:- use_module(cfg).
:- use_module(provenance, [code_items/2, valid_contexts/1]).

%! class(?K, ?Kind, ?Bits) is nondet.
%
%  K is a value class of Kind (int, pointer or float), Bits wide. Every
%  other fact about classes below follows from this table.

class(w, int, 32).
class(l, int, 64).
class(p, pointer, 64).
class(s, float, 32).
class(d, float, 64).
class(x, float, 80).

any_class(K) :- class(K, _, _).
int_class(K) :- class(K, int, _).
float_class(K) :- class(K, float, _).
numeric_class(K) :- int_class(K).
numeric_class(K) :- float_class(K).

%! class_bits(+K, -Bits) is semidet.
%
%  Bits is the width in bits of the numeric class K (w, l, s or d).

class_bits(K, Bits) :-
    numeric_class(K),
    class(K, _, Bits).

%! modulus(+K, -Mod) is semidet.
%
%  Mod is 2^bits(K): values of class K are the integers 0..Mod-1. A p
%  value's address has the modulus of l.

modulus(K, Mod) :-
    class(K, _, Bits),
    Mod is 1 << Bits.

%! half_modulus(+K, -Half) is semidet.
%
%  Half is half the modulus of the integer class K: the values Half..Mod-1
%  are negative when read as signed.

half_modulus(K, Half) :-
    class(K, int, Bits),
    Half is 1 << (Bits - 1).

%! width_bytes(+Width, -Size) is semidet.
%
%  A store of Width (b, h, or a class) writes Size bytes.

width_bytes(b, 1).
width_bytes(h, 2).
% class/3's widths, Bits // 8, as facts so that a call is deterministic.
width_bytes(w, 4).
width_bytes(l, 8).
width_bytes(p, 8).
width_bytes(s, 4).
width_bytes(d, 8).
width_bytes(x, 10).

%! addr_class(+Mode, ?K) is semidet.
%
%  K is the class of an address in a module of Mode (plain or filc).

addr_class(plain, l).
addr_class(filc, p).

%! op_arity(+Op, -N) is semidet.
%
%  Op takes N arguments; it fails for anything that is not an Op of the
%  grammar.

op_arity(Op, N) :-
    op_kind(Op, Kind),
    kind_arity(Kind, N).

kind_arity(additive, 2).
kind_arity(alu, 2).
kind_arity(shift, 2).
kind_arity(cmp, 2).
kind_arity(neg, 1).
kind_arity(select, 3).
kind_arity(copy, 1).
kind_arity(ptoi, 1).
kind_arity(itop, 1).
kind_arity(va_args, 1).
kind_arity(va_arg, 1).
kind_arity(setjmp, 2).
kind_arity(ext, 1).
kind_arity(load, 1).
kind_arity(atomic_load, 1).
kind_arity(cas, 3).
kind_arity(raw_cas, 3).
kind_arity(alloc, 1).
kind_arity(float_convert, 1).
kind_arity(float_to_int, 1).
kind_arity(int_to_float, 1).
kind_arity(cast, 1).
kind_arity(check, 1).
kind_arity(check_ahead, 1).
kind_arity(renew, 2).
kind_arity(renew_hull, 3).
kind_arity(half_check, 2).
kind_arity(span_test, 1).
kind_arity(renew_if, 2).
kind_arity(limit, 1).
kind_arity(check_limit, 2).
kind_arity(check_local, 0).
kind_arity(check_function, 1).
kind_arity(ld, 1).
kind_arity(ld_pointer, 1).

%! valid_op(+Op) is semidet.
%
%  Op is an instruction of the IR: one of op_kind/2's, with operands
%  from the sets below where it has them.

valid_op(cmp(Cond, K)) :- !, comparison(Cond, K).
valid_op(load(T)) :- !, load_type(T).
valid_op(alloc(Align)) :- !, alloc_align(Align).
valid_op(check(Lo, Hi, Rights, Align)) :- !,
    integer(Lo), integer(Hi), Lo < Hi,
    memberchk(Rights, [read, write]),
    memberchk(Align, [1, 2, 4, 8, 16]).
valid_op(check_ahead(Lo, Hi, Rights, Align, AHi)) :- !,
    valid_op(check(Lo, Hi, Rights, Align)),
    integer(AHi), Lo < AHi, AHi < Hi.
valid_op(renew(Lo, Hi, Rights, Align)) :- !,
    valid_op(check(Lo, Hi, Rights, Align)).
valid_op(renew_hull(Lo, Hi, Rights, Align)) :- !,
    valid_op(check(Lo, Hi, Rights, Align)).
valid_op(half_check(Bound, Lo, Hi, Rights, Align)) :- !,
    memberchk(Bound, [upper, lower]),
    valid_op(check(Lo, Hi, Rights, Align)).
valid_op(span_test(Lo, Hi)) :- !,
    integer(Lo), integer(Hi), Lo < Hi,
    Lo >= -9223372036854775808, Hi =< 9223372036854775807.
valid_op(renew_if(Lo, Hi, Rights, Align)) :- !,
    valid_op(check(Lo, Hi, Rights, Align)).
valid_op(limit(Size)) :- !,
    integer(Size), Size > 0, Size =< 2147483647.
valid_op(check_limit(Lo, Hi, Rights, Align)) :- !,
    valid_op(check(Lo, Hi, Rights, Align)).
valid_op(check_local(Name, Off, Bytes, Rights, Align)) :- !,
    ground(Name), local_offset(Off), integer(Bytes), Bytes > 0, Bytes =< 2147483647,
    memberchk(Rights, [read, write]), memberchk(Align, [1, 2, 4, 8, 16]).
valid_op(raw_load(T, Off)) :- !, load_type(T), T \== p, integer(Off).
valid_op(cas(T)) :- !, cas_type(T).
valid_op(raw_cas(T, Off)) :- !, cas_type(T), integer(Off).
valid_op(raw_load_pointer(Off, Effects)) :- !,
    integer(Off),
    ( pointer_memory_effects(load, Effects) ; pointer_memory_effects(local_load, Effects)
    ; pointer_memory_effects(atomic_load, Effects) ).
valid_op(Op) :- op_kind(Op, _).

%! pointer_memory_effects(?Access, ?Effects) is nondet.
%
%  Effects is the closed, ordered protocol of a pointer access of kind
%  Access: load, store, local_load, local_store, atomic_load,
%  atomic_store or cas. For an ordinary heap load, aux_read reads the
%  encoded lower (or none) and lower_resolve unboxes it without taking
%  the box's address. A store ensures aux (may exit), barriers the
%  value's lower (may call, cannot exit), reloads its destination p pair
%  from rooted storage, then writes the ordinary lower before the
%  primary address. No effect list may omit or reorder these
%  obligations; the backend executes the list, it is not an annotation.
pointer_memory_effects(load, [aux_read, lower_resolve, address_read]).
pointer_memory_effects(store,
    [aux_ensure, lower_barrier, rooted_reload, lower_write, address_write]).
% Proven nonescaping memory has an explicit stack aux, never a heap
% header or atomic box. These protocols are selected by check_local's
% provenance, not merely by a shorter effect list supplied by the caller.
pointer_memory_effects(local_load, [aux_read, address_read]).
pointer_memory_effects(local_store, [lower_write, address_write]).
% An atomic access delegates its whole protocol to Fil-C's helper, after
% the inline check: atomic_read is filc_load_ptr_atomic (the address,
% then the lower or the atomic box's pair, fenced); atomic_write is
% filc_store_ptr_atomic (its own check, ensure-aux, which may exit, the
% store barrier, a box allocated or reused, the pair stored atomically,
% then the address). Heap storage only: stack aux has no boxes.
pointer_memory_effects(atomic_load, [atomic_read]).
pointer_memory_effects(atomic_store, [atomic_write]).
% atomic_cas is filc_strong_cas_ptr_with_manual_tracking (its own check,
% ensure-aux, which may exit, the barrier of New, a box, then the
% address), named for raw_cas(p, _), which has no list of its own.
pointer_memory_effects(cas, [atomic_cas]).

%! access_size_align(?X, ?Size, ?Align) is nondet.
%
%  A load of type X or a store of width X accesses Size bytes, and Fil-C
%  requires its address to be Align-aligned: 8 for a pointer, whose
%  capability lives in the aux word of its 8-byte slot, else 1.

access_size_align(p, 8, 8).
access_size_align(cas(T), Size, Size) :- cas_type(T), cas_bytes(T, Size).
access_size_align(x, 10, 8).
access_size_align(X, Size, 1) :-
    (   width_bytes(X, Size), X \== p, X \== x
    ;   narrow_type(X, Size, _)
    ).

cmp_cond(eq).  cmp_cond(ne).
cmp_cond(sle). cmp_cond(slt). cmp_cond(sge). cmp_cond(sgt).
cmp_cond(ule). cmp_cond(ult). cmp_cond(uge). cmp_cond(ugt).

comparison(Cond, K) :- int_class(K), cmp_cond(Cond).
comparison(Cond, K) :- float_class(K), float_cond(Cond).
float_cond(eq). float_cond(ne). float_cond(le). float_cond(lt).
float_cond(ge). float_cond(gt). float_cond(o). float_cond(uo).

%! narrow_type(?T, ?Bytes, ?Signedness) is nondet.
%
%  The extension (and load) type T takes the low Bytes bytes of an
%  integer and extends them as Signedness says.
narrow_type(sw, 4, signed).   narrow_type(uw, 4, unsigned).
narrow_type(sh, 2, signed).   narrow_type(uh, 2, unsigned).
narrow_type(sb, 1, signed).   narrow_type(ub, 1, unsigned).


load_type(l). load_type(p).
load_type(d).
load_type(s).
load_type(x).
load_type(T) :- narrow_type(T, _, _).

% cas_type(?T): a cas may be of type T, cas_bytes(+T, -Bytes) wide.
cas_type(l). cas_type(p).
cas_type(T) :- narrow_type(T, _, _).
cas_bytes(l, 8). cas_bytes(p, 8).
cas_bytes(T, B) :- narrow_type(T, B, _).

% alloc_align(?Align), data_align(?Align): an alloc's alignment is a
% power of two from 4 to 4096, a data item's from 1 to 4096. Above 16,
% Fil-C allocates with filc_allocate_with_alignment and pads a data
% object before its header (docs/abi-findings.md).
alloc_align(Align) :- data_align(Align), Align >= 4.
data_align(Align) :- integer(Align), !,
    Align >= 1, Align =< 4096, Align /\ (Align - 1) =:= 0.
data_align(Align) :- between(0, 12, E), Align is 1 << E.

%! op_kind(?Op, ?Kind) is nondet.
%
%  Kind is the category of Op that its consumers dispatch on, so that
%  each can case-split on Kind in clause heads. Deterministic in mode
%  (+, -): one fact per op, indexed on the first argument.
%
%    additive  add sub: integer, or (filc) a p plus or minus an l offset
%    alu       mul div udiv rem urem and or xor: binary, integer only
%    shift     sar shr shl: the count is read at w
%    neg copy ptoi itop  each its own kind; copy may be of class p
%    select    a choice between two integers by a third
%    cmp ext load alloc  compounds
%    check ld   the checked stage: a check and a raw load

op_kind(add, additive).
op_kind(sub, additive).
op_kind(mul, alu).
op_kind(div, alu).
op_kind(udiv, alu).
op_kind(rem, alu).
op_kind(urem, alu).
op_kind(and, alu).
op_kind(or, alu).
op_kind(xor, alu).
op_kind(sar, shift).
op_kind(shr, shift).
op_kind(shl, shift).
op_kind(neg, neg).
op_kind(select, select).
op_kind(copy, copy).
op_kind(ptoi, ptoi).
op_kind(itop, itop).
op_kind(va_args, va_args).
op_kind(va_arg, va_arg).
op_kind(setjmp(Kind), setjmp) :- member(Kind, [setjmp, '_setjmp', sigsetjmp]).
op_kind(ext(s), float_convert).
op_kind(truncd, float_convert).
op_kind(ext(d), float_convert).
op_kind(truncx, float_convert).
op_kind(sqrt, float_convert).
op_kind(xtosi, float_to_int).
op_kind(xtoui, float_to_int).
op_kind(stosi, float_to_int).
op_kind(stoui, float_to_int).
op_kind(dtosi, float_to_int).
op_kind(dtoui, float_to_int).
op_kind(swtof, int_to_float).
op_kind(uwtof, int_to_float).
op_kind(sltof, int_to_float).
op_kind(ultof, int_to_float).
op_kind(cast, cast).
op_kind(cmp(_, _), cmp).
op_kind(ext(T), ext) :- narrow_type(T, _, _).
op_kind(load(_), load).
op_kind(atomic_load(p), atomic_load).
op_kind(cas(_), cas).
op_kind(raw_cas(_, _), raw_cas).
op_kind(alloc(_), alloc).
op_kind(check(_, _, _, _), check).
op_kind(check_ahead(_, _, _, _, _), check_ahead).
op_kind(renew(_, _, _, _), renew).
op_kind(renew_hull(_, _, _, _), renew_hull).
op_kind(half_check(_, _, _, _, _), half_check).
op_kind(span_test(_, _), span_test).
op_kind(renew_if(_, _, _, _), renew_if).
op_kind(limit(_), limit).
op_kind(check_limit(_, _, _, _), check_limit).
op_kind(check_local(_, _, _, _, _), check_local).
op_kind(check_function, check_function).
op_kind(raw_load(_, _), ld).
op_kind(raw_load_pointer(_, _), ld_pointer).

%! func_named(+M, +Name, -Func) is semidet.
%
%  Func is the func/5 term that defines Name in the module M, or in the
%  symbols(Index) that module_symbols/2 made of it.

func_named(module(Items), Name, Func) :-
    Func = func(Name, _, _, _, _),
    memberchk(Func, Items).
func_named(symbols(Index), Name, Func) :-
    get_assoc(func(Name), Index, f(Func, _)).

%! data_named(+M, +Name) is semidet.
%
%  The module M, or the one module_symbols/2 indexed, has data named
%  Name.

data_named(module(Items), Name) :-
    member(data(Name, Linkage, _, _), Items), Linkage \= extern(_), !.
data_named(symbols(Index), Name) :-
    get_assoc(data(Name), Index, _).

%! variadic_named(+M, +Name) is semidet.
%
%  The function named Name in M, or in the module module_symbols/2
%  indexed, is variadic (variadic_func/1), found without rescanning its
%  blocks at every call to it.

%! weak_defined(+M, +Name) is semidet.
%
%  M, or the module module_symbols/2 indexed, defines Name with linkage
%  `weak` (or `ro(weak)`), which another object's definition may replace.

weak_defined(Symbols, Name) :-
    (   func_named(Symbols, Name, func(_, weak, _, _, _)) -> true
    ;   data_item(Symbols, Name, data(_, Linkage, _, _)),
        memberchk(Linkage, [weak, ro(weak)])
    ).
data_item(module(Items), Name, D) :-
    D = data(Name, Linkage, _, _), member(D, Items), Linkage \= extern(_), !.
data_item(symbols(Index), Name, D) :-
    get_assoc(data(Name), Index, D).

%! weak_declared(+M, +Name) is semidet.
%
%  M, or the module module_symbols/2 indexed, declares Name weak
%  (linkage `extern(weak)`) without defining it.

weak_declared(module(Items), Name) :-
    memberchk(data(Name, extern(weak), _, []), Items).
weak_declared(symbols(Index), Name) :-
    get_assoc(weak(Name), Index, _).

variadic_named(module(Items), Name) :-
    func_named(module(Items), Name, F), variadic_func(F).
variadic_named(symbols(Index), Name) :-
    get_assoc(func(Name), Index, f(_, variadic)).

%! module_symbols(+M, -Symbols) is det.
%
%  Symbols indexes the functions and data of module M by name, for
%  func_named/3 and data_named/2: a large module (SQLite) calls
%  thousands of functions, and a scan of its items per call would be
%  quadratic. As memberchk/2 does, the first item of a name wins; in a
%  valid module each name has one item (unique_names/1).

module_symbols(module(Items), symbols(Index)) :-
    findall(Key-Value, ( member(Item, Items), symbol_entry(Item, Key, Value) ), Pairs0),
    keysort(Pairs0, Pairs1),        % stable: the first of a name stays first
    first_of_keys(Pairs1, Pairs),
    ord_list_to_assoc(Pairs, Index).

symbol_entry(F, func(Name), f(F, V)) :-
    F = func(Name, _, _, _, _),
    ( variadic_func(F) -> V = variadic ; V = fixed ).
symbol_entry(A, alias(Name), A) :-
    A = alias(Name, _, _).
symbol_entry(D, Key, D) :-
    D = data(Name, Linkage, _, _),
    ( Linkage == extern(weak) -> Key = weak(Name)
    ; Linkage == extern(variadic) -> Key = variadic(Name)
    ; Key = data(Name) ).

first_of_keys([], []).
first_of_keys([K-V|Ps0], [K-V|Ps]) :- drop_key(K, Ps0, Ps1), first_of_keys(Ps1, Ps).
drop_key(K, [K1-_|Ps0], Ps) :- K1 == K, !, drop_key(K, Ps0, Ps).
drop_key(_, Ps, Ps).

%! variadic_func(+Func) is semidet.
%
%  Func takes the entry argument snapshot (`va_args`) of a variadic
%  function, or returns `data`, which also needs the generic entry. The
%  snapshot's metadata is retained even if its cursor is unused.
variadic_func(func(_, _, Ret, _, _)) :- Ret == data, !.
variadic_func(func(_, _, _, _, Blocks)) :-
    member(block(_, _, Insts, _), Blocks),
    member(let(_, p, va_args, _), Insts), !.

%! setjmp_func(+Func) is semidet.
%
%  Func calls setjmp somewhere, reachable or not. Nonlocal returns
%  restore compiler slots, not mutable local memory, so transformations
%  must keep this boundary even in unreachable blocks: the passes leave
%  such a function alone and the backend gives it the reference emission
%  (docs/setjmp.md).
setjmp_func(func(_, _, _, _, Blocks)) :-
    member(block(_, _, Insts, _), Blocks),
    member(let(_, _, setjmp(_), _), Insts), !.

%% Module mode

%! module_mode(+M, -Mode) is det.
%
%  Mode is filc when anything in M has class p, uses a pointer-only op,
%  or calls a function M does not define (which only the Fil-C ABI can
%  reach), and plain otherwise.
%
%  The mode is inferred rather than stated: M uses a feature only filc
%  mode has, or it does not. Every rule above is such a feature, the
%  external call as much as class p. Stating the mode would mean a
%  module(Mode, Items) term or a Mode argument for valid_module/1,
%  run/5, promote and the backends, and a mode clause in each IR file,
%  for no case the inference gets wrong: a C module is filc unless it
%  uses none of these features (no memory, no pointers, no external
%  calls), and then validation, promotion and the interpreter treat it
%  alike in both modes; nanofil cc picks the Fil-C backend itself.

module_mode(module(Items), Mode) :-
    (   member(Item, Items),
        pointer_item(Item)
    ->  Mode = filc
    ;   member(func(_, _, _, _, Blocks), Items),
        member(block(_, _, Insts, _), Blocks),
        member(call(_, global(Callee), _), Insts),
        \+ memberchk(func(Callee, _, _, _, _), Items)
    ->  Mode = filc
    ;   Mode = plain
    ).

% pointer_item(+Item): Item has class p somewhere, or is read-only, weak
% or thread-local data or a weak function, which only filc mode models. The cuts commit to the first witness.
pointer_item(func(_, Linkage, Ret, Params, Blocks)) :-
    (   Linkage == weak
    ;   ( Ret == p ; Ret = tuple(_) ; Ret == data )
    ;   member(param(p, _), Params)
    ;   member(block(_, Phis, Insts, _), Blocks),
        (   member(phi(_, p, _), Phis)
        ;   member(Inst, Insts),
            pointer_inst(Inst)
        )
    ),
    !.
pointer_item(alias(_, _, _)).
pointer_item(data(_, Linkage, _, Items)) :-
    (   Linkage = ro(_)
    ;   Linkage = tls(_)
    ;   Linkage == weak
    ;   Linkage = extern(_)
    ;   memberchk(item(p, _), Items)
    ),
    !.

% pointer_inst(+Inst): Inst produces, stores, passes or calls through a p
% value, or converts one (ptoi). Several clauses may hold for one Inst.
pointer_inst(let(_, p, _, _)).
pointer_inst(let(_, x, _, _)).
pointer_inst(store(x, _, _)).
pointer_inst(let(_, _, ptoi, _)).
pointer_inst(let(_, _, setjmp(_), _)).
pointer_inst(store(p, _, _)).
pointer_inst(atomic_store(_, _, _)).
pointer_inst(call(result(_, p), _, _)).
pointer_inst(call(tuple(_), _, _)).
pointer_inst(call(_, _, Args)) :- memberchk(arg(p, _), Args).
pointer_inst(call(_, tmp(_), _)).
pointer_inst(let(_, K, _, _)) :- proof_class(K).
pointer_inst(raw_store(_, _, _, _)).
pointer_inst(raw_store_pointer(_, _, _, _)).
pointer_inst(let(_, _, raw_load_pointer(_, _), _)).
pointer_inst(raw_call(_, _, _)).
pointer_inst(flight(_, _, _, _)).
pointer_inst(local_alloc(_, _)).
pointer_inst(local_load(_, _, _, _, _)).
pointer_inst(local_store(_, _, _, _)).

%% Validation

%! valid_module(+M) is semidet.
%
%  M is a well-formed module. When it is not, throws
%  nanofil_error(Message) describing the first problem found, so callers
%  get a diagnostic rather than a silent failure. A few terms outside
%  the grammar (an item, instruction or jump of no known shape) make it
%  fail instead.
%
%  Functions are checked against a context
%    ctx(Symbols, Fn, Ret, LabelSet, TempClasses, PredMap, Mode)
%  where Symbols is the module's module_symbols/2, and whose three assocs map each label to t, each temporary to its class,
%  and each label to its sorted predecessors.

valid_module(M) :-
    M = module(All),
    code_items(All, Items),
    unique_names(Items),
    module_mode(M, Mode),
    module_stage(M, Stage),
    % forall/2: no choicepoint per item keeps its garbage alive.
    module_symbols(M, Symbols),
    forall(member(Item, Items), valid_item(Symbols, Mode, Stage, Item)),
    valid_contexts(All).

% unique_names(+Items): no two items define the same name. Functions,
% data and aliases share one namespace. External declarations define
% nothing. The interpreter's layout, the symbol table and the
% assembler would otherwise each pick a different item of the name.
unique_names(Items) :-
    findall(N, ( member(I, Items), defined_name(I, N) ), Ns),
    msort(Ns, Sorted),
    (   append(_, [N, N1|_], Sorted), N == N1
    ->  fn_error(N, '~w is defined more than once', [N])
    ;   true
    ).

defined_name(func(N, _, _, _, _), N).
defined_name(data(N, L, _, _), N) :- L \= extern(_).
defined_name(alias(N, _, _), N).

%! module_stage(+M, -Stage) is det.
%
%  Stage is checked when M uses any word of the checked stage (a check,
%  renew, span test, raw access, flight or a poll edge), else unchecked.
%  Like the mode, the stage is read off the vocabulary, never stated.
module_stage(module(Items), Stage) :-
    (   member(func(_, _, _, _, Blocks), Items),
        member(block(_, _, Insts, Jump), Blocks),
        (   member(Inst, Insts), checked_inst(Inst)
        ;   checked_jump(Jump)
        )
    ->  Stage = checked
    ;   Stage = unchecked
    ).

checked_inst(let(_, _, check(_, _, _, _), _)).
checked_inst(let(_, _, check_ahead(_, _, _, _, _), _)).
checked_inst(let(_, _, renew(_, _, _, _), _)).
checked_inst(let(_, _, renew_hull(_, _, _, _), _)).
checked_inst(let(_, _, half_check(_, _, _, _, _), _)).
checked_inst(let(_, _, span_test(_, _), _)).
checked_inst(let(_, _, renew_if(_, _, _, _), _)).
checked_inst(let(_, _, limit(_), _)).
checked_inst(let(_, _, check_limit(_, _, _, _), _)).
checked_inst(let(_, _, check_local(_, _, _, _, _), _)).
checked_inst(let(_, _, check_function, _)).
checked_inst(let(_, _, raw_load(_, _), _)).
checked_inst(let(_, _, raw_load_pointer(_, _), _)).
checked_inst(let(_, _, raw_cas(_, _), _)).
checked_inst(raw_store(_, _, _, _)).
checked_inst(raw_store_pointer(_, _, _, _)).
checked_inst(raw_call(_, _, _)).
checked_inst(flight(_, _, _, _)).
checked_inst(touch(_)).

checked_jump(goto(poll(_))).
checked_jump(branch(_, poll(_), _)).
checked_jump(branch(_, _, poll(_))).

%! valid_item(+M, +Mode, +Stage, +Item) is semidet.
%
%  Item, an item of M, is well formed.
valid_item(Symbols, Mode, Stage, func(Name, Linkage, Ret, Params, Blocks)) :-
    (   Blocks == [] -> fn_error(Name, 'function has no blocks', []) ; true ),
    (   memberchk(Linkage, [export, local]) -> true
    ;   Linkage == weak
    ->  (   Mode == filc -> true
        ;   fn_error(Name, 'weak linkage needs a Fil-C module', [])
        )
    ;   fn_error(Name, 'invalid function linkage ~w', [Linkage])
    ),
    ( (any_class(Ret) ; Ret == void ; Ret = tuple(_)) -> true
    ; Ret == data
    -> ( Mode == filc -> true ; fn_error(Name, 'return class data needs a Fil-C module', []) )
    ; fn_error(Name, 'invalid return class ~w', [Ret]) ),
    (   ( Ret == x ; member(param(x, _), Params)
        ; member(block(_, Phis, Is, _), Blocks),
          ( member(phi(_, x, _), Phis)
          ; member(call(CR, _, CA), Is), ( CR = result(_, x) ; memberchk(arg(x, _), CA) ) ) )
    ->  fn_error(Name, 'class x is a parameter, result, call argument or phi', [])
    ;   true
    ),
    (   Ret = tuple(Ks),
        \+ ( Ks = [_, _], forall(member(K, Ks), memberchk(K, [l, p, s, d])) )
    ->  fn_error(Name,
                 'a tuple return is two words of class l, p, s or d, not ~w', [Ks])
    ;   true
    ),
    findall(Label, member(block(Label, _, _, _), Blocks), Labels),
    (   msort(Labels, Sorted), sort(Labels, Sorted) -> true
    ;   fn_error(Name, 'duplicate block label', [])
    ),
    temp_defs(Params, Blocks, Defs0),
    msort(Defs0, Defs),
    check_temp_classes(Name, Defs),
    % Labels, definitions and predecessors are indexed once, so checking
    % a function stays near linear in its size.
    findall(Label-t, member(Label, Labels), LabelPairs),
    list_to_assoc(LabelPairs, LabelSet),
    list_to_assoc(Defs, TempClasses),
    predecessors(Blocks, PredMap),
    Ctx = ctx(Symbols, Name, Ret, LabelSet, TempClasses, PredMap, Mode),
    % forall/2: validation binds nothing, and a choicepoint per block
    % would keep a large function's (sqlite3VdbeExec's) garbage alive.
    forall(member(Block, Blocks), valid_block(Ctx, Block)),
    Blocks = [block(Entry, _, _, _)|_],
    (   member(block(_, _, _, Jump), Blocks),
        jump_target(Jump, Entry)
    ->  fn_error(Name, 'jump to the entry block ~w', [Entry])
    ;   true
    ),
    proof_class_defs(Name, Params, Blocks),
    definitions_dominate(Name, Params, Blocks),
    valid_locals(Name, Params, Blocks),
    stage_func(Stage, Symbols, Name, Mode, Params, Blocks).
valid_item(Symbols, Mode, _, data(Name, Linkage, Align, Items)) :-
    (   integer(Align), data_align(Align) -> true
    ;   fn_error(Name, 'unsupported data alignment ~w', [Align])
    ),
    (   memberchk(Linkage, [export, local, ro(export), ro(local)]) -> true
    ;   memberchk(Linkage, [weak, ro(weak)])
    ->  (   Mode == filc -> true
        ;   fn_error(Name, 'weak linkage needs a Fil-C module', [])
        )
    ;   Linkage == extern(variadic)
    ->  (   Mode == filc, Items == [] -> true
        ;   fn_error(Name, 'a variadic declaration has no items, in a Fil-C module', [])
        )
    ;   Linkage == extern(weak)
    ->  (   Mode == filc, Items == [] -> true
        ;   fn_error(Name, 'a weak declaration has no items, in a Fil-C module', [])
        ),
        (   local_global(Symbols, Name)
        ->  fn_error(Name, 'a weak declaration of ~w, which the module defines with local linkage', [Name])
        ;   true
        )
    ;   memberchk(Linkage, [tls(export), tls(local)])
    ->  (   Mode == filc -> true
        ;   fn_error(Name, 'thread-local data needs a Fil-C module', [])
        )
    ;   Linkage = init(Kind, Prio), memberchk(Kind, [ctor, dtor]),
        ( Prio == none -> true ; integer(Prio), between(0, 65535, Prio) )
    ->  (   Mode == filc, Items = [item(p, sym(F, 0))] -> true
        ;   fn_error(Name, 'a ~w entry is one function in a Fil-C module', [Kind])
        ),
        (   func_named(Symbols, F, _) -> true
        ;   fn_error(Name, 'a ~w entry names ~w, which is no function of the module', [Kind, F])
        )
    ;   fn_error(Name, 'invalid data linkage ~w', [Linkage])
    ),
    forall((member(item(K, V), Items), float_class(K)),
           ( V = const(N), integer(N), modulus(K, Mod), N >= 0, N < Mod
           -> true ; fn_error(Name, 'invalid float data ~w', [V]) )),
    (   Mode == plain, memberchk(item(p, _), Items)
    ->  fn_error(Name, 'pointer data items need a Fil-C module', [])
    ;   Mode == filc, memberchk(item(l, sym(Sym, _)), Items)
    ->  fn_error(Name, 'a pointer in a Fil-C module is item(p, sym(~w, _))',
                 [Sym])
    ;   true
    ),
    forall(member(item(_, str(Cs)), Items),
           ( maplist(byte_char, Cs) -> true
           ; fn_error(Name, 'str/1 holds characters of codes 0..255', []) )),
    forall(member(Item, Items),
           ( data_item_shape(Item) -> true
           ; fn_error(Name, 'invalid data item ~w', [Item]) )),
    forall(member(item(_, sym(S, _)), Items),
           ( data_item(Symbols, S, data(_, init(_, _), _, _))
           -> fn_error(Name, 'sym(~w, _) names a constructor or destructor table entry', [S])
           ; true )),
    pointer_items_aligned(Name, Items, 0).

% An alias names a function or a data object the module defines, its
% target, and no other item defines its name. Its kind is the
% target's: a call names it only if the target is a function.
valid_item(Symbols, Mode, _, alias(Name, Linkage, Target)) :-
    (   Mode == filc -> true
    ;   fn_error(Name, 'an alias needs a Fil-C module', [])
    ),
    (   memberchk(Linkage, [export, weak]) -> true
    ;   fn_error(Name, 'invalid alias linkage ~w', [Linkage])
    ),
    (   ( func_named(Symbols, Name, _) ; data_named(Symbols, Name) )
    ->  fn_error(Name, 'an alias and a definition share the name ~w', [Name])
    ;   true
    ),
    (   func_named(Symbols, Target, _) -> true
    ;   data_item(Symbols, Target, data(_, TL, _, _)), \+ memberchk(TL, [export, local, weak, ro(_), tls(_)])
    ->  fn_error(Name, 'an alias of ~w data is not supported', [TL])
    ;   data_named(Symbols, Target)
    ->  (   Symbols = symbols(Index),
            gen_assoc(func(F), Index, f(func(_, _, _, _, Bs), _)), F \== Name,
            member(block(_, _, Is, _), Bs), memberchk(call(_, global(Name), _), Is)
        ->  fn_error(Name, 'a call names ~w, an alias of the data ~w', [Name, Target])
        ;   true
        )
    ;   fn_error(Name, 'alias target ~w is not defined in the module', [Target])
    ).

% data_item_shape(+Item): Item is one of the header's data items.
data_item_shape(item(W, const(N))) :- atom(W), width_bytes(W, _), integer(N).
data_item_shape(item(b, str(Cs))) :- is_list(Cs).
data_item_shape(item(W, sym(S, Off))) :- memberchk(W, [l, p]), atom(S), integer(Off).
data_item_shape(zero(N)) :- integer(N), N >= 0.

% pointer_items_aligned(+Name, +Items, +Off): each pointer item of
% Items, from Off bytes into the object, starts at a multiple of 8, as
% the layout of its capability requires.
pointer_items_aligned(_, [], _).
pointer_items_aligned(Name, [Item|Items], Off0) :-
    (   Item = item(p, sym(_, _)), Off0 mod 8 =\= 0
    ->  fn_error(Name, 'pointer data item at offset ~w is not 8-aligned', [Off0])
    ;   true
    ),
    data_item_size(Item, Size),
    Off is Off0 + Size,
    pointer_items_aligned(Name, Items, Off).

data_item_size(zero(N), N).
data_item_size(item(b, str(Cs)), N) :- !, length(Cs, N).
data_item_size(item(W, _), N) :- width_bytes(W, N).

% byte_char(+C): C is a character that stands for one byte.
byte_char(C) :- atom(C), atom_length(C, 1), char_code(C, N), N =< 255.

%! local_objects(+Func, -Objects) is det.
%
%  Objects are Name-Size for Func's local_alloc declarations, in
%  instruction order. Their names are a namespace of their own, never
%  ordinary values.
local_objects(func(_, _, _, _, Blocks), Objects) :-
    findall(Name-Size,
            ( member(block(_, _, Is, _), Blocks),
              member(local_alloc(Name, Size), Is) ), Objects).

local_offset(Off) :- integer(Off), Off >= -9223372036854775808, Off < 9223372036854775808.

valid_locals(Fn, Params, Blocks) :-
    F = func(Fn, local, void, Params, Blocks),
    local_objects(F, Objects),
    findall(N, member(N-_, Objects), Names), sort(Names, Unique),
    ( length(Names, Count), length(Unique, Count) -> true
    ; fn_error(Fn, 'duplicate local allocation', []) ),
    ( Objects \== [], setjmp_func(F)
    -> fn_error(Fn, 'local storage in a returns-twice function', []) ; true ),
    Blocks = [block(Entry, _, _, _)|_],
    findall(N-I, (member(block(Entry, _, Is, _), Blocks),
                  nth0(I, Is, local_alloc(N, _))), Declared),
    ( length(Declared, Count) -> true
    ; fn_error(Fn, 'local allocation outside the entry block', []) ),
    forall((member(block(L, _, Is, _), Blocks), nth0(I, Is, Ins),
            local_reference(Ins, N)),
           ( memberchk(N-At, Declared), (L \== Entry ; At < I) -> true
           ; fn_error(Fn, 'local ~w is used before its declaration', [N]) )).

local_reference(local_load(_, _, _, N, _), N).
local_reference(local_store(_, _, N, _), N).
local_reference(let(_, _, check_local(N, _, _, _, _), _), N).

%! temp_defs(+Params, +Blocks, -Defs) is det.
%
%  Defs are Name-Class for every definition of a temporary: parameters,
%  then each block's phis and instructions, duplicates kept.
temp_defs(Params, Blocks, Defs) :-
    findall(N-K, member(param(K, tmp(N)), Params), ParamDefs),
    % One pass over each block's instructions, not one per form.
    findall(N-K,
            ( member(block(_, Phis, Insts, _), Blocks),
              (   member(phi(tmp(N), K, _), Phis)
              ;   member(I, Insts), inst_temp_def(I, N, K)
              ) ),
            BlockDefs),
    append(ParamDefs, BlockDefs, Defs).

inst_temp_def(let(tmp(N), K, _, _), N, K).
inst_temp_def(local_load(tmp(N), K, _, _, _), N, K).
inst_temp_def(flight(tmp(N), _, _, _), N, p).
inst_temp_def(asm_fixed(_, _, Outs), N, w) :- member(_-tmp(N), Outs).
inst_temp_def(I, N, K) :-
    call_result_args(I, Res, _),
    ( Res = result(tmp(N), K) ; Res = tuple(Tos), member(result(tmp(N), K), Tos) ).

% Both call forms have the same result and argument vocabulary; only
% the callee's proof obligation differs.
call_result_args(call(Res, _, Args), Res, Args).
call_result_args(raw_call(Res, _, Args), Res, Args).

% The compiler keeps the variadic pointer and setjmp buffers under
% internal names. The interpreter also needs a name for a pending trap.
reserved_temp(hidden(va_snapshot)).
reserved_temp(hidden(setjmp_buf(_))).
reserved_temp(hidden(doomed)).

% Sorting keeps repeated definitions adjacent, even when their classes agree.
check_temp_classes(Fn, Defs) :-
    forall(member(N-K, Defs),
           ( reserved_temp(N) -> fn_error(Fn, 'reserved temporary tmp(~w)', [N])
           ; temp_class(K) -> true
           ; fn_error(Fn, 'invalid class ~w', [K])
           )),
    (   append(_, [N-_, N-_|_], Defs)
    ->  fn_error(Fn, 'tmp(~w) is defined more than once', [N])
    ;   true
    ).

% predecessors(+Blocks, -PredMap): each label's sorted predecessors.
predecessors(Blocks, PredMap) :-
    findall(Target-Pred,
            ( member(block(Pred, _, _, Jump), Blocks),
              jump_target(Jump, Target)
            ),
            Edges0),
    sort(Edges0, Edges),
    empty_assoc(PredMap0),
    foldl(add_predecessor, Edges, PredMap0, PredMap).

add_predecessor(Target-Pred, PredMap0, PredMap) :-
    (   get_assoc(Target, PredMap0, Preds0) -> true ; Preds0 = [] ),
    append(Preds0, [Pred], Preds),
    put_assoc(Target, PredMap0, Preds, PredMap).

%! valid_block(+Ctx, +Block) is semidet.
%
%  Block's phis cover exactly its predecessors, and its instructions and
%  jump are well formed.
valid_block(Ctx, block(Label, Phis, Insts, Jump)) :-
    Ctx = ctx(_, Fn, _, _, _, PredMap, _),
    (   get_assoc(Label, PredMap, Preds) -> true ; Preds = [] ),
    maplist(valid_phi(Ctx, Label, Preds), Phis),
    maplist(valid_inst(Ctx), Insts),
    valid_jump(Ctx, Jump),
    (   Phis \== [], Preds == []
    ->  fn_error(Fn, 'phi in block ~w, which has no predecessors', [Label])
    ;   true
    ).

%! jump_target(+Jump, -L) is nondet.
%
%  Jump can branch to the label L, with or without a pollcheck.
jump_target(goto(T), L) :- edge_label(T, L).
jump_target(branch(_, T, _), L) :- edge_label(T, L).
jump_target(branch(_, _, T), L) :- edge_label(T, L).

% temp_class(?K): a temporary may have a value class or a proof class.
% Proofs live in no memory and are not values of C.
temp_class(K) :- any_class(K).
temp_class(K) :- proof_class(K).

proof_class(a).
proof_class(f).

%! proof_class_defs(+Fn, +Params, +Blocks) is det.
%
%  Only a check defines a proof temporary, and nothing passes one as a
%  call argument. Phis, parameters and call results would carry a proof
%  across an edge or a safepoint. (A check's own class is
%  op_result_ok/3's.)
proof_class_defs(Fn, Params, Blocks) :-
    (   (   member(param(K, _), Params)
        ;   member(block(_, Phis, Insts, _), Blocks),
            (   member(phi(_, K, _), Phis)
            ;   member(I, Insts), call_result_args(I, Res, Args),
                (   Res = result(_, K)
                ;   Res = tuple(Tos), member(result(_, K), Tos)
                ;   member(arg(K, _), Args)
                )
            )
        ), proof_class(K)
    ->  fn_error(Fn, 'class ~w is only a check''s result', [K])
    ;   true
    ).

%! definitions_dominate(+Fn, +Params, +Blocks) is det.
%
%  check_temp_classes/2 has already checked that each temporary has one
%  definition across all blocks. That parameter, phi or instruction must
%  dominate every reachable use. A phi reads its input at the end of
%  the corresponding predecessor if that predecessor is reachable.
definitions_dominate(Fn, Params, Blocks) :-
    func_cfg(Blocks, Cfg),
    cfg_idoms(Cfg, Idom),
    dom_intervals(Cfg, Idom, Intervals),
    findall(N-param, member(param(_, tmp(N)), Params), ParamSites),
    block_sites(Blocks, Pairs0, []),
    append(ParamSites, Pairs0, Pairs),
    keysort(Pairs, Sorted),
    list_to_assoc(Sorted, Sites),
    findall(L-End, ( member(block(L, _, Insts, _), Blocks), length(Insts, End) ),
            Ends0),
    list_to_assoc(Ends0, Ends),
    dominated_blocks(Blocks, dom(Fn, Sites, Intervals, Ends)).

% block_sites(+Blocks)//: N-at(L, I) for each definition of tmp(N), at
% index I of block L, a phi's at -1.
block_sites([]) --> [].
block_sites([block(L, Phis, Insts, _)|Bs]) -->
    phi_sites(Phis, L),
    inst_sites(Insts, L, 0),
    block_sites(Bs).

phi_sites([], _) --> [].
phi_sites([phi(tmp(N), _, _)|Phis], L) --> [N-at(L, -1)], phi_sites(Phis, L).

inst_sites([], _, _) --> [].
inst_sites([Inst|Insts], L, I) -->
    { findall(N-at(L, I), inst_def(Inst, N), Defs),
      I1 is I + 1 },
    seq(Defs),
    inst_sites(Insts, L, I1).

% dominated_blocks(+Blocks, +D): every use in the reachable blocks of
% Blocks (those with a dominator-tree interval) is dominated: an
% instruction's at its index, the jump's at the end of the block, and a
% phi's operand at the end of its predecessor, if that is reachable. D
% is dom(Fn, Sites, Intervals, Ends), Ends the number of instructions of
% each block. Plain recursion, not maplist/3 over closures, which
% Trealla copies with D at every call.
dominated_blocks([], _).
dominated_blocks([block(L, Phis, Insts, Jump)|Bs], D) :-
    D = dom(_, _, Intervals, _),
    (   get_assoc(L, Intervals, _)
    ->  dominated_insts(Insts, 0, End, L, D),
        jump_uses(Jump, Us),
        dominated_uses(Us, L, End, D),
        dominated_phis(Phis, D)
    ;   true
    ),
    dominated_blocks(Bs, D).

dominated_insts([], I, I, _, _).
dominated_insts([Inst|Insts], I, End, L, D) :-
    inst_uses(Inst, Us),
    dominated_uses(Us, L, I, D),
    I1 is I + 1,
    dominated_insts(Insts, I1, End, L, D).

dominated_uses([], _, _, _).
dominated_uses([N|Ns], L, I, D) :-
    dominated_use(D, L, I, N),
    dominated_uses(Ns, L, I, D).

dominated_phis([], _).
dominated_phis([phi(_, _, PVs)|Phis], D) :-
    dominated_phi_operands(PVs, D),
    dominated_phis(Phis, D).

dominated_phi_operands([], _).
dominated_phi_operands([P-V|PVs], D) :-
    D = dom(_, _, Intervals, Ends),
    (   V = tmp(N), get_assoc(P, Intervals, _)
    ->  get_assoc(P, Ends, End),
        dominated_use(D, P, End, N)
    ;   true
    ),
    dominated_phi_operands(PVs, D).

% dominated_use(+D, +L, +I, +N): the definition of tmp(N) dominates
% position I of block L.
dominated_use(dom(Fn, Sites, Intervals, _), L, I, N) :-
    (   get_assoc(N, Sites, Def),
        site_dominates(Def, L, I, Intervals)
    ->  true
    ;   fn_error(Fn, 'tmp(~w) is used in block ~w, which no definition dominates',
                 [N, L])
    ).

% site_dominates(+Def, +L, +I, +Intervals): the definition Def comes
% before position I of block L on every path from the entry.
site_dominates(param, _, _, _).
site_dominates(at(L, J), L, I, _) :- J < I.
site_dominates(at(D, _), L, _, Intervals) :-
    D \== L,
    dominates_by_interval(Intervals, D, L).

%! stage_func(+Stage, +Symbols, +Fn, +Mode, +Params, +Blocks) is det.
%
%  Fn's blocks are well formed for the module's Stage. A checked
%  function accesses memory only by raw accesses, each covered by a
%  check whose evidence still holds, and polls on every cycle.
stage_func(unchecked, _, _, _, _, _).
stage_func(checked, Symbols, Fn, Mode, Params, Blocks) :-
    stage_sources(Symbols, Params, Blocks, Sources),
    incoming_edges(Blocks, Incoming),
    empty_assoc(Exits0),
    foldl(checked_block(Fn-Sources, Mode, Incoming), Blocks, Exits0, _),
    limit_reads(Fn, Blocks),
    (   polls_every_cycle(Blocks) -> true
    ;   fn_error(Fn, 'a cycle without a poll edge in checked IR', [])
    ).

/* Evidence across edges (docs/m7.md): one pass in block order. A
   block's entry evidence is the intersection, over every incoming edge
   (both arms of a branch counted separately), of what the edge carries:
   the source's exit evidence on a plain edge from a block already
   processed, none on a poll edge or from a block not yet processed. A
   block with no incoming edge starts with none. Phi destinations then
   end the evidence that names them. */
checked_block(Fn-Sources, Mode, Incoming, block(L, Phis, Insts, _), Exits0, Exits) :-
    (   get_assoc(L, Incoming, Edges) -> true ; Edges = [] ),
    maplist(edge_evidence(Exits0), Edges, Sets),
    evidence_meet(Sets, Live0),
    foldl(phi_ends_evidence, Phis, Live0, Live1),
    evidence_index(Live1, Ev),
    checked_insts(Insts, Fn-Sources, Mode, Ev, ev(Live, _, _)),
    put_assoc(L, Exits0, Live, Exits).

% incoming_edges(+Blocks, -Incoming): each label's incoming edges as
% From-plain or From-poll, one per jump target, duplicates kept.
incoming_edges(Blocks, Incoming) :-
    findall(L-(From-Kind),
            ( member(block(From, _, _, Jump), Blocks),
              jump_edge(Jump, T), edge_kind(T, L, Kind) ),
            Pairs),
    empty_assoc(I0),
    foldl(add_edge, Pairs, I0, Incoming).

jump_edge(goto(T), T).
jump_edge(branch(_, T, _), T).
jump_edge(branch(_, _, T), T).

edge_kind(poll(L), L, poll) :- !.
edge_kind(L, L, plain).

add_edge(L-E, I0, I) :-
    (   get_assoc(L, I0, Es) -> true ; Es = [] ),
    put_assoc(L, I0, [E|Es], I).

edge_evidence(_, _-poll, []).
edge_evidence(Exits, From-plain, Live) :-
    (   get_assoc(From, Exits, Live) -> true ; Live = [] ).

% evidence_meet(+Sets, -Live): the facts in every one of Sets; none for
% no sets.
evidence_meet([], []).
evidence_meet([S|Ss], Live) :-
    maplist(sort, Ss, Os), include(in_every(Os), S, Live).

in_every(Os, F) :- forall(member(O, Os), ord_memberchk(F, O)).

/* Within a block evidence is ev(Facts, Names, ByQ): Facts the live/6
   facts, newest first; Names holds every name a fact mentions (perhaps
   more); ByQ each fact by its proof. A definition only scans Facts when
   Names has its name, which strict SSA makes rare, so a long block's
   validation is not quadratic in its checks. */
evidence_index(Facts, ev(Facts, Names, ByQ)) :-
    empty_assoc(E),
    foldl(fact_names, Facts, E, Names),
    reverse(Facts, Oldest),
    foldl(fact_by_proof, Oldest, E, ByQ).

fact_names(live(Q, P, _, _, _, _), N0, N) :-
    put_assoc(Q, N0, true, N1),
    ( P = tmp(X) -> put_assoc(X, N1, true, N) ; N = N1 ).

fact_by_proof(F, B0, B) :- F = live(Q, _, _, _, _, _), put_assoc(Q, B0, F, B).

evidence_none(ev([], E, E)) :- empty_assoc(E).

evidence_add(F, ev(Fs, Ns0, B0), ev([F|Fs], Ns, B)) :-
    fact_names(F, Ns0, Ns), fact_by_proof(F, B0, B).

evidence_kill(D, Ev0, Ev) :-
    Ev0 = ev(Fs0, Ns, _),
    (   get_assoc(D, Ns, _)
    ->  exclude(evidence_names(D), Fs0, Fs), evidence_index(Fs, Ev)
    ;   Ev = Ev0
    ).

phi_ends_evidence(phi(tmp(D), _, _), Live0, Live) :-
    exclude(evidence_names(D), Live0, Live).

%! checked_insts(+Insts, +Fn, +Mode, +Live, -LiveOut) is det.
%
%  Each check in Insts is followed by an access it covers, its first
%  use, so no safepoint can come between them; no other instruction
%  accesses memory unchecked. Live are the heap proofs `live(Q, P, Lo,
%  Hi, Rights, Align)` whose evidence still holds (docs/m7.md): a later
%  scalar raw access may read one that covers it. An instruction that is
%  not evidence_preserving/1 ends them all, and redefining Q or P ends
%  that one; LiveOut are those at the block's end. Local and function
%  proofs are used once, right away.
checked_insts([], _, _, Live, Live).
checked_insts([Inst|Insts], Fn-Sources, Mode, Live0, LiveOut) :-
    checked_inst_rest(Inst, Insts, Fn-Sources, Mode, Live0, Rest, Live),
    checked_insts(Rest, Fn-Sources, Mode, Live, LiveOut).

/* stage_sources(+Symbols, +Params, +Blocks, -src(Renews, Once, Ahead, Getters)): Renews maps
   each proof Q1 that a renew may read to check(P1, Lo1, Hi1, Align1):
   Q1 has one definition, a heap check or renew_if of tmp(P1), and P1
   one too, counting parameters, phis and every instruction form. Once
   maps each name with one definition to it (param for a parameter), for
   renew_if's guard (round 5) and check_limit's limit. Both are empty
   when the function has none of these ops, or has a setjmp, whose second return the CFG does not
   show. With strict SSA (definitions_dominate/3), Q1's check dominates
   the renew, so P1 and Q1 there hold the values the check saw
   (docs/m7.md, round 4); a renew_if proves the same bounds as the
   check it replaced. Ahead holds each check_ahead's proof that
   ahead_justified/3 accepts, empty with a setjmp too. Getters holds the
   repeated getter copies (repeated_getters/4), empty with a setjmp. */
stage_sources(Symbols, Params, Blocks, src(Renews, Once, Ahead, Getters)) :-
    empty_assoc(E),
    (   member(block(_, _, Is, _), Blocks), member(let(_, _, setjmp(_), _), Is)
    ->  Renews = E, Once = E, Ahead = E, Getters = E
    ;   \+ ( member(block(_, _, Is, _), Blocks),
              member(let(_, _, Op, _), Is), staged_op(Op) )
    ->  Renews = E, Ahead = E,
        % Hull coverage (docs/forward.md) reads Once for any function.
        single_definitions(Params, Blocks, Once),
        repeated_getters(Symbols, Blocks, Once, Getters)
    ;   single_definitions(Params, Blocks, Once),
        repeated_getters(Symbols, Blocks, Once, Getters),
        ahead_justified(Blocks, Once, Ahead),
        findall(Q1-check(P1, Lo1, Hi1, Al1),
                ( member(block(_, _, Is, _), Blocks),
                  member(let(tmp(Q1), a, Op, Args), Is),
                  renew_source_op(Op, Args, tmp(P1), Lo1, Hi1, Al1),
                  get_assoc(Q1, Once, _), get_assoc(P1, Once, _) ),
                Pairs),
        list_to_assoc(Pairs, Renews)
    ).

%! repeated_getters(+Symbols, +Blocks, +Once, -Getters) is det.
%
%  Getters maps D to G for each single-definition getter copy of
%  global(G), G defined in this module with local linkage, that another
%  copy of G dominates (below).

/* repeated_getters(+Symbols, +Blocks, +Once, -Getters): Getters maps D
   to G for each single-definition `let(tmp(D), p, copy, [global(G)])`
   that another copy of global(G) dominates: an earlier one in its
   block, or one in a block that strictly dominates it
   (dom_intervals/3). Unreachable blocks have none. G must be defined in
   this module with local linkage (local_global/2), so its getter is the
   one nanofil emits and no other module can interpose it. Such a copy
   is a repeated call of that getter (docs/forward.md, Getters): a call
   has returned before it in this activation, so it takes the fast path
   (or, inside an initialization on this thread, the recursive path),
   and reaches no safepoint, frees nothing and stores nothing. */
repeated_getters(Symbols, Blocks, Once, Getters) :-
    empty_assoc(E),
    findall(G-(L-I-D),
            ( member(block(L, _, Is, _), Blocks),
              nth0(I, Is, let(tmp(D), p, copy, [global(G)])),
              local_global(Symbols, G) ),
            Sites0),
    (   Sites0 == [] -> Getters = E
    ;   func_cfg(Blocks, Cfg), cfg_idoms(Cfg, Idom),
        dom_intervals(Cfg, Idom, Intervals),
        findall(D-G,
                ( member(G-(L-I-D), Sites0),
                  get_assoc(D, Once, _),
                  get_assoc(L, Intervals, _),
                  once(( member(G1-(L1-I1-_), Sites0), G1 == G,
                         (   L1 == L -> I1 < I
                         ;   dominates_by_interval(Intervals, L1, L)
                         ) )) ),
                Pairs0),
        sort(Pairs0, Pairs),
        list_to_assoc(Pairs, Getters)
    ).

% local_global(+Symbols, +G): G is a function or data item this module
% defines with local linkage (not exported, weak or extern): its getter
% is a local symbol only this module calls.
local_global(Symbols, G) :-
    (   func_named(Symbols, G, func(_, local, _, _, _)) -> true
    ;   Symbols = symbols(Index), get_assoc(data(G), Index, data(_, L, _, _)),
        memberchk(L, [local, ro(local), tls(local)])
    ).

staged_op(Op) :- renewing_op(Op).
staged_op(check_ahead(_, _, _, _, _)).

renewing_op(renew(_, _, _, _)).
renewing_op(renew_hull(_, _, _, _)).
renewing_op(renew_if(_, _, _, _)).
renewing_op(check_limit(_, _, _, _)).
renewing_op(half_check(_, _, _, _, _)).

renew_source_op(check(Lo, Hi, _, Al), [P], P, Lo, Hi, Al).
renew_source_op(check_ahead(Lo, Hi, _, Al, _), [P], P, Lo, Hi, Al).
renew_source_op(renew_if(Lo, Hi, _, Al), [P, _], P, Lo, Hi, Al).
renew_source_op(check_limit(Lo, Hi, _, Al), [P, _], P, Lo, Hi, Al).
% A half check is its check (docs/half.md).
renew_source_op(half_check(_, Lo, Hi, _, Al), [_, P], P, Lo, Hi, Al).

/* Scheduled checks (docs/schedule.md). ahead_justified(+Blocks, +Once,
   -Ahead): Ahead holds Q for each single-definition
   `let(tmp(Q), a, check_ahead(Lo, Hi, _, _, _), [P])` such that, right
   after its access, P's base B (a single-definition name on
   guard_chain/3 at an exact offset K) has need(B) >= K + Hi, with K and
   K + Lo inside the signed range (near_offset/1). The check's start
   B + K + Lo then lies at most 2^63 below the needed bytes' end B + H,
   so the two do not wrap past each other modulo 2^64: where the check
   fails at B + K + Hi, the later access ends beyond it
   (tests/unit.pl, schedule_validation; docs/rocq.md, "A need past
   2^64").

   need(B) = H at a point means: every path from it reaches a raw heap
   access through a pointer at an exact offset from B (well inside the
   signed range, near_offset/1) whose bytes reach B + H or beyond, and
   reaches it first: before any instruction that is not
   ahead_transparent/1, any poll edge, edge to the same or an earlier
   block, or the function's end (each of which ends the need), and
   before B is redefined. Computed backward
   in one pass over the blocks in reverse order:
   - a block's exit facts are the meet over its jump's edges, both arms
     of a branch counted: a plain edge to a later block carries that
     block's entry facts, any other edge none; a base present on every
     edge keeps the least H, and no edge means no facts;
   - an instruction that is not ahead_transparent/1 ends every fact;
     one that defines N ends N's fact; a raw access (not a cas) at a
     single-definition proof of P, at offset Off, of Size bytes, raises
     need(B) to at least K + Off + Size for each exact base B-i(K, K)
     of P;
   - phi destinations end their facts at the block's entry.
   Any edge into a later block was walked before, so one pass suffices.
   In the reference program every such access has its own check, which
   fails if those bytes are outside the object: so where this check
   fails early, the reference traps later on every path (unless
   something else traps first). */
ahead_justified(Blocks, Once, Ahead) :-
    empty_assoc(E),
    (   \+ ( member(block(_, _, Is, _), Blocks),
              member(let(_, _, check_ahead(_, _, _, _, _), _), Is) )
    ->  Ahead = E
    ;   proof_pointers(Blocks, Once, Ptrs),
        findall(L-N, nth0(N, Blocks, block(L, _, _, _)), OrderPairs),
        list_to_assoc(OrderPairs, Order),
        reverse(Blocks, Rev),
        foldl(ahead_block(Order, Once, Ptrs), Rev, E-[], _-Js),
        findall(Q-true, member(Q, Js), Pairs0), sort(Pairs0, Pairs),
        list_to_assoc(Pairs, Ahead)
    ).

% proof_pointers(+Blocks, +Once, -Ptrs): Q-P for each single-definition
% heap proof Q and the pointer P it proves.
proof_pointers(Blocks, Once, Ptrs) :-
    findall(Q-P, ( member(block(_, _, Is, _), Blocks),
                   member(let(tmp(Q), a, Op, Args), Is),
                   proof_pointer(Op, Args, P),
                   get_assoc(Q, Once, _) ),
            Pairs0),
    sort(Pairs0, Pairs), list_to_assoc(Pairs, Ptrs).

proof_pointer(check(_, _, _, _), [P], P).
proof_pointer(check_ahead(_, _, _, _, _), [P], P).
proof_pointer(renew(_, _, _, _), [_, P], P).
proof_pointer(renew_hull(_, _, _, _), [_, _, P], P).
proof_pointer(half_check(_, _, _, _, _), [_, P], P).
proof_pointer(renew_if(_, _, _, _), [P, _], P).
proof_pointer(check_limit(_, _, _, _), [P, _], P).

ahead_block(Order, Once, Ptrs, block(L, Phis, Is, J), In0-Js0, In-Js) :-
    get_assoc(L, Order, Pos),
    findall(F, ( jump_edge(J, T), ahead_edge(T, Pos, Order, In0, F) ), Fs),
    ahead_meet(Fs, Out),
    reverse(Is, RIs),
    empty_assoc(E),
    ahead_insts(RIs, Once, Ptrs, Out, E, Entry0, Js0, Js),
    foldl(phi_ends_need, Phis, Entry0, Entry),
    put_assoc(L, In0, Entry, In).

ahead_edge(poll(_), _, _, _, F) :- !, empty_assoc(F).
ahead_edge(T, Pos, Order, In0, F) :-
    (   get_assoc(T, Order, TPos), TPos > Pos, get_assoc(T, In0, F0) -> F = F0
    ;   empty_assoc(F)
    ).

% ahead_meet(+Facts, -Meet): the bases in every one of Facts, each with
% its least need; none for no facts.
ahead_meet([], E) :- empty_assoc(E).
ahead_meet([F|Fs], Meet) :-
    assoc_to_list(F, Ps),
    findall(B-H, ( member(B-H0, Ps), foldl(least_need(B), Fs, H0, H) ), Ms),
    list_to_assoc(Ms, Meet).

least_need(B, F, H0, H) :- get_assoc(B, F, H1), H is min(H0, H1).

% ahead_insts(+RevInsts, +Once, +Ptrs, +After, +AfterNext, -Before, +Js0, -Js):
% After are the facts after the first of RevInsts (the block's last
% instruction), AfterNext those after the instruction that follows it.
ahead_insts([], _, _, F, _, F, Js, Js).
ahead_insts([I|Is], Once, Ptrs, F0, Next, F, Js0, Js) :-
    (   I = let(tmp(Q), a, check_ahead(Lo, Hi, _, _, _), [P]),
        get_assoc(Q, Once, _),
        guard_chain(Once, P, Chain),
        member(tmp(N)-i(K, K), Chain), get_assoc(N, Once, _),
        near_offset(K), KLo is K + Lo, near_offset(KLo),
        get_assoc(N, Next, H), H >= K + Hi
    ->  Js1 = [Q|Js0]
    ;   Js1 = Js0
    ),
    ahead_step(I, Once, Ptrs, F0, F1),
    ahead_insts(Is, Once, Ptrs, F1, F0, F, Js1, Js).

ahead_step(I, Once, Ptrs, F0, F) :-
    (   ahead_transparent(I)
    ->  (   inst_temp_def(I, D, _), del_assoc(D, F0, _, F1) -> true ; F1 = F0 ),
        (   raw_access(I, Q, X, Off, _), X \= cas(_),
            access_size_align(X, Size, _),
            get_assoc(Q, Ptrs, P)
        ->  guard_chain(Once, P, Chain),
            foldl(raise_need(Once, Off, Size), Chain, F1, F)
        ;   F = F1
        )
    ;   empty_assoc(F)
    ).

raise_need(Once, Off, Size, B-i(K, K1), F0, F) :-
    (   K == K1, B = tmp(N), get_assoc(N, Once, _),
        H is K + Off + Size, near_offset(K), near_offset(H)
    ->  true,
        (   get_assoc(N, F0, H0), H0 >= H -> F = F0 ; put_assoc(N, F0, H, F) )
    ;   F = F0
    ).

% near_offset(+K): guard_chain/3's offsets are exact only modulo 2^64
% (class l wraps), so a need is counted only for offsets well inside
% the signed range, where the integer is the true distance: an access
% at B + 2^64 - 8 is at B - 8, and must not count as reaching past B.
near_offset(K) :- K >= -(1 << 62), K =< 1 << 62.

%! half_known(+Bound, +Lo, +Hi, +D0, +Lo1, +Hi1) is semidet.
%
%  A check of [Lo, Hi) at P, where P is P1 + D0 modulo 2^64 with P1's
%  capability, may test only Bound when a passed check of [Lo1, Hi1) at
%  P1 proves the other end (docs/half.md). D is D0 taken signed modulo
%  2^64. upper: P+Lo is E = D + Lo - Lo1 >= 0 bytes above P1+Lo1, which
%  was at or above lower, and with E =< 2^62 that sum cannot wrap, as
%  P1+Lo1 is a user address. lower: P+Hi is F = D + Hi - Hi1 =< 0 bytes
%  from P1+Hi1, at or below that check's upper; with F >= -2^62, P+Lo
%  taken signed is the true address, which the signed lower test reads
%  (and Hi - Lo =< 2^62 keeps P+Lo above -2^63).
half_known(Bound, Lo, Hi, D0, Lo1, Hi1) :-
    D is ((D0 + (1 << 63)) mod (1 << 64)) - (1 << 63),
    E is D + Lo - Lo1, F is D + Hi - Hi1,
    near_offset(E), near_offset(F), Hi - Lo =< 1 << 62,
    half_side(Bound, E, F).

half_side(upper, E, _) :- E >= 0.
half_side(lower, _, F) :- F =< 0.

phi_ends_need(phi(tmp(D), _, _), F0, F) :-
    ( del_assoc(D, F0, _, F) -> true ; F = F0 ).

%! ahead_transparent(+Inst) is semidet.
%
%  Inst may come between a check_ahead and the access whose need it
%  checks early (docs/schedule.md): it is evidence_preserving/1, so it
%  reaches no safepoint, calls nothing and cannot free, and it is not a
%  division, whose fault would end the program otherwise than a Fil-C
%  trap. Calls, allocation, getters, pointer stores, atomics, setjmp and
%  va_arg are not, nor are poll edges, which may run signal handlers.
ahead_transparent(I) :-
    evidence_preserving(I),
    \+ ( I = let(_, _, Op, _), memberchk(Op, [div, udiv, rem, urem]) ).

/* hull_renewable(+Sources, +Once, +P, +Lo, +Hi, +Align, +QL, +QH): a
   renew_hull of [Lo, Hi) at P may read QL and QH (docs/forward.md,
   multi-source renewal). Each is a single-definition heap proof in the
   renew-source table (a check that passed, at a point that dominates
   this one by strict SSA, in a function without setjmp) of a pointer
   at an exact distance from P through one base, so of P's object:
   QL's of [LoL, HiL) at PL, P = PL + DL, and QH's of [LoH, HiH) at PH,
   P = PH + DH, all modulo 2^64. With E = Lo + DL - LoL and
   F = HiH - Hi - DH both in [0, 2^62] and Hi - Lo =< 2^62:
   - P+Lo is E bytes above PL+LoL, which was at or above lower, and as
     PL+LoL is a user address (below 2^56) the sum does not wrap;
   - P+Hi is that plus Hi - Lo, and also F bytes below PH+HiH, which was
     at or below upper; both readings are below 2^63 + 2^62 + 2^56 and
     above -2^62 and equal modulo 2^64, so they are the same integer.
   So [P+Lo, P+Hi) lies in the object as both checks saw it. Its bounds
   change only when it is freed, which the renew's flag test catches;
   read-only is the object's, which the flag test reads too. Alignment
   comes from either source, as renew's: P+Lo is (Lo + D - Lo1) bytes
   from a check's Al1-aligned start. */
hull_renewable(Sources, Once, P, Lo, Hi, Align, tmp(NL), tmp(NH)) :-
    get_assoc(NL, Sources, check(PL, LoL, _, AlL)),
    get_assoc(NH, Sources, check(PH, LoH, HiH, AlH)),
    pointer_distance(Once, P, tmp(PL), DL),
    pointer_distance(Once, P, tmp(PH), DH),
    E is Lo + DL - LoL, F is HiH - Hi - DH, S is Hi - Lo,
    Limit is 1 << 62,
    E >= 0, E =< Limit, F >= 0, F =< Limit, S =< Limit,
    (   AlL mod Align =:= 0, E mod Align =:= 0
    ->  true
    ;   AlH mod Align =:= 0, (Lo + DH - LoH) mod Align =:= 0
    ).

%! pointer_distance(+Once, +P, +P1, -D) is semidet.
%
%  P's address is P1's plus D modulo 2^64, with P1's capability, at any
%  point both dominate: both reach one single-definition base B through
%  guard_chain/3 at exact offsets K and K1, and D = K - K1 (the
%  argument of same_pointer/3, which is the case D = 0 modulo 2^64).
pointer_distance(Once, P, P1, D) :-
    guard_chain(Once, P, Chain), guard_chain(Once, P1, Chain1),
    member(B-i(K, K), Chain), B = tmp(N), get_assoc(N, Once, _),
    member(B1-i(K1, K1), Chain1), B1 == B, !,
    D is K - K1.

%! single_definitions(+Params, +Blocks, -Once) is det.
%
%  Once maps each temporary with exactly one definition (temp_defs/3's
%  forms) to it: `param`, its phi, or its instruction.
single_definitions(Params, Blocks, Once) :-
    findall(N-param, member(param(_, tmp(N)), Params), D0),
    findall(N-Def,
            ( member(block(_, Phis, Insts, _), Blocks),
              (   member(Def, Phis), Def = phi(tmp(N), _, _)
              ;   member(Def, Insts), inst_temp_def(Def, N, _)
              ) ),
            D1),
    append(D0, D1, D), keysort(D, Sorted),
    once_pairs(Sorted, Pairs), list_to_assoc(Pairs, Once).

once_pairs([], []).
once_pairs([N-_, M-_|Ps], Once) :- N == M, !, drop_pairs(N, Ps, Rest), once_pairs(Rest, Once).
once_pairs([P|Ps], [P|Once]) :- once_pairs(Ps, Once).

drop_pairs(N, [M-_|Ps], Rest) :- N == M, !, drop_pairs(N, Ps, Rest).
drop_pairs(_, Ps, Ps).

%! guard_chain(+Once, +P, -Chain) is det.
%
%  Range guards (docs/m7.md, round 5, slice A). Chain is P-i(0, 0)
%  followed by B-i(Lo, Hi) for each base B of P: P has B's capability
%  and an address congruent modulo 2^64 to B's plus some X with
%  Lo =< X =< Hi, through single-definition flights add, sub and copy
%  whose lower donor is their address operand. Once maps each
%  single-definition name to its definition (single_definitions/3).
guard_chain(Once, P, Chain) :- guard_chain(Once, P, 0, 0, 0, Chain).

guard_chain(Once, P, Lo, Hi, Depth, [P-i(Lo, Hi)|Chain]) :-
    (   Depth < 64, P = tmp(X),
        get_assoc(X, Once, flight(_, Op, Args, lower(B))),
        flight_term(Op, Args, B, O, Sign),
        offset_interval(Once, O, l, 0, OLo, OHi)
    ->  (   Sign =:= 1 -> Lo1 is Lo + OLo, Hi1 is Hi + OHi
        ;   Lo1 is Lo - OHi, Hi1 is Hi - OLo
        ),
        Depth1 is Depth + 1,
        guard_chain(Once, B, Lo1, Hi1, Depth1, Chain)
    ;   Chain = []
    ).

flight_term(add, [address(B0), O], B, O, 1) :- B0 == B.
flight_term(sub, [address(B0), O], B, O, -1) :- B0 == B.
flight_term(copy, [address(B0)], B, const(0), 1) :- B0 == B.

/* offset_interval(+Once, +V, +K, +Depth, -Lo, -Hi): every value V of
   class K can hold, taken signed in K's width, lies in [Lo, Hi]; for l,
   the value is congruent modulo 2^64 to one in [Lo, Hi], which is all
   an address needs. A name needs one definition (Once) of the forms
   below, each sound for any operand values within their intervals; a w
   result must lie in [-2^31, 2^31), so no w arithmetic wraps. */
offset_interval(Once, V, K, D, Lo, Hi) :-
    empty_assoc(M0), offset_interval(Once, V, K, D, Lo, Hi, M0, _).

% offset_interval(+Once, +V, +K, +Depth, -Lo, -Hi, +Memo0, -Memo): as
% above, with each name's interval (or none) memoised, so an offset whose
% terms share names (x = x + x, repeated) is walked once per name.
offset_interval(_, const(C), K, _, V, V, M, M) :- !, integer(C), signed_value(K, C, V).
offset_interval(Once, tmp(N), K, Depth, Lo, Hi, M0, M) :-
    (   get_assoc(N-K, M0, R) -> M = M0
    ;   (   Depth < 32,
            get_assoc(N, Once, let(tmp(N), K, Op, Args)),
            Depth1 is Depth + 1,
            op_interval(Op, Args, K, Once, Depth1, Lo0, Hi0, M0, M1),
            interval_fits(K, Lo0, Hi0)
        ->  R = i(Lo0, Hi0)
        ;   R = none, M1 = M0
        ),
        put_assoc(N-K, M1, R, M)
    ),
    R = i(Lo, Hi).

interval_fits(w, Lo, Hi) :- Lo >= -2147483648, Hi =< 2147483647.
interval_fits(l, _, _).

signed_value(K, C, V) :-
    class_bits(K, Bits),
    U is C mod (1 << Bits),
    (   U >= 1 << (Bits - 1) -> V is U - (1 << Bits) ; V = U ).

narrow_range(ub, 0, 255).
narrow_range(uh, 0, 65535).
narrow_range(sb, -128, 127).
narrow_range(sh, -32768, 32767).

op_interval(ext(T), _, _, _, _, Lo, Hi, M, M) :- narrow_range(T, Lo, Hi), !.
op_interval(raw_load(T, _), _, _, _, _, Lo, Hi, M, M) :- narrow_range(T, Lo, Hi), !.
op_interval(ext(sw), [A], _, Once, D, Lo, Hi, M0, M) :- !,
    offset_interval(Once, A, w, D, Lo, Hi, M0, M).
op_interval(ext(uw), [A], _, Once, D, Lo, Hi, M0, M) :- !,
    offset_interval(Once, A, w, D, Lo, Hi, M0, M), Lo >= 0.
op_interval(copy, [A], K, Once, D, Lo, Hi, M0, M) :- !,
    offset_interval(Once, A, K, D, Lo, Hi, M0, M).
op_interval(and, Args, K, _, _, 0, Mask, M, M) :-
    ( Args = [_, const(C)] ; Args = [const(C), _] ),
    signed_value(K, C, Mask), Mask >= 0, !.
op_interval(urem, [_, const(C)], K, _, _, 0, Hi, M, M) :- !,
    class_bits(K, Bits), U is C mod (1 << Bits),
    U > 0, U =< 1 << (Bits - 1), Hi is U - 1.
op_interval(shl, [A, const(S)], K, Once, D, Lo, Hi, M0, M) :- !,
    class_bits(K, Bits), integer(S), S >= 0, S < Bits,
    offset_interval(Once, A, K, D, Lo0, Hi0, M0, M),
    Lo is Lo0 * (1 << S), Hi is Hi0 * (1 << S).
op_interval(mul, Args, K, Once, D, Lo, Hi, M0, M) :-
    ( Args = [A, const(C)] ; Args = [const(C), A] ), A \= const(_), !,
    signed_value(K, C, V),
    offset_interval(Once, A, K, D, Lo0, Hi0, M0, M),
    (   V >= 0 -> Lo is Lo0 * V, Hi is Hi0 * V ; Lo is Hi0 * V, Hi is Lo0 * V ).
op_interval(add, [A, B], K, Once, D, Lo, Hi, M0, M) :- !,
    offset_interval(Once, A, K, D, Lo1, Hi1, M0, M1),
    offset_interval(Once, B, K, D, Lo2, Hi2, M1, M),
    Lo is Lo1 + Lo2, Hi is Hi1 + Hi2.
op_interval(sub, [A, const(C)], K, Once, D, Lo, Hi, M0, M) :- !,
    signed_value(K, C, V),
    offset_interval(Once, A, K, D, Lo0, Hi0, M0, M),
    Lo is Lo0 - V, Hi is Hi0 - V.

%! same_pointer(+Once, +P, +P1) is semidet.
%
%  At any point both P and P1 dominate, they hold the same address and
%  capability: both reach one single-definition base B through
%  guard_chain/3 at point offsets equal modulo 2^64 (P == P1 included).
%  After B's last execution before that point, each definition on either
%  chain ran again, since each dominates it and B dominates each, so both
%  were computed from B's current value (docs/m7.md, round 4 addendum).
%  Once maps each single-definition name to its definition.
same_pointer(Once, P, P1) :-
    guard_chain(Once, P, Chain), guard_chain(Once, P1, Chain1),
    member(B-i(K, K), Chain), B = tmp(N), get_assoc(N, Once, _),
    member(B1-i(K1, K1), Chain1), B1 == B,
    (K - K1) mod (1 << 64) =:= 0, !.

% guard_covers(+Once, +P, +G, +Lo, +Hi): G is a single-definition span
% test of a single-definition P0 whose span contains P's [Lo, Hi) for
% every offset P can have from P0.
guard_covers(Once, P, tmp(GN), Lo, Hi) :-
    get_assoc(GN, Once, let(tmp(GN), w, span_test(GLo, GHi), [P0])),
    P0 = tmp(N0), get_assoc(N0, Once, _),
    guard_chain(Once, P, Chain),
    member(B-i(OLo, OHi), Chain), B == P0, !,
    GLo =< OLo + Lo, OHi + Hi =< GHi.

% limit_covers(+Once, +P, +U, +Lo, +Hi): U is a single-definition
% limit(Size) of a single-definition P0 whose lower P has (lower_chain/3),
% for exactly P's accesses [0, Size) (docs/bounds.md, hoisted checks).
limit_covers(Once, P, tmp(UN), 0, Size) :-
    get_assoc(UN, Once, let(tmp(UN), l, limit(Size), [P0])),
    P0 = tmp(N0), get_assoc(N0, Once, _),
    lower_chain(Once, P, P0).

%! lower_chain(+Once, +P, +B) is semidet.
%
%  P has B's lower: P is B, or a single-definition flight whose lower
%  donor has B's lower, whatever its address. At any point that P's
%  definitions dominate, P's lower is B's current one, by round 4's
%  dominance argument (docs/m7.md), since every name on the way has one
%  definition. Once maps each single-definition name to its definition.
lower_chain(Once, P, B) :- lower_chain(Once, P, B, 0).

lower_chain(_, P, B, _) :- P == B, !.
lower_chain(Once, tmp(X), B, Depth) :-
    Depth < 64,
    get_assoc(X, Once, flight(_, _, _, lower(D))),
    Depth1 is Depth + 1,
    lower_chain(Once, D, B, Depth1).

%! limit_reads(+Fn, +Blocks) is det.
%
%  A limit's value is an encoding only check_limit reads (docs/bounds.md):
%  no phi, jump or other instruction reads a name a limit defines, and a
%  check_limit reads one only as its second argument. Throws otherwise.
limit_reads(Fn, Blocks) :-
    findall(N-true, ( member(block(_, _, Is, _), Blocks),
                      member(let(tmp(N), _, limit(_), _), Is) ), Ps0),
    (   Ps0 == [] -> true
    ;   sort(Ps0, Ps), list_to_assoc(Ps, Limits),
        forall(member(block(L, Phis, Is, J), Blocks),
               (   forall(member(I, Is), inst_limit_reads(Fn, L, Limits, I)),
                   jump_uses(J, JUs), no_limit_read(Fn, L, Limits, JUs),
                   forall(( member(phi(_, _, PVs), Phis), member(_-tmp(N), PVs) ),
                          no_limit_read(Fn, L, Limits, [N])) ))
    ).

inst_limit_reads(Fn, L, Limits, let(_, _, check_limit(_, _, _, _), [P, U])) :- !,
    ( P = tmp(PN) -> no_limit_read(Fn, L, Limits, [PN]) ; true ),
    (   U = tmp(N), get_assoc(N, Limits, _) -> true
    ;   fn_error(Fn, 'a check_limit in block ~w reads ~w, which no limit defines', [L, U])
    ).
inst_limit_reads(Fn, L, Limits, I) :-
    inst_uses(I, Us), no_limit_read(Fn, L, Limits, Us).

no_limit_read(Fn, L, Limits, Us) :-
    (   member(N, Us), get_assoc(N, Limits, _)
    ->  fn_error(Fn, 'tmp(~w), a limit, is read in block ~w by other than a check_limit', [N, L])
    ;   true
    ).

checked_inst_rest(let(tmp(Q), a, check(Lo, Hi, Rights, Align), [P]), Insts, Fn-_, _,
                  Live0, Rest, Live) :- !,
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, check(Lo, Hi, Rights, Align), [P]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'check tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, check_ahead(Lo, Hi, Rights, Align, AHi), [P]), Insts,
                  Fn-src(_, _, Ahead, _), _, Live0, Rest, Live) :- !,
    (   get_assoc(Q, Ahead, _) -> true
    ;   fn_error(Fn, 'check_ahead tmp(~w): its early bytes are not needed on every path ahead, or a setjmp', [Q])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, AHi, Rights, Align),
        ahead_transparent(Access)
    ->  evidence_after(let(tmp(Q), a, check_ahead(Lo, Hi, Rights, Align, AHi), [P]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'check_ahead tmp(~w) is not followed by a transparent access in its own range', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, check_local(_, _, Bytes, Rights, Align), []),
                  Insts, Fn-_, _, Live0, Rest, Live) :- !,
    (   Insts = [Access|Rest],
        raw_access(Access, Q, _, 0, _),
        covered_access(Access, Q, 0, Bytes, Rights, Align),
        access_storage_effects(Access, local)
    ->  evidence_kill(Q, Live0, Live1),
        evidence_after(Access, Live1, Live)
    ;   fn_error(Fn, 'local check tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), f, check_function, _), Insts, Fn-_, _, _, Rest, Live) :- !,
    evidence_none(Live),
    (   Insts = [raw_call(_, tmp(Q), _)|Rest] -> true
    ;   fn_error(Fn, 'function check tmp(~w) is not followed by its raw call', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, renew(Lo, Hi, Rights, Align), [Q1, P]), Insts, Fn-src(Sources, Once, _, _), _,
                  Live0, Rest, Live) :- !,
    (   Q1 = tmp(N1), get_assoc(N1, Sources, check(P1, Lo1, Hi1, Al1)) -> true
    ;   fn_error(Fn, 'renew tmp(~w) of ~w: no single-definition heap check that covers it, or a setjmp', [Q, Q1])
    ),
    (   pointer_distance(Once, P, tmp(P1), D) -> true
    ;   fn_error(Fn, 'renew tmp(~w): ~w is not ~w\'s checked pointer tmp(~w)', [Q, P, Q1, P1])
    ),
    (   LoD is Lo + D, HiD is Hi + D,
        Lo1 =< LoD, HiD =< Hi1, Al1 mod Align =:= 0, (LoD - Lo1) mod Align =:= 0
    ->  true
    ;   fn_error(Fn, 'renew tmp(~w) of ~w: no single-definition heap check that covers it, or a setjmp', [Q, Q1])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, renew(Lo, Hi, Rights, Align), [Q1, P]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'renew tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, renew_hull(Lo, Hi, Rights, Align), [QL, QH, P]), Insts,
                  Fn-src(Sources, Once, _, _), _, Live0, Rest, Live) :- !,
    (   hull_renewable(Sources, Once, P, Lo, Hi, Align, QL, QH) -> true
    ;   fn_error(Fn, 'renew_hull tmp(~w) of ~w and ~w: no two single-definition heap checks of its object whose hull covers it, or a setjmp', [Q, QL, QH])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, renew_hull(Lo, Hi, Rights, Align), [QL, QH, P]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'renew_hull tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, half_check(Bound, Lo, Hi, Rights, Align), [Q1, P]), Insts,
                  Fn-src(Sources, Once, _, _), _, Live0, Rest, Live) :- !,
    (   Q1 = tmp(N1), get_assoc(N1, Sources, check(P1, Lo1, Hi1, _)),
        pointer_distance(Once, P, tmp(P1), D0),
        half_known(Bound, Lo, Hi, D0, Lo1, Hi1)
    ->  true
    ;   fn_error(Fn, 'half_check tmp(~w) of ~w: no single-definition heap check of its object that proves its ~w bound, or a setjmp', [Q, Q1, Bound])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, half_check(Bound, Lo, Hi, Rights, Align), [Q1, P]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'half_check tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, renew_if(Lo, Hi, Rights, Align), [P, G]), Insts, Fn-src(_, Once, _, _), _,
                  Live0, Rest, Live) :- !,
    (   guard_covers(Once, P, G, Lo, Hi) -> true
    ;   fn_error(Fn, 'renew_if tmp(~w): no single-definition span test that covers it, or a setjmp', [Q])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, renew_if(Lo, Hi, Rights, Align), [P, G]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'renew_if tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(let(tmp(Q), a, check_limit(Lo, Hi, Rights, Align), [P, U]), Insts, Fn-src(_, Once, _, _), _,
                  Live0, Rest, Live) :- !,
    (   limit_covers(Once, P, U, Lo, Hi) -> true
    ;   fn_error(Fn, 'check_limit tmp(~w): no single-definition limit of its pointer\'s lower for its size, or a setjmp', [Q])
    ),
    (   Insts = [Access|Rest],
        proof_use(Access, Q, Lo, Hi, Rights, Align)
    ->  evidence_after(let(tmp(Q), a, check_limit(Lo, Hi, Rights, Align), [P, U]), Live0, Live1),
        evidence_add(live(Q, P, Lo, Hi, Rights, Align), Live1, Live2),
        evidence_after(Access, Live2, Live)
    ;   fn_error(Fn, 'check_limit tmp(~w) is not followed by an access it covers', [Q])
    ).
checked_inst_rest(Inst, Insts, Fn-Sources, Mode, Live0, Insts, Live) :-
    (   Inst = let(tmp(D), p, copy, [global(G)]),
        Sources = src(_, _, _, Getters), get_assoc(D, Getters, G1), G1 == G
    ->  evidence_kill(D, Live0, Live)
    ;   evidence_after(Inst, Live0, Live)
    ),
    (   raw_access(Inst, Q, X, _, _)
    ->  (   reusing_access(Inst, X),
            Live0 = ev(_, _, ByQ),
            get_assoc(Q, ByQ, live(Q, P, Lo, Hi, Rights, Align)),
            (   covered_access(Inst, Q, Lo, Hi, Rights, Align) -> true
            ;   Sources = src(_, Once, _, _),
                hull_covered(Inst, Q, P, Lo, Align, Live0, Once)
            )
        ->  true
        ;   fn_error(Fn, 'a raw access at tmp(~w) that no live check covers', [Q])
        )
    ;   Inst = raw_call(_, _, _)
    ->  fn_error(Fn, 'a raw call whose target is not checked just before it', [])
    ;   Inst = touch(T)
    ->  fn_error(Fn, 'touch(~w) is not right after the heap check, renew or renew_if that defines it', [T])
    ;   Mode == filc, unchecked_access(Inst, What)
    ->  fn_error(Fn, '~w in checked IR, where every access is checked', [What])
    ;   implicit_flight(Inst)
    ->  fn_error(Fn, 'implicit pointer operation in checked IR; use flight', [])
    ;   true
    ).

% reusing_access(+Inst, +X): Inst, a raw access of type or width X, may
% read a live proof that is not its own check's: a scalar load or store,
% or a pointer load with the heap load effects, which read aux and box
% words only (docs/forward.md). A pointer store's ensure-aux may exit,
% and a cas is atomic; both keep their own check.
reusing_access(_, X) :- X \== p, X \= cas(_), !.
reusing_access(let(_, p, raw_load_pointer(_, Es), _), p) :- pointer_memory_effects(load, Es).

/* hull_covered(+Access, +Q, +P, +Lo, +Align, +Live, +Once): Access at
   proof Q of P, whose live fact's lower end is Lo at alignment Align,
   lies within the hull of the live facts of P's object
   (docs/forward.md). Each live fact live(Q1, P1, Lo1, Hi1, R1, _) with
   P1 at an exact distance D from P through one single-definition base
   (pointer_distance/4) shows that P+[Lo1+D, Hi1+D) is inside the
   object; an object is one interval, so every byte between the least
   such lower end and the greatest upper end is too. All the facts are
   live, so the object has not been freed since any of their checks; a
   write needs one of them with write rights (read-only is the
   object's). Alignment is Q's own, as covered_access/6 has it. Every
   offset and span end counts only well inside the signed range
   (near_offset/1): then each passed fact lies in an object far smaller
   than 2^62, and the integer hull is the true address interval. */
hull_covered(Access, Q, P, Lo, Align, ev(Facts, _, _), Once) :-
    raw_access(Access, Q, X, Off, Need),
    access_size_align(X, Size, AccessAlign), !,
    Align mod AccessAlign =:= 0, (Off - Lo) mod AccessAlign =:= 0,
    End is Off + Size, near_offset(Off), near_offset(End),
    findall(L1-H1-R1,
            ( member(live(_, P1, Lo1, Hi1, R1, _), Facts),
              pointer_distance(Once, P1, P, D), near_offset(D),
              L1 is Lo1 + D, H1 is Hi1 + D, near_offset(L1), near_offset(H1) ),
            Spans),
    once(( member(L1-_-_, Spans), L1 =< Off )),
    once(( member(_-H1-_, Spans), H1 >= End )),
    (   Need == read -> true ; once(member(_-_-write, Spans)) ).

% evidence_after(+Inst, +Live0, -Live): Live are the proofs of Live0
% whose evidence still holds after Inst (checked_insts/5).
evidence_after(Inst, Live0, Live) :-
    (   evidence_preserving(Inst)
    ->  (   inst_def(Inst, D)
        ->  evidence_kill(D, Live0, Live)
        ;   Live = Live0
        )
    ;   evidence_none(Live)
    ).

evidence_names(D, live(Q, P, _, _, _, _)) :- ( Q == D ; P == tmp(D) ).

%! evidence_preserving(+Inst) is semidet.
%
%  Inst reaches no safepoint and cannot free an object or change its
%  bounds or rights: pure arithmetic, comparison and conversion, pure
%  pointer construction, a heap check, a scalar raw access (object
%  headers lie outside every object's bounds) and a raw pointer load
%  (aux and box reads, no helper). Calls, alloc, getters, setjmp,
%  va_arg, pointer stores and the rest are not.
evidence_preserving(loc(_, _)).
evidence_preserving(touch(_)).
evidence_preserving(flight(_, _, _, _)).
evidence_preserving(let(_, a, check(_, _, _, _), _)).
evidence_preserving(let(_, a, check_ahead(_, _, _, _, _), _)).
evidence_preserving(let(_, a, renew(_, _, _, _), _)).
evidence_preserving(let(_, a, renew_hull(_, _, _, _), _)).
evidence_preserving(let(_, a, half_check(_, _, _, _, _), _)).
evidence_preserving(let(_, w, span_test(_, _), _)).
evidence_preserving(let(_, a, renew_if(_, _, _, _), _)).
evidence_preserving(let(_, l, limit(_), _)).
evidence_preserving(let(_, a, check_limit(_, _, _, _), _)).
evidence_preserving(let(_, _, raw_load(T, _), _)) :- T \== p.
evidence_preserving(let(_, p, raw_load_pointer(_, Es), _)) :-
    ( pointer_memory_effects(load, Es) ; pointer_memory_effects(local_load, Es) ), !.
evidence_preserving(raw_store(W, _, _, _)) :- W \== p.
evidence_preserving(let(_, _, Op, _)) :-
    memberchk(Op, [add, sub, mul, div, udiv, rem, urem, and, or, xor,
                   sar, shr, shl, neg, ptoi, cast, truncd,
                   stosi, stoui, dtosi, dtoui, swtof, uwtof, sltof, ultof,
                   ext(d), truncx, xtosi, xtoui, sqrt]).
evidence_preserving(let(_, _, cmp(_, _), _)).
evidence_preserving(let(_, _, ext(_), _)).
evidence_preserving(let(_, _, copy, Args)) :- \+ memberchk(global(_), Args).

%! implicit_flight(+Inst) is semidet.
%
%  Inst is a pure pointer operation (`add`, `sub`, `itop`, or a copy of a
%  temporary or constant at class p) whose address and lower sources
%  must be made explicit as `flight` before validation or emission of
%  checked IR. A copy of a symbol is not one: it calls the getter, an
%  effect.
implicit_flight(let(_, p, Op, _)) :- memberchk(Op, [add, sub, itop]).
implicit_flight(let(_, p, copy, [tmp(_)])).
implicit_flight(let(_, p, copy, [const(_)])).

% raw_access(?Inst, ?Q, ?X, ?Off, ?Rights): Inst is a raw load of type X
% or store of width X at tmp(Q)+Off, needing Rights.
raw_access(let(_, _, raw_load(T, Off), [tmp(Q)]), Q, T, Off, read).
raw_access(raw_store(W, Off, _, tmp(Q)), Q, W, Off, write).
raw_access(let(_, _, raw_load_pointer(Off, _), [tmp(Q)]), Q, p, Off, read).
raw_access(raw_store_pointer(Off, _, tmp(Q), _), Q, p, Off, write).
raw_access(let(_, _, raw_cas(T, Off), [tmp(Q)|_]), Q, cas(T), Off, write).

unchecked_access(let(_, _, load(T), _), load(T)).
unchecked_access(store(W, _, _), store(W)).
unchecked_access(let(_, _, atomic_load(T), _), atomic_load(T)).
unchecked_access(atomic_store(W, _, _), atomic_store(W)).
unchecked_access(let(_, _, cas(T), _), cas(T)).
unchecked_access(local_load(_, _, T, _, _), local_load(T)).
unchecked_access(local_store(W, _, _, _), local_store(W)).
unchecked_access(call(_, tmp(_), _), 'indirect call').
unchecked_access(access(_, _, _, _), access).

access_storage_effects(let(_, _, raw_load(_, _), _), _).
access_storage_effects(raw_store(_, _, _, _), _).
access_storage_effects(let(_, _, raw_cas(_, _), _), heap).
access_storage_effects(let(_, p, raw_load_pointer(_, Es), _), Storage) :-
    storage_effect_kind(Storage, load, Kind), pointer_memory_effects(Kind, Es).
access_storage_effects(raw_store_pointer(_, _, _, Es), Storage) :-
    storage_effect_kind(Storage, store, Kind), pointer_memory_effects(Kind, Es).

storage_effect_kind(heap, load, load).
storage_effect_kind(heap, store, store).
storage_effect_kind(heap, load, atomic_load).
storage_effect_kind(heap, store, atomic_store).
storage_effect_kind(local, load, local_load).
storage_effect_kind(local, store, local_store).

%! proof_use(+Access, +Q, +Lo, +Hi, +Rights, +Align) is semidet.
%
%  Access, right after the heap check, renew or renew_if that defines Q
%  over [Lo, Hi) with Rights and Align, uses its proof: a heap raw
%  access it covers, or a touch of Q, which accesses nothing
%  (docs/vector-access.md).
proof_use(touch(T), Q, _, _, _, _) :- !, T == tmp(Q).
proof_use(Access, Q, Lo, Hi, Rights, Align) :-
    covered_access(Access, Q, Lo, Hi, Rights, Align),
    access_storage_effects(Access, heap).

%! covered_access(+Access, +Q, +Lo, +Hi, +Rights, +Align) is semidet.
%
%  Access is a raw access at tmp(Q) within [Q+Lo, Q+Hi), as aligned as
%  it must be, and Rights allow it (write allows reading too).
covered_access(Access, Q, Lo, Hi, Rights, Align) :-
    raw_access(Access, Q, X, Off, Need),
    access_size_align(X, Size, AccessAlign), !,
    Lo =< Off, Off + Size =< Hi,
    Align mod AccessAlign =:= 0,
    (Off - Lo) mod AccessAlign =:= 0,
    rights_allow(Rights, Need).

rights_allow(write, _).
rights_allow(read, read).

%! polls_every_cycle(+Blocks) is semidet.
%
%  Every cycle of the control-flow graph of Blocks, unreachable blocks
%  included, has a poll edge: without them the graph is acyclic. A call
%  does not count, since the callee need not poll. Depth-first search,
%  with each label gray while on the path and done after.
polls_every_cycle(Blocks) :-
    findall(L-Ss,
            ( member(block(L, _, _, Jump), Blocks),
              findall(S, unpolled_edge(Jump, S), Ss) ),
            Pairs),
    list_to_assoc(Pairs, Graph),
    empty_assoc(Color0),
    findall(L, member(L-_, Pairs), Labels),
    acyclic_from_all(Labels, Graph, Color0, _).

unpolled_edge(goto(T), T) :- T \= poll(_).
unpolled_edge(branch(_, T, _), T) :- T \= poll(_).
unpolled_edge(branch(_, _, T), T) :- T \= poll(_).

% acyclic_from_all(+Ls, +Graph, +Color0, -Color): no cycle of Graph is
% reachable from Ls; a gray successor closes one. Plain recursion, since
% Trealla copies a closure's arguments, Graph included, at every call.
acyclic_from_all([], _, Color, Color).
acyclic_from_all([L|Ls], Graph, Color0, Color) :-
    (   get_assoc(L, Color0, C)
    ->  C == done, Color1 = Color0
    ;   put_assoc(L, Color0, gray, ColorG),
        get_assoc(L, Graph, Ss),
        acyclic_from_all(Ss, Graph, ColorG, ColorS),
        put_assoc(L, ColorS, done, Color1)
    ),
    acyclic_from_all(Ls, Graph, Color1, Color).

valid_phi(Ctx, Label, Preds, phi(_, K, Pairs)) :-
    Ctx = ctx(_, Fn, _, _, _, _, _),
    split_pairs(Pairs, PhiPreds0, Values),
    sort(PhiPreds0, PhiPreds),
    (   PhiPreds == Preds -> true
    ;   fn_error(Fn, 'phi in block ~w covers ~w but predecessors are ~w',
                 [Label, PhiPreds, Preds])
    ),
    maplist(valid_use(Ctx, K), Values).

% pairs_keys_values/3, without depending on library(pairs).
split_pairs([], [], []).
split_pairs([K-V|Ps], [K|Ks], [V|Vs]) :- split_pairs(Ps, Ks, Vs).

%! valid_inst(+Ctx, +Inst) is semidet.
%
%  Inst is well formed and reads each operand at a class its definition
%  allows. In filc mode a symbol is an operand only of copy, which
%  yields its pointer; the cut commits to that case before the general
%  clause for ins/4.
valid_inst(ctx(_, Fn, _, _, _, _, _), loc(File, Line)) :- !,
    (   atom(File), integer(Line) -> true
    ;   fn_error(Fn, 'bad source location loc(~q, ~q)', [File, Line])
    ).
valid_inst(ctx(_, Fn, _, _, _, _, filc), local_alloc(Name, Size)) :-
    ( ground(Name), integer(Size), Size >= 0, Size =< 2147483647 -> true
    ; fn_error(Fn, 'invalid local allocation ~w, ~w', [Name, Size]) ).
valid_inst(ctx(_, Fn, _, _, _, _, filc), local_load(tmp(_), K, T, _, Off)) :-
    ( load_type(T), load_result_ok(T, filc, K), local_offset(Off) -> true
    ; fn_error(Fn, 'invalid local load ~w, ~w, ~w', [K, T, Off]) ).
valid_inst(Ctx, local_store(W, V, _, Off)) :-
    Ctx = ctx(_, Fn, _, _, _, _, filc),
    ( store_value_class(W, K), local_offset(Off) -> true
    ; fn_error(Fn, 'invalid local store ~w, ~w', [W, Off]) ),
    valid_use(Ctx, K, V).
valid_inst(Ctx, flight(tmp(_), Op, Args, Lower)) :-
    Ctx = ctx(_, Fn, _, _, _, _, filc),
    (   memberchk(Op, [copy, add, sub]), op_arity(Op, N), length(Args, N)
    ->  true
    ;   fn_error(Fn, 'bad flight calculation ~w with ~w', [Op, Args])
    ),
    maplist(valid_flight_arg(Ctx), Args),
    valid_flight_lower(Lower, Ctx).
valid_inst(ctx(M, Fn, _, _, _, _, filc), let(_, p, copy, [global(S)])) :- !,
    not_init_entry(M, Fn, S).
valid_inst(Ctx, let(_, K, Op, Args)) :-
    Ctx = ctx(_, Fn, _, _, _, _, Mode),
    (   valid_op(Op) -> true
    ;   fn_error(Fn, 'unknown instruction ~w', [Op])
    ),
    (   op_arity(Op, N), length(Args, N) -> true
    ;   fn_error(Fn, 'bad instruction ~w with ~w', [Op, Args])
    ),
    (   op_result_ok(Mode, Op, K) -> true
    ;   fn_error(Fn, 'instruction ~w cannot have class ~w', [Op, K])
    ),
    (   Op == va_args,
        \+ (Args = [const(Off)], integer(Off), Off >= 0)
    ->  fn_error(Fn, 'va_args needs a non-negative constant', [])
    ;   true
    ),
    (   Op = setjmp(Kind), Kind \== sigsetjmp, Args \= [_, const(0)]
    ->  fn_error(Fn, 'setjmp and _setjmp need a zero SaveMask', [])
    ;   true
    ),
    op_arg_classes(Op, K, Mode, ArgClasses),
    maplist(valid_use(Ctx), ArgClasses, Args).
valid_inst(Ctx, atomic_store(W, Value, Addr)) :-
    Ctx = ctx(_, Fn, _, _, _, _, Mode),
    (   W == p, Mode == filc -> true
    ;   fn_error(Fn, 'atomic_store(~w, ...) needs a pointer in a Fil-C module', [W])
    ),
    valid_use(Ctx, p, Value),
    valid_use(Ctx, p, Addr).
valid_inst(_, fence).
valid_inst(Ctx, access(K, Addr, Size, Align)) :-
    Ctx = ctx(_, Fn, _, _, _, _, Mode),
    (   memberchk(K, [read, write]), integer(Size), memberchk(Size, [8, 16, 32, 64]),
        integer(Align), memberchk(Align, [1, 2, 4, 8])
    ->  addr_class(Mode, AddrClass), valid_use(Ctx, AddrClass, Addr)
    ;   fn_error(Fn, 'bad access ~w', [access(K, Addr, Size, Align)])
    ).
valid_inst(Ctx, touch(Q)) :-
    Ctx = ctx(_, Fn, _, _, _, _, _),
    (   nonvar(Q), Q = tmp(_) -> valid_use(Ctx, a, Q)
    ;   fn_error(Fn, 'bad touch ~w', [touch(Q)])
    ).
% Inputs are exactly class w, not an l read as w (docs/asm-fixed.md).
valid_inst(Ctx, asm_fixed(M, Ins, Outs)) :-
    Ctx = ctx(_, Fn, _, _, TempClasses, _, _),
    (   atom(M), asm_fixed_regs(M, Reads, Writes),
        is_list(Ins), split_pairs(Ins, Reads, Vs),
        is_list(Outs), split_pairs(Outs, Rs, Ds),
        ordered_subset(Rs, Writes),
        forall(member(D, Ds), ( nonvar(D), D = tmp(N), atom(N) )),
        sort(Ds, Sorted), length(Sorted, L), length(Ds, L)
    ->  maplist(valid_use(Ctx, w), Vs),
        (   member(tmp(N), Vs), get_assoc(N, TempClasses, K), K \== w
        ->  fn_error(Fn, 'fixed-register asm input tmp(~w) has class ~w, not w', [N, K])
        ;   true
        )
    ;   fn_error(Fn, 'bad fixed-register asm ~w', [asm_fixed(M, Ins, Outs)])
    ).
valid_inst(Ctx, store(Width, Value, Addr)) :-
    Ctx = ctx(_, Fn, _, _, _, _, Mode),
    (   Width == p, Mode == plain
    ->  fn_error(Fn, 'store(p, ...) needs a Fil-C module', [])
    ;   true
    ),
    store_value_class(Width, ValueClass),
    valid_use(Ctx, ValueClass, Value),
    addr_class(Mode, AddrClass),
    valid_use(Ctx, AddrClass, Addr).
valid_inst(Ctx, raw_store(Width, Off, Value, Addr)) :-
    Ctx = ctx(_, Fn, _, _, _, _, _),
    (   Width \== p, store_value_class(Width, ValueClass), integer(Off) -> true
    ;   fn_error(Fn, 'bad raw store raw_store(~w, ~w, ...)', [Width, Off])
    ),
    valid_use(Ctx, ValueClass, Value),
    valid_use(Ctx, a, Addr).
valid_inst(Ctx, raw_store_pointer(Off, Value, Addr, Effects)) :-
    Ctx = ctx(_, Fn, _, _, _, _, filc),
    (   integer(Off),
        ( pointer_memory_effects(store, Effects) ; pointer_memory_effects(local_store, Effects)
        ; pointer_memory_effects(atomic_store, Effects) )
    -> true
    ;   fn_error(Fn, 'bad pointer store offset/effects ~w, ~w', [Off, Effects])
    ),
    valid_use(Ctx, p, Value),
    valid_use(Ctx, a, Addr).
valid_inst(Ctx, call(Res, global(Callee), Args)) :-
    Ctx = ctx(M, Fn, _, _, _, _, Mode),
    not_init_entry(M, Fn, Callee),
    findall(K, member(arg(K, _), Args), ArgClasses),
    (   ( func_named(M, Callee, CalleeFunc) -> true
        ; M = symbols(Index), get_assoc(alias(Callee), Index, alias(_, _, Target)),
          func_named(M, Target, CalleeFunc)
        ),
        CalleeFunc = func(_, _, CalleeRet, Params, _)
    ->  findall(K, member(param(K, _), Params), ParamClasses),
        (   ( ParamClasses == ArgClasses
            ; variadic_func(CalleeFunc), append(ParamClasses, _, ArgClasses)
            ) -> true
        ;   fn_error(Fn, 'call to global(~w) passes ~w, expects ~w',
                     [Callee, ArgClasses, ParamClasses])
        ),
        call_result_ok(Fn, Callee, Res, CalleeRet)
    ;   Mode == filc -> true
    ;   fn_error(Fn, 'call to undefined function global(~w)', [Callee])
    ),
    forall(member(arg(K, V), Args), valid_use(Ctx, K, V)).
valid_inst(Ctx, call(_, Callee, Args)) :-
    Ctx = ctx(_, Fn, _, _, _, _, Mode),
    (   Mode == filc, Callee = tmp(_) -> valid_use(Ctx, p, Callee)
    ;   fn_error(Fn, 'bad callee ~w', [Callee])
    ),
    forall(member(arg(K, V), Args), valid_use(Ctx, K, V)).
valid_inst(Ctx, raw_call(_, Callee, Args)) :-
    valid_use(Ctx, f, Callee),
    forall(member(arg(K, V), Args), valid_use(Ctx, K, V)).

% not_init_entry(+M, +Fn, +S): global(S) does not name a constructor or
% destructor table entry, which is not an object (the header's Data):
% nothing may take its address or call it.
not_init_entry(M, Fn, S) :-
    (   data_item(M, S, data(_, init(_, _), _, _))
    ->  fn_error(Fn, 'global(~w) names a constructor or destructor table entry', [S])
    ;   true
    ).

% store_value_class(?Width, ?K): a store of Width reads its value at K.
store_value_class(b, w).
store_value_class(h, w).
store_value_class(K, K) :- any_class(K).

%! call_result_ok(+Fn, +Callee, +Res, +CalleeRet) is semidet.
%
%  The call site reads the result the way the callee returns it.
%  A mismatch raises nanofil_error/1. A data function lets the caller
%  choose how to read its words.
call_result_ok(_, _, _, data) :- !.
call_result_ok(_, _, void, _).
call_result_ok(Fn, Callee, tuple(Tos), Ret) :-
    findall(K, member(result(_, K), Tos), Ks),
    (   Ret == tuple(Ks) -> true
    ;   fn_error(Fn, 'reads the ~w result of global(~w) as tuple(~w)',
                 [Ret, Callee, Ks])
    ).
call_result_ok(Fn, Callee, result(_, K), Ret) :-
    to_result_ok(Ret, K, Fn, Callee).

% to_result_ok(+Ret, +K, +Fn, +Callee): a call site may read at class K
% the result of Callee, which returns Ret.
to_result_ok(void, _, Fn, Callee) :-
    fn_error(Fn, 'uses the result of void global(~w)', [Callee]).
to_result_ok(tuple(_), K, Fn, Callee) :-
    fn_error(Fn, 'reads the tuple result of global(~w) as ~w', [Callee, K]).
to_result_ok(Ret, K, Fn, Callee) :-
    any_class(Ret),
    class_result_ok(Ret, K, Fn, Callee).

% class_result_ok(+Ret, +K, +Fn, +Callee): as to_result_ok/4, for a
% result of class Ret. A long may be read as a word, nothing else
% changes class.
class_result_ok(Ret, K, Fn, Callee) :-
    (   (float_class(Ret) ; float_class(K)), Ret \== K
    ->  fn_error(Fn, 'reads the ~w result of global(~w) as ~w', [Ret, Callee, K])
    ;   K == l, Ret == w
    ->  fn_error(Fn, 'reads the w result of global(~w) as l', [Callee])
    ;   ( K == p, Ret \== p ; K \== p, Ret == p )
    ->  fn_error(Fn, 'reads the ~w result of global(~w) as ~w', [Ret, Callee, K])
    ;   true
    ).

% valid_jump(+Ctx, +Jump): Jump names existing labels and returns what
% the function's return class requires.
valid_jump(Ctx, goto(T)) :- target_exists(Ctx, T).
valid_jump(Ctx, branch(V, T1, T2)) :-
    valid_use(Ctx, w, V),
    target_exists(Ctx, T1),
    target_exists(Ctx, T2).
valid_jump(Ctx, ret(V)) :-
    Ctx = ctx(_, _, Ret, _, _, _, _),
    ret_value_ok(Ret, Ctx, V).
valid_jump(Ctx, rets(Vs)) :-
    Ctx = ctx(_, Fn, Ret, _, _, _, _),
    (   Ret = tuple(Ks), length(Ks, N), length(Vs, N)
    ->  maplist(valid_use(Ctx), Ks, Vs)
    ;   fn_error(Fn, 'ret of a tuple in a ~w function', [Ret])
    ).
valid_jump(Ctx, ret) :-
    Ctx = ctx(_, Fn, Ret, _, _, _, _),
    ret_void_ok(Ret, Fn).
valid_jump(_, unreachable).

% ret_value_ok(+Ret, +Ctx, +V): a function that returns Ret may return
% the one value V.
ret_value_ok(void, ctx(_, Fn, _, _, _, _, _), _) :-
    fn_error(Fn, 'ret with a value in a void function', []).
ret_value_ok(data, Ctx, V) :- valid_use(Ctx, p, V).
ret_value_ok(tuple(_), ctx(_, Fn, _, _, _, _, _), _) :-
    fn_error(Fn, 'ret of one value in a tuple function', []).
ret_value_ok(Ret, Ctx, V) :-
    any_class(Ret),
    valid_use(Ctx, Ret, V).

% ret_void_ok(+Ret, +Fn): a function that returns Ret may return
% nothing.
ret_void_ok(void, _).
ret_void_ok(tuple(_), Fn) :- fn_error(Fn, 'ret without a value', []).
ret_void_ok(data, Fn) :- fn_error(Fn, 'ret without a value', []).
ret_void_ok(Ret, Fn) :-
    any_class(Ret),
    fn_error(Fn, 'ret without a value', []).

% target_exists(+Ctx, +T): the jump target T, a label or poll(Label),
% names a block.
target_exists(Ctx, T) :-
    edge_label(T, L),
    label_exists(Ctx, L).

label_exists(ctx(_, Fn, _, LabelSet, _, _, _), L) :-
    (   get_assoc(L, LabelSet, _) -> true
    ;   fn_error(Fn, 'undefined block label ~w', [L])
    ).

% Projections are local to flight, not new ordinary operands. A lower
% is copied only from a p value; no integer can manufacture one.
valid_flight_arg(Ctx, address(P)) :- !, valid_use(Ctx, p, P).
valid_flight_arg(Ctx, V) :- valid_use(Ctx, l, V).

valid_flight_lower(none, _).
valid_flight_lower(lower(P), Ctx) :- valid_use(Ctx, p, P).

% valid_use(+Ctx, +K, +V): V may be read at class K. Arguments are in the
% order maplist needs; valid_use_/3 indexes on the value.
valid_use(Ctx, K, V) :-
    Ctx = ctx(_, Fn, _, _, _, _, _),
    ( temp_class(K) -> true ; fn_error(Fn, 'invalid use class ~w', [K]) ),
    valid_use_(V, Ctx, K).

% A p temporary is used only at p and vice versa; ptoi and itop are the
% conversions. An integer constant at p is a pointer with no capability.
% Only a check makes a proof (class a or f): no constant is one.
valid_use_(tmp(N), ctx(_, Fn, _, _, TempClasses, _, _), K) :-
    (   get_assoc(N, TempClasses, K0)
    ->  (   (proof_class(K) ; proof_class(K0)), K \== K0
        ->  fn_error(Fn, 'tmp(~w) has class ~w but is used as ~w', [N, K0, K])
        ;   (float_class(K) ; float_class(K0)), K \== K0
        ->  fn_error(Fn, 'tmp(~w) has class ~w but is used as ~w', [N, K0, K])
        ;   K == l, K0 == w
        ->  fn_error(Fn, 'tmp(~w) has class w but is used as l', [N])
        ;   K0 == p, K \== p
        ->  fn_error(Fn, 'tmp(~w) has class p but is used as ~w (use ptoi)',
                     [N, K])
        ;   K == p, K0 \== p
        ->  fn_error(Fn, 'tmp(~w) has class ~w but is used as p (use itop)',
                     [N, K0])
        ;   true
        )
    ;   fn_error(Fn, 'undefined temporary tmp(~w)', [N])
    ).
valid_use_(const(N), ctx(_, Fn, _, _, _, _, _), K) :-
    integer(N),
    ( float_class(K), modulus(K, M), (N < 0 ; N >= M)
    -> fn_error(Fn, 'float bits out of range: ~w', [N])
    ; proof_class(K)
    -> fn_error(Fn, 'const(~w) used as a proof (class ~w)', [N, K])
    ; true ).
valid_use_(global(G), Ctx, K) :-
    Ctx = ctx(_, _, _, _, _, _, Mode),
    symbol_use_ok(Mode, G, Ctx, K).

% symbol_use_ok(+Mode, +G, +Ctx, +K): the symbol global(G) may be read at
% class K in a module of Mode: in plain mode as an address of data, in
% filc mode never (copy, which yields its pointer, is checked apart).
symbol_use_ok(filc, G, ctx(_, Fn, _, _, _, _, _), _) :-
    fn_error(Fn, 'in a Fil-C module only copy at p reads global(~w)', [G]).
symbol_use_ok(plain, G, ctx(M, Fn, _, _, _, _, _), K) :-
    addr_class(plain, AddrClass),
    (   K == AddrClass -> true
    ;   fn_error(Fn, 'global(~w) used as ~w', [G, K])
    ),
    (   data_named(M, G) -> true
    ;   fn_error(Fn, 'global(~w) is not a data definition', [G])
    ).

%% Operand and result classes

%! op_result_ok(+Mode, ?Op, ?K) is nondet.
%
%  Op may produce a result of class K in a module of Mode. With Op
%  partial (cmp(_, _), ext(_), load(_)) it enumerates the operands.
op_result_ok(Mode, Op, K) :-
    op_kind(Op, Kind),
    kind_result_ok(Kind, Op, Mode, K).

% kind_result_ok(+Kind, +Op, +Mode, +K): as op_result_ok/3, for Op of
% Kind.
kind_result_ok(additive, _, _, K) :- any_class(K).
kind_result_ok(alu, Op, _, K) :-
    ( int_class(K) ; memberchk(Op, [mul, div]), float_class(K) ).
kind_result_ok(shift, _, _, K) :- int_class(K).
kind_result_ok(neg, _, _, K) :- numeric_class(K).
kind_result_ok(select, _, _, K) :- int_class(K).
kind_result_ok(copy, _, _, K) :- any_class(K).
kind_result_ok(ptoi, _, filc, l).
kind_result_ok(itop, _, filc, p).
kind_result_ok(va_args, _, filc, p).
kind_result_ok(va_arg, _, filc, K) :- any_class(K).
kind_result_ok(setjmp, _, filc, w).
kind_result_ok(cmp, cmp(C, CK), _, K) :-
    comparison(C, CK), (float_class(CK) -> K = w ; int_class(K)).
kind_result_ok(float_convert, ext(s), _, K) :- memberchk(K, [d, x]).
kind_result_ok(float_convert, ext(d), _, x).
kind_result_ok(float_convert, truncd, _, s).
kind_result_ok(float_convert, truncx, _, K) :- memberchk(K, [s, d]).
kind_result_ok(float_convert, sqrt, _, K) :- memberchk(K, [s, d, x]).
kind_result_ok(float_to_int, _, _, K) :- int_class(K).
kind_result_ok(int_to_float, _, _, K) :- float_class(K).
kind_result_ok(cast, _, _, K) :- numeric_class(K).
kind_result_ok(ext, ext(T), _, K) :- ext_result_ok(T, K).
kind_result_ok(load, load(T), Mode, K) :- load_result_ok(T, Mode, K).
kind_result_ok(atomic_load, _, filc, p).
kind_result_ok(alloc, _, Mode, K) :- addr_class(Mode, K).
kind_result_ok(check, _, filc, a).
kind_result_ok(check_ahead, _, filc, a).
kind_result_ok(renew, _, filc, a).
kind_result_ok(renew_hull, _, filc, a).
kind_result_ok(half_check, _, filc, a).
kind_result_ok(span_test, _, filc, w).
kind_result_ok(renew_if, _, filc, a).
kind_result_ok(limit, _, filc, l).
kind_result_ok(check_limit, _, filc, a).
kind_result_ok(check_local, _, filc, a).
kind_result_ok(check_function, _, filc, f).
kind_result_ok(ld, raw_load(T, _), filc, K) :- load_result_ok(T, filc, K).
kind_result_ok(ld_pointer, _, filc, p).
kind_result_ok(cas, cas(T), filc, K) :- load_result_ok(T, filc, K).
kind_result_ok(raw_cas, raw_cas(T, _), filc, K) :- load_result_ok(T, filc, K).

% ext_result_ok(+T, +K): an extension of type T may have class K; one
% from a word is a long.
ext_result_ok(sw, l).
ext_result_ok(uw, l).
ext_result_ok(sh, K) :- int_class(K).
ext_result_ok(uh, K) :- int_class(K).
ext_result_ok(sb, K) :- int_class(K).
ext_result_ok(ub, K) :- int_class(K).

% load_result_ok(+T, +Mode, +K): a load of type T may have class K in a
% module of Mode.
load_result_ok(l, _, l).
load_result_ok(p, filc, p).
load_result_ok(s, _, s).
load_result_ok(d, _, d).
load_result_ok(x, filc, x).
load_result_ok(sw, _, K) :- int_class(K).
load_result_ok(uw, _, K) :- int_class(K).
load_result_ok(sh, _, K) :- int_class(K).
load_result_ok(uh, _, K) :- int_class(K).
load_result_ok(sb, _, K) :- int_class(K).
load_result_ok(ub, _, K) :- int_class(K).

%! op_arg_classes(+Op, +K, +Mode, ?Classes) is semidet.
%
%  Classes is the list of classes at which the arguments of Op are read
%  when its result has class K in a module of Mode. Fails for an Op
%  outside the grammar.

op_arg_classes(Op, K, Mode, Classes) :-
    op_kind(Op, Kind),
    kind_arg_classes(Kind, Op, K, Mode, Classes).

% kind_arg_classes(+Kind, +Op, +K, +Mode, ?Classes): as op_arg_classes/4,
% for Op of Kind.
kind_arg_classes(additive, _, K, _, Classes) :-
    additive_arg_classes(K, Classes).
kind_arg_classes(alu, _, K, _, [K, K]).
kind_arg_classes(shift, _, K, _, [K, w]).
kind_arg_classes(neg, _, K, _, [K]).
kind_arg_classes(select, _, K, _, [w, K, K]).
kind_arg_classes(copy, _, K, _, [K]).
kind_arg_classes(ptoi, _, _, _, [p]).
kind_arg_classes(itop, _, _, _, [l]).
kind_arg_classes(va_args, _, p, filc, [l]).
kind_arg_classes(va_arg, _, _, filc, [p]).
kind_arg_classes(setjmp, _, w, filc, [p, w]).
kind_arg_classes(cmp, cmp(_, CK), _, _, [CK, CK]).
kind_arg_classes(float_convert, ext(s), _, _, [s]).
kind_arg_classes(float_convert, truncd, _, _, [d]).
kind_arg_classes(float_convert, ext(d), _, _, [d]).
kind_arg_classes(float_convert, truncx, _, _, [x]).
kind_arg_classes(float_convert, sqrt, K, _, [K]).
kind_arg_classes(float_to_int, Op, _, _, [K]) :- float_int_source(Op, K).
kind_arg_classes(int_to_float, Op, _, _, [K]) :-
    ( memberchk(Op, [swtof, uwtof]) -> K = w ; K = l ).
kind_arg_classes(cast, _, K, _, [From]) :- cast_classes(K, From).
kind_arg_classes(ext, _, _, _, [w]).
kind_arg_classes(load, _, _, Mode, [A]) :- addr_class(Mode, A).
kind_arg_classes(atomic_load, _, p, filc, [p]).
kind_arg_classes(alloc, _, _, _, [l]).
kind_arg_classes(check, _, _, filc, [p]).
kind_arg_classes(check_ahead, _, _, filc, [p]).
kind_arg_classes(renew, _, _, filc, [a, p]).
kind_arg_classes(renew_hull, _, _, filc, [a, a, p]).
kind_arg_classes(half_check, _, _, filc, [a, p]).
kind_arg_classes(span_test, _, _, filc, [p]).
kind_arg_classes(renew_if, _, _, filc, [p, w]).
kind_arg_classes(limit, _, _, filc, [p]).
kind_arg_classes(check_limit, _, _, filc, [p, l]).
kind_arg_classes(check_local, _, _, filc, []).
kind_arg_classes(check_function, _, _, filc, [p]).
kind_arg_classes(ld, _, _, filc, [a]).
kind_arg_classes(ld_pointer, _, _, filc, [a]).
kind_arg_classes(cas, _, K, filc, [K, K, p]).
kind_arg_classes(raw_cas, _, K, filc, [a, K, K]).

% additive_arg_classes(+K, ?Classes): add and sub of class K read
% Classes; at p they offset a pointer by an l.
additive_arg_classes(w, [w, w]).
additive_arg_classes(l, [l, l]).
additive_arg_classes(p, [p, l]).
additive_arg_classes(s, [s, s]).
additive_arg_classes(d, [d, d]).
additive_arg_classes(x, [x, x]).

% float_int_source(?Op, ?K): the float-to-integer Op reads class K.
float_int_source(stosi, s). float_int_source(stoui, s).
float_int_source(dtosi, d). float_int_source(dtoui, d).
float_int_source(xtosi, x). float_int_source(xtoui, x).

cast_classes(w, s).
cast_classes(s, w).
cast_classes(l, d).
cast_classes(d, l).

% fn_error(+Fn, +Fmt, +Args): throw nanofil_error with the message
% Fmt/Args, attributed to the function Fn.
fn_error(Fn, Fmt, Args) :-
    format(atom(Msg), Fmt, Args),
    format(atom(Full), 'in ~w: ~w', [Fn, Msg]),
    throw(nanofil_error(Full)).

%! without_locs(+Module0, -Module) is det.
%
%  Erase explanatory metadata at execution/code-generation boundaries.
%  Never use erasure to relax checked-IR validation's adjacency rule.
without_locs(module(All), module(Items)) :-
    code_items(All, Items0),
    maplist(item_without_locs, Items0, Items).

item_without_locs(func(N, L, R, Ps, Bs0), func(N, L, R, Ps, Bs)) :- !,
    maplist(block_without_locs, Bs0, Bs).
item_without_locs(Item, Item).

block_without_locs(block(L, Phis, Insts0, J), block(L, Phis, Insts, J)) :-
    exclude(is_loc, Insts0, Insts).

is_loc(loc(_, _)).

%! asm_fixed_regs(?M, ?Reads, ?Writes) is nondet.
%
%  The fixed-register instructions asm_fixed may name (docs/asm-fixed.md),
%  with the registers each reads and writes (a, b, c, d: rax to rdx, of
%  which only the low 32 bits are read; every write is 32 bits and
%  zero-extends). mfence is the fence instruction.
asm_fixed_regs(cpuid, [a, c], [a, b, c, d]).
asm_fixed_regs(xgetbv, [c], [a, d]).
asm_fixed_regs(rdtsc, [], [a, d]).
asm_fixed_regs(rdtscp, [], [a, c, d]).
asm_fixed_regs(lfence, [], []).
asm_fixed_regs(sfence, [], []).
asm_fixed_regs(pause, [], []).

% ordered_subset(+Sub, +Set): Sub lists distinct elements of Set, in
% Set's order.
ordered_subset([], _).
ordered_subset([X|Xs], [Y|Ys]) :-
    (   X == Y -> ordered_subset(Xs, Ys) ; ordered_subset([X|Xs], Ys) ).
