/*  Relational semantics of the IR (ir.pl): the outcome of running a
    function of a module, as a relation that runs in every direction,
    so that arguments and outcome can both be partially unknown.

    ## Entry points

    | Predicate | Does |
    |---|---|
    | `run(+Module, +Fn, ?(Args), +Fuel, ?(Outcome))` | prepares Module, then runs Fn |
    | `module_prepared(+Module, -Prepared)` | the module's mode, initial memory, and indexes of its functions and blocks |
    | `run_prepared(+Prepared, +Fn, ?(Args), +Fuel, ?(Outcome))` | runs Fn of a prepared module |

    Prepare once to run many times. Args are integers or CLP(Z)
    variables, one per parameter, in the range of the parameter's class
    (`ptr(Addr, Cap)` for a `p` parameter).

    ## Outcomes

    | Outcome | Means |
    |---|---|
    | `ret(V)` | returned V (an integer or constrained variable) |
    | `rets([X1, X2])` | returned a tuple |
    | `ret` | returned from a void function |
    | `data([X1, ...])` | a `data` function (zreturn) returned these words, each an integer or `ptr(Addr, Cap)` |
    | `unreachable` | executed `unreachable` |
    | `ub(Reason)` | undefined behaviour: `float_conversion` (an invalid conversion from extended precision to an integer), or in plain mode `out_of_bounds(A, Size)`, a memory access outside every live allocation |
    | `trap(Reason)` | a Fil-C check failed (filc mode only): `null_capability`, `out_of_bounds`, `misaligned`, `readonly`, `not_a_function`, `argument_size`, `return_size`, `invalid_free`, `double_free` |
    | `unchecked(Reason)` | a raw access (checked stage, ir.pl) that its capability does not allow: a check is missing or too weak, which only a broken pass produces. It is neither ub nor a trap, so it refines nothing. |
    | `out_of_fuel` | executed Fuel blocks without finishing |
    | `unknown(asm(M, Xs))` | reached the fixed-register asm M (cpuid, xgetbv, rdtsc, rdtscp) on the input values Xs, whose results only the machine knows (docs/asm-fixed.md): native tests cover what follows |

    ## Unknown values

    Integer arithmetic and branches are CLP(Z) constraints, so the
    relation runs in every direction. Known values take a fast path
    (is/2 and if-then-else), which gives the same answers; only unknown
    values pay for constraints.

    Memory addresses, allocation sizes and capabilities must be known
    when an access, `alloc` or indirect call uses them; otherwise the run
    raises an instantiation error, which is incomplete but never wrong.

    Float values are concrete unsigned IEEE bits. Float arithmetic uses
    ieee.pl's integer-only SSE2 semantics, not CLP(Z) or host floats;
    unknown float inputs also raise an instantiation error.

    ## Memory

    Memory is `mem(Bytes, Regions, Next, Aux)`:

    | Part | Is |
    |---|---|
    | Bytes | an assoc from address to byte |
    | Regions | `region(Base, End, Kind, Life)` objects; Kind is stack, heap or global, Life is live or freed |
    | Next | the next allocation address; addresses are never reused |
    | Aux | in filc mode, the capabilities stored in memory |

    A byte nobody wrote is, in plain mode, a fresh variable in 0..255,
    so reading uninitialized memory gives an unknown value rather than a
    made-up one; in filc mode it is 0, since Fil-C zeroes allocations.

    In plain mode a function's allocations die when it returns, and
    addresses are never reused, so use after return is an out-of-bounds
    access. In filc mode allocations outlive their function. External
    `call(void, global(free), [arg(p, P)])` invalidates P's heap object:
    End becomes Base and Life becomes freed. A live zero-sized object
    also has End = Base, but may be freed once. Bytes and stored lowers
    stay intact; every alias consults the same region's current bounds.
    Module-defined functions take precedence over this external adapter.

    A [[capability]]'s Base is stable identity, never recovered from address
    bits. All exposed capabilities for an object have the same rights
    (`obj(Base)` or `ro(Base)`); snapshot initialization is private until
    its readonly capability is published. Memory-using injected pointer
    arguments must obey these invariants and name existing objects.

    This is the deterministic explicit-free subset, not a GC simulator:
    no reclamation, concurrent or signal-handler frees, or rewriting dead
    lowers to the runtime's free singleton. Unknown external effects and
    addresses remain outside the oracle's domain. It does not justify
    check elimination or safepoint motion (docs/lifetime.md).

    ## Run state

    The run state is `s(Mem, Fuel)`; each block costs one unit of Fuel.
    Inside a function the interpreter carries
    `ctx(Fns, Globals, Blocks, Ret, Mode, Locals)`:

    | Part | Is |
    |---|---|
    | Fns | the prepared functions |
    | Globals | the address of each global |
    | Blocks | the function's blocks by label |
    | Ret | its return class |
    | Mode | the module mode |
    | Locals | this invocation's local names and fresh object identities, bound at local_alloc |

    A block is entered `from(Pred)`, Pred the label of the block that
    jumped to it, or at `entry`.

    ## Variable names

    | Name | Is |
    |---|---|
    | K | a class |
    | V | an IR value: `tmp(N)`, `const(N)` or `global(N)` |
    | X | a run-time value: an integer, a constrained variable, or in filc mode `ptr(Addr, Cap)` |
    | Env | the assoc from temporary to run-time value |
    | S | a run state |
    | Out | an outcome |
    | Res | a partial result: `val(X)`, `ok`, `ub(Why)`, `trap(Why)` or `unchecked(Why)` |

    Env0/Env and S0/S are the state before and after.
*/
:- module(interp, [run/5, module_prepared/2, run_prepared/5, outcome_text/2, alu/4]).

:- use_module(library(clpz)).
:- use_module(library(assoc)).
:- use_module(library(lists)).
:- use_module(library(error)).
:- use_module(ir).
:- use_module(ieee).
:- use_module(cfg, [edge_label/2]).
:- use_module(provenance, [code_items/2]).

%! run(+M, +Fn, ?Args, +Fuel, ?Outcome) is nondet.
%
%  Outcome is the result of calling the function Fn of module M on Args
%  and executing at most Fuel blocks. With unknown Args each solution
%  constrains them to the inputs that take one path; see
%  run_prepared/5.

run(M, Fn, Args, Fuel, Outcome) :-
    module_prepared(M, Prepared),
    run_prepared(Prepared, Fn, Args, Fuel, Outcome).

%! module_prepared(+M, -Prepared) is det.
%
%  Prepared is M ready to run: its mode, the address of each global, its
%  initial memory, and its functions and their blocks indexed by name and
%  label. The initial memory holds integers only, so runs can share it.

module_prepared(M0, prep(Fns, Globals, Mode, Mem0)) :-
    M0 = module(All), code_items(All, Items), M = module(Items),
    module_mode(M, Mode),
    initial_memory(Mode, M, Globals, Mem0),
    findall(Name-fn(Ret, Params, Entry, BlockMap),
            ( member(func(Name, _, Ret, Params, Blocks), Items),
              Blocks = [block(Entry, _, _, _)|_],
              findall(Label-Block,
                      ( member(Block, Blocks),
                        Block = block(Label, _, _, _)
                      ),
                      LabelBlocks),
              list_to_assoc(LabelBlocks, BlockMap) ),
            NameFns0),
    % An alias of a function is called as its target.
    findall(Alias-Fn, ( member(alias(Alias, _, Target), Items),
                        memberchk(Target-Fn, NameFns0) ), AliasFns),
    append(NameFns0, AliasFns, NameFns),
    list_to_assoc(NameFns, Fns).

%! run_prepared(+Prepared, +Fn, ?Args, +Fuel, ?Outcome) is nondet.
%
%  Outcome is the result of calling Fn of the prepared module on Args
%  within Fuel blocks. Args is constrained to the ranges of Fn's
%  parameter classes. Where a branch or a division depends on an unknown
%  value (an argument, or a byte nobody wrote), there is one solution per
%  case, each constraining that value; comparisons are reified instead.
%  When every such value is known the outcome is unique, though the run
%  may leave a choice point, so callers use once/1. Fails when the module
%  defines no Fn. Throws nanofil_error when the run needs what the
%  interpreter does not model (a symbol the module does not define, a
%  temporary read before any assignment), and an instantiation error
%  when an address, allocation size or capability is unknown.

run_prepared(prep(Fns, Globals, Mode, Mem0), Fn, Args, Fuel, Outcome) :-
    get_assoc(Fn, Fns, fn(_, Params, _, Blocks)),
    ( assoc_to_values(Blocks, Bs), variadic_func(func(_, _, _, _, Bs))
    -> length(Params, N), length(Fixed, N), append(Fixed, _, Args)
    ; Fixed = Args ),
    maplist(arg_in_range, Params, Fixed),
    call_outcome(Fns, Globals, Mode, Fn, Args, s(Mem0, Fuel), Outcome, _).

% arg_in_range(+Param, ?X): X is a value of Param's class.
arg_in_range(param(K, _), X) :- class_arg(K, X).

% class_arg(+K, ?X): X is an argument of class K. A p argument is
% ptr(Addr, Cap), or an integer address with no pointer term (main.pl's
% canonical arguments): a defaulty case that comes from outside this
% module, so the cut stays. An unknown p argument is ptr(_, _).
class_arg(w, X) :- int_arg_in_range(w, X).
class_arg(l, X) :- int_arg_in_range(l, X).
class_arg(s, X) :- must_be(integer, X), int_arg_in_range(s, X).
class_arg(d, X) :- must_be(integer, X), int_arg_in_range(d, X).
class_arg(p, X) :-
    (   X = ptr(_, _) -> true
    ;   int_arg_in_range(p, X)
    ).

int_arg_in_range(K, X) :-
    modulus(K, Mod),
    Top #= Mod - 1,
    X in 0..Top.

%! call_outcome(+Fns, +Globals, +Mode, +Fn, +Xs, +S0, -Out, -S) is nondet.
%
%  Calling Fn on Xs in state S0 ends with Out in state S. In plain mode
%  a callee's allocations die when it returns; in filc mode every
%  allocation is a heap object that lives until explicitly freed.
%  A variadic callee whose argument snapshot the address space cannot
%  hold traps out_of_memory at its entry, as Fil-C does.
call_outcome(Fns, Globals, Mode, Fn, Args, S0, Out, S) :-
    call_packet(Fns, Globals, Mode, Fn, Args, Args, S0, Out, S).

% A generic call converts the fixed arguments for the body, but promotes
% the original packet, including its fixed prefix, for a variadic entry.
call_packet(Fns, Globals, Mode, Fn, Args, Packet, S0, Out, S) :-
    (   get_assoc(Fn, Fns, fn(Ret, Params, Entry, Blocks)) -> true
    ;   format(atom(Msg), 'cannot interpret a call to external ~w', [Fn]),
        throw(nanofil_error(Msg))
    ),
    empty_assoc(Env0),
    length(Params, NParams), length(Fixed, NParams), append(Fixed, _, Args),
    foldl(param_arg_env, Params, Fixed, Env0, Env1),
    (   entry_snapshot(Blocks, Packet, Env1, Env, S0, SEntry)
    ->  assoc_to_values(Blocks, Bs),
        local_objects(func(Fn, local, Ret, Params, Bs), Objects),
        findall(Name-_, member(Name-_, Objects), LocalPairs),
        list_to_assoc(LocalPairs, Locals),
        Ctx = ctx(Fns, Globals, Blocks, Ret, Mode, Locals),
        block_outcome(Ctx, Entry, entry, Env, SEntry, Out, S1),
        assoc_to_values(Locals, Bases),
        invalidate_locals(Bases, S1, S2),
        S0 = s(mem(_, Regions, _, _), _),
        returned_state(Mode, Regions, S2, S)
    ;   Out = trap(out_of_memory), S = S0
    ).

% Keep identities, bytes and aux, but end just this invocation's stack
% lifetimes in the latest state. A trap may precede a declaration; its
% unbound Base is not authority to select and invalidate another object.
invalidate_locals([], S, S).
invalidate_locals([Base|Bases], s(mem(Bytes, Rs0, Next, Aux), Fuel), S) :-
    ( integer(Base)
    -> select(region(Base, _, stack, live), Rs0, Rest),
       Rs = [region(Base, Base, stack, freed)|Rest]
    ; Rs = Rs0 ),
    invalidate_locals(Bases, s(mem(Bytes, Rs, Next, Aux), Fuel), S).

% returned_state(+Mode, +Regions, +S1, -S): S is the caller's state after
% a callee that ended in S1, Regions the caller's live regions.
returned_state(plain, Regions, s(mem(Bytes, _, Next, Aux), Fuel),
               s(mem(Bytes, Regions, Next, Aux), Fuel)).
returned_state(filc, _, S, S).

param_arg_env(param(_, tmp(N)), X, Env0, Env) :- put_assoc(N, Env0, X, Env).

% entry_snapshot(+Blocks, +Args, +Env0, -Env, +S0, -S) is semidet: a
% variadic callee's entry takes the snapshot of its arguments. Fails
% when the address space cannot hold the snapshot (alloc_base/6).
entry_snapshot(Blocks, Args, Env0, Env, s(Mem0, Fuel), s(Mem, Fuel)) :-
    assoc_to_values(Blocks, Bs),
    ( variadic_func(func(_, _, _, _, Bs))
    -> args_snapshot(Args, Mem0, Snapshot, Mem),
       put_assoc(hidden(va_snapshot), Env0, Snapshot, Env)
    ; Env = Env0, Mem = Mem0 ).

% promote_cc_to_heap returns null for an empty argument packet. This is
% distinct from alloc(0), which creates an ordinary zero-sized object.
args_snapshot([], Mem, ptr(0, none), Mem).
args_snapshot([X|Xs], Mem0, ptr(Base, ro(Base)), Mem) :-
    length([X|Xs], N), Size is N * 8,
    alloc_base(filc, Mem0, 16, Size, Base, Mem1),
    snapshot_values([X|Xs], Base, Base, Mem1, Mem).

snapshot_values([], _, _, Mem, Mem).
snapshot_values([X|Xs], A, Base, Mem0, Mem) :-
    ( nonvar(X), X = ptr(_, _) -> W = p ; W = l ),
    % Snapshot initialization precedes publishing its readonly capability.
    store_res(filc, W, Mem0, ptr(A, obj(Base)), X, ok, Mem1),
    A1 is A + 8, snapshot_values(Xs, A1, Base, Mem1, Mem).

% int_is(?R, +Expr): R is the value of the integer expression Expr.
% Concrete fast path: when every operand is known, plain arithmetic and
% if-then-else give the same answers as the constraints, without
% propagators or choice points. Unknown operands still get constraints.
% The ground/1 test reads the instantiation, but both branches state the
% same relation, so the program stays sound for partially known Expr.
int_is(R, Expr) :- ( ground(Expr) -> R is Expr ; R #= Expr ).

% reify(+Test, ?B): B is 1 if Test holds, else 0 (reified when unknown).
reify(Test, B) :-
    (   ground(Test) -> ( call(Test) -> B = 1 ; B = 0 )
    ;   B in 0..1,
        reify_constraint(Test, B)
    ).

reify_constraint(X =:= Y, B) :- B #<==> (X #= Y).
reify_constraint(X =\= Y, B) :- B #<==> (X #\= Y).
reify_constraint(X < Y, B) :- B #<==> (X #< Y).
reify_constraint(X =< Y, B) :- B #<==> (X #=< Y).
reify_constraint(X > Y, B) :- B #<==> (X #> Y).
reify_constraint(X >= Y, B) :- B #<==> (X #>= Y).

%% Blocks

%! block_outcome(+Ctx, +Label, +Pred, +Env0, +S0, -Out, -S) is nondet.
%
%  Out and S are the outcome and final state of running the block Label,
%  entered from Pred (from(L) or entry), and everything after it. Each
%  block costs one unit of fuel.
block_outcome(Ctx, Label, Pred, Env0, s(Mem, Fuel0), Out, S) :-
    (   Fuel0 =:= 0
    ->  Out = out_of_fuel,
        S = s(Mem, Fuel0)
    ;   Fuel1 is Fuel0 - 1,
        Ctx = ctx(_, _, Blocks, _, _, _),
        get_assoc(Label, Blocks, block(_, Phis, Insts, Jump)),
        phis_env(Phis, Ctx, Pred, Env0, Env0, Env1),
        insts_result(Insts, Ctx, Env1, s(Mem, Fuel1), Result),
        result_outcome(Result, Jump, Ctx, Label, Out, S)
    ).

% phis_env(+Phis, +Ctx, +Pred, +EntryEnv, +Env0, -Env): Env is Env0 with
% each phi of Phis bound to its value for the edge from Pred, read in
% EntryEnv. Phis read the environment as it was on entry, so they all
% bind at once. An entry block has no phis.
phis_env([], _, _, _, Env, Env).
phis_env([phi(tmp(D), K, Pairs)|Phis], Ctx, from(Pred), EntryEnv, Env0, Env) :-
    memberchk(Pred-V, Pairs),
    value_x(K, V, Ctx, EntryEnv, X),
    put_assoc(D, Env0, X, Env1),
    phis_env(Phis, Ctx, from(Pred), EntryEnv, Env1, Env).

% result_outcome(+Result, +Jump, +Ctx, +Label, -Out, -S): the block's
% Jump continues the run unless an instruction ended it.
% A doomed run (a check_ahead's early failure, docs/schedule.md) must
% reach its trap within the block it is in or past plain edges: a
% return or a poll edge first means the early check was not anticipated.
result_outcome(cont(Env, S0), Jump, Ctx, Label, Out, S) :-
    (   get_assoc(hidden(doomed), Env, Why), \+ Jump = goto(_), \+ Jump = branch(_, _, _)
    ->  Out = unchecked(ahead(Why)), S = S0
    ;   jump_outcome(Jump, Ctx, Label, Env, S0, Out, S)
    ).
result_outcome(stop(Out, S), _, _, _, Out, S).

%! jump_outcome(+Jump, +Ctx, +From, +Env, +S0, -Out, -S) is nondet.
%
%  Out is the outcome of Jump, ending block From, and everything after
%  it. When the jnz condition is unknown, both edges are solutions, each
%  constraining it; a known one takes the fast path. A pollcheck on the
%  edge (poll(L)) changes nothing the interpreter models: explicit free
%  calls run, but there are no asynchronous frees.
jump_outcome(goto(T), Ctx, From, Env, S0, Out, S) :-
    edge_outcome(T, Ctx, From, Env, S0, Out, S).
jump_outcome(branch(V, T1, T2), Ctx, From, Env, S0, Out, S) :-
    value_x(w, V, Ctx, Env, X),
    (   integer(X) -> ( X =\= 0 -> T = T1 ; T = T2 )
    ;   X #\= 0, T = T1
    ;   X #= 0, T = T2
    ),
    edge_outcome(T, Ctx, From, Env, S0, Out, S).
jump_outcome(ret(V), Ctx, _, Env, S, Out, S) :-
    Ctx = ctx(_, _, _, data, _, _), !,
    value_x(p, V, Ctx, Env, P),
    returned_data(P, S, Out).
jump_outcome(ret(V), Ctx, _, Env, S, ret(X), S) :-
    Ctx = ctx(_, _, _, K, _, _),
    value_x(K, V, Ctx, Env, X).
jump_outcome(rets(Vs), Ctx, _, Env, S, rets(Xs), S) :-
    Ctx = ctx(_, _, _, tuple(Ks), _, _),
    maplist(class_value_x(Ctx, Env), Ks, Vs, Xs).
jump_outcome(ret, _, _, _, S, ret, S).
jump_outcome(unreachable, _, _, _, S, unreachable, S).

% returned_data(+P, +S, -Out): Out is what ret(P) of a data function
% returns, as filc_prepare_to_return_with_data does: no words for a null
% P, else the words from P to its object's end, each loaded as a pointer
% (an integer word has no capability). It traps where libpizlo's checks
% fail: no object, a function, a freed object, or P not 8-aligned.
returned_data(P, S, Out) :-
    ( P = ptr(A, Cap) -> true ; A = P, Cap = none ),
    must_be(integer, A),
    (   A =:= 0 -> Out = data([])
    ;   ( Cap = obj(Base) ; Cap = ro(Base) ) -> data_words(Base, A, Cap, S, Out)
    ;   Cap = ext(N)
    ->  format(atom(Msg), 'cannot interpret an access to external ~w', [N]),
        throw(nanofil_error(Msg))
    ;   Cap == none -> Out = trap(null_capability)
    ;   Out = trap(out_of_bounds)
    ).

data_words(Base, A, Cap, S, Out) :-
    S = s(mem(_, Rs, _, _), _),
    object_region(Base, Rs, region(Base, End, _, Life)),
    (   Life \== live -> Out = trap(out_of_bounds)
    ;   A mod 8 =\= 0 -> Out = trap(misaligned)
    ;   A < Base -> Out = trap(out_of_bounds)
    ;   N is max(0, End - A) // 8,
        length(Xs, N),
        foldl(data_word(A, Cap, S), Xs, 0, _),
        Out = data(Xs)
    ).

data_word(A, Cap, S, X, I, I1) :-
    Ai is A + 8 * I,
    pointer_load_res(filc, [ptr(Ai, Cap)], S, val(X), _),
    I1 is I + 1.

edge_outcome(T, Ctx, From, Env, S0, Out, S) :-
    (   T = poll(_), get_assoc(hidden(doomed), Env, Why)
    ->  Out = unchecked(ahead(Why)), S = S0
    ;   edge_label(T, L),
        block_outcome(Ctx, L, from(From), Env, S0, Out, S)
    ).

%% Instructions

%! insts_result(+Insts, +Ctx, +Env0, +S0, -Result) is nondet.
%
%  Result is cont(Env, S) when every instruction ran, or stop(Outcome,
%  S) when one ended the run.
insts_result([], _, Env, S, cont(Env, S)).
insts_result([Inst|Insts], Ctx, Env0, S0, Result) :-
    (   get_assoc(hidden(doomed), Env0, Why), \+ ahead_transparent(Inst)
    ->  Result = stop(unchecked(ahead(Why)), S0)
    ;   inst_result(Inst, Ctx, Env0, S0, Result0),
        doomed_result(Inst, Ctx, Env0, Result0, Result1),
        rest_result(Result1, Insts, Ctx, Result)
    ).

% doomed_result(+Inst, +Ctx, +Env0, +Result0, -Result): a check_ahead
% whose early bytes fail (docs/schedule.md) yields its pointer and dooms
% the run: from then on it must reach, through ahead_transparent/1
% instructions only, an access whose reference check fails, which shows
% here as a renew's failed span or a raw access's unchecked bounds (a
% read of the widened proof itself). That is the program's trap, made
% early(Why); anything else first is unchecked(ahead(Why)). A renew of
% another object (alias) or a wrong limit stays a broken pass.
doomed_result(let(tmp(D), a, check_ahead(_, _, _, _, _), [V]), Ctx, Env0,
              stop(trap(early(Why)), S), cont(Env, S)) :- !,
    value_x(p, V, Ctx, Env0, P),
    put_assoc(D, Env0, P, Env1),
    (   get_assoc(hidden(doomed), Env1, _) -> Env = Env1
    ;   put_assoc(hidden(doomed), Env1, Why, Env)
    ).
doomed_result(_, _, Env0, stop(unchecked(W), S), stop(trap(early(Why)), S)) :-
    \+ memberchk(W, [alias, limit]),
    get_assoc(hidden(doomed), Env0, Why), !.
doomed_result(_, _, _, Result, Result).

% rest_result(+Result0, +Insts, +Ctx, -Result): Result is the result of
% the instructions Insts after one whose result is Result0.
rest_result(cont(Env, S), Insts, Ctx, Result) :-
    insts_result(Insts, Ctx, Env, S, Result).
rest_result(stop(Out, S), _, _, stop(Out, S)).

%! inst_result(+Inst, +Ctx, +Env0, +S0, -Result) is nondet.
%
%  Result is cont(Env, S) after Inst, or stop(Outcome, S) when it ends
%  the run.
inst_result(loc(_, _), _, Env, S, cont(Env, S)) :- !.
inst_result(local_alloc(Name, Size), ctx(_, _, _, _, filc, Locals), Env,
            s(Mem0, Fuel), Result) :-
    ( get_assoc(Name, Locals, Base), var(Base) -> true
    ; throw(nanofil_error('duplicate or undeclared local allocation')) ),
    (   alloc_base(local, Mem0, 16, Size, Base, Mem)
    ->  Result = cont(Env, s(Mem, Fuel))
    ;   Result = stop(trap(out_of_memory), s(Mem0, Fuel))
    ).
inst_result(local_load(tmp(D), K, T, Name, Off), Ctx, Env, S0, Result) :-
    local_pointer(Ctx, Name, Off, P),
    load_op_res(T, K, filc, [P], S0, Res, S),
    res_result(Res, D, Env, S, Result).
inst_result(local_store(W, V, Name, Off), Ctx, Env, s(Mem0, Fuel), Result) :-
    local_pointer(Ctx, Name, Off, P),
    width_value_class(W, K), value_x(K, V, Ctx, Env, X),
    store_res(filc, W, Mem0, P, X, Res, Mem),
    store_res_result(Res, Env, s(Mem, Fuel), Result).
inst_result(let(tmp(D), a, check_local(Name, Off, Size, Rights, Align), []),
            Ctx, Env, s(Mem, Fuel), Result) :- !,
    local_pointer(Ctx, Name, Off, ptr(A, Cap)),
    access_res(Mem, A, Cap, Size, Rights, Align, Check),
    checked_res(Check, ptr(A, Cap), Res),
    res_result(Res, D, Env, s(Mem, Fuel), Result).
inst_result(flight(tmp(D), Op, Args, Lower), Ctx, Env0, S, Result) :-
    maplist(flight_arg_x(Ctx, Env0), Args, Xs),
    alu(Op, l, Xs, val(A)),
    flight_cap(Lower, Ctx, Env0, Cap),
    res_result(val(ptr(A, Cap)), D, Env0, S, Result).
inst_result(let(tmp(D), p, va_args, [const(Off)]), _, Env0, S, Result) :- !,
    get_assoc(hidden(va_snapshot), Env0, ptr(A, Cap)),
    B is (A + Off) mod 18446744073709551616,
    res_result(val(ptr(B, Cap)), D, Env0, S, Result).
inst_result(let(tmp(D), f, check_function, [V]), Ctx, Env0, S, Result) :- !,
    value_x(p, V, Ctx, Env0, P),
    function_check_res(P, Ctx, Check),
    checked_res(Check, P, Res),
    res_result(Res, D, Env0, S, Result).
inst_result(let(tmp(D), K, Op, Args), Ctx, Env0, S0, Result) :-
    Ctx = ctx(_, _, _, _, Mode, _),
    op_arg_classes(Op, K, Mode, ArgClasses),
    maplist(class_value_x(Ctx, Env0), ArgClasses, Args, Xs),
    op_res(Op, K, Mode, Xs, S0, Res, S),
    res_result(Res, D, Env0, S, Result).
inst_result(store(Width, V, A), Ctx, Env, s(Mem0, Fuel), Result) :-
    Ctx = ctx(_, _, _, _, Mode, _),
    width_value_class(Width, ValueClass),
    value_x(ValueClass, V, Ctx, Env, X),
    addr_class(Mode, AddrClass),
    value_x(AddrClass, A, Ctx, Env, Addr),
    store_res(Mode, Width, Mem0, Addr, X, Res, Mem),
    store_res_result(Res, Env, s(Mem, Fuel), Result).
inst_result(atomic_store(p, V, A), Ctx, Env, s(Mem0, Fuel), Result) :- !,
    value_x(p, V, Ctx, Env, X),
    value_x(p, A, Ctx, Env, ptr(Addr, Cap)),
    access_res(Mem0, Addr, Cap, 8, write, 8, Check),
    ( Check == ok -> pointer_store_effect(Addr, X, atomic_write, Mem0, Mem) ; Mem = Mem0 ),
    store_res_result(Check, Env, s(Mem, Fuel), Result).
inst_result(fence, _, Env, S, cont(Env, S)) :- !.
% A vector's full-width check (docs/vector-access.md): in a Fil-C module
% the access check of Size bytes, which writes nothing; in a plain one
% nothing, since C's semantics are the chunks'. touch uses a proof.
inst_result(access(K, A, Size, Align), Ctx, Env, s(Mem, Fuel), Result) :- !,
    Ctx = ctx(_, _, _, _, Mode, _),
    (   Mode == filc
    ->  value_x(p, A, Ctx, Env, ptr(Addr, Cap)),
        access_res(Mem, Addr, Cap, Size, K, Align, Res),
        store_res_result(Res, Env, s(Mem, Fuel), Result)
    ;   Result = cont(Env, s(Mem, Fuel))
    ).
inst_result(touch(_), _, Env, S, cont(Env, S)) :- !.
% One thread in program order: lfence, sfence and pause change nothing.
% The others' results are the machine's, so the run stops there.
inst_result(asm_fixed(M, Ins, _), Ctx, Env, S, Result) :- !,
    (   memberchk(M, [lfence, sfence, pause])
    ->  Result = cont(Env, S)
    ;   maplist(asm_in_x(Ctx, Env), Ins, Xs),
        Result = stop(unknown(asm(M, Xs)), S)
    ).
inst_result(raw_store(Width, Off, V, A), Ctx, Env, s(Mem0, Fuel), Result) :-
    width_value_class(Width, ValueClass),
    value_x(ValueClass, V, Ctx, Env, X),
    value_x(a, A, Ctx, Env, ptr(B, Cap)),
    raw_address(B, Off, Addr),
    store_res(filc, Width, Mem0, ptr(Addr, Cap), X, Res0, Mem),
    raw_res(Res0, Res),
    store_res_result(Res, Env, s(Mem, Fuel), Result).
inst_result(raw_store_pointer(Off, V, A, Effects), Ctx, Env,
            s(Mem0, Fuel), Result) :-
    value_x(p, V, Ctx, Env, X),
    value_x(a, A, Ctx, Env, ptr(B, Cap)),
    raw_address(B, Off, Addr),
    access_res(Mem0, Addr, Cap, 8, write, 8, Check),
    pointer_store_effects_res(Check, Effects, Addr, X, Mem0, Res, Mem),
    store_res_result(Res, Env, s(Mem, Fuel), Result).
inst_result(call(Res, global(F), Args), Ctx, Env0, S0, Result) :-
    Ctx = ctx(Fns, Globals, _, _, Mode, _),
    maplist(arg_x(Ctx, Env0), Args, Xs),
    (   get_assoc(F, Fns, _)
    ->  call_outcome(Fns, Globals, Mode, F, Xs, S0, Out, S)
    ;   get_assoc(F, Globals, Ptr), Ptr \= ptr(_, fn(F))
    ->  % Data and pointers to a different function cannot name this import.
        Out = trap(not_a_function), S = S0
    ;   external_call_outcome(Mode, Globals, F, Res, Args, Xs, S0, Out, S)
    ),
    call_outcome_result(Out, Res, Env0, S, Result).
inst_result(call(Res, tmp(N), Args), Ctx, Env0, S0, Result) :-
    value_x(p, tmp(N), Ctx, Env0, ptr(A, Cap)),
    maplist(arg_x(Ctx, Env0), Args, Xs),
    function_check_res(ptr(A, Cap), Ctx, Check),
    checked_call_result(Check, Cap, Res, Args, Xs, Ctx, Env0, S0, Result).
inst_result(raw_call(Res, Callee, Args), Ctx, Env0, S0, Result) :-
    value_x(f, Callee, Ctx, Env0, ptr(A, Cap)),
    maplist(arg_x(Ctx, Env0), Args, Xs),
    function_check_res(ptr(A, Cap), Ctx, Check0),
    raw_res(Check0, Check),
    checked_call_result(Check, Cap, Res, Args, Xs, Ctx, Env0, S0, Result).

local_pointer(ctx(_, _, _, _, filc, Locals), Name, Off, ptr(A, obj(Base))) :-
    ( get_assoc(Name, Locals, Base), integer(Base) -> true
    ; throw(nanofil_error('local access before allocation')) ),
    A is Base + Off.

% Only free and libpizlo zgc_free's ordinary signature is modeled.
% Resolution comes first: an in-module function or data symbol is handled
% above. Other signatures and external calls are explicit gaps, not
% silently failed relations or guessed libc effects.
external_call_outcome(filc, _, F, Res, Args, Xs,
                      s(Mem0, Fuel), Out, s(Mem, Fuel)) :-
    memberchk(F, [free, zgc_free]), !,
    (   Res == void, Args = [arg(p, _)], Xs = [P]
    ->  free_res(P, Mem0, Freed, Mem), free_outcome(Freed, Out)
    ;   format(atom(Msg), 'interpreter supports only void ~w(p)', [F]),
        throw(nanofil_error(Msg))
    ).
external_call_outcome(_, _, F, _, _, _, _, _, _) :-
    format(atom(Msg), 'cannot interpret a call to external ~w', [F]),
    throw(nanofil_error(Msg)).

free_outcome(ok, ret).
free_outcome(trap(Why), trap(Why)).

% width_value_class(+Width, -K): a store of Width reads its value at K.
width_value_class(b, w).
width_value_class(h, w).
width_value_class(w, w).
width_value_class(l, l).
width_value_class(p, p).
width_value_class(s, s).
width_value_class(d, d).
width_value_class(x, x).

%! function_check_res(+P, +Ctx, -Res) is det.
%
%  P designates a function only when it carries that function's
%  capability at its exact callable address. An unknown address is not
%  proof; an external symbol's kind is unknown to the interpreter, which
%  must not guess that it names a function.
function_check_res(ptr(A, Cap), ctx(_, Globals, _, _, _, _), Res) :-
    must_be(callable, Cap),
    cap_function_res(Cap, A, Globals, Res).

cap_function_res(fn(F), A, Globals, Res) :-
    (   get_assoc(F, Globals, ptr(FnAddr, _)),
        A == FnAddr
    ->  Res = ok
    ;   Res = trap(not_a_function)
    ).
cap_function_res(ext(F), _, _, _) :-
    format(atom(Msg), 'cannot interpret a call to external ~w', [F]),
    throw(nanofil_error(Msg)).
cap_function_res(none, _, _, trap(not_a_function)).
cap_function_res(obj(_), _, _, trap(not_a_function)).
cap_function_res(ro(_), _, _, trap(not_a_function)).

% A target check authorizes the call, not its signature. Only a failed
% target check becomes unchecked in raw_call; ABI and callee traps keep
% their meaning. The conversions below are shared with unchecked call.
checked_call_result(ok, fn(F), Res, Args, Xs, Ctx, Env0, S0, Result) :-
    Ctx = ctx(Fns, Globals, _, _, Mode, _),
    get_assoc(F, Fns, fn(Ret, Params, _, _)),
    indirect_call_conv(Ret, Params, Res, Args, Xs, Fixed, Conv),
    conv_call_result(Conv, Fns, Globals, Mode, F, Fixed, Xs, Res, Env0, S0, Result).
checked_call_result(trap(Why), _, _, _, _, _, _, S, stop(trap(Why), S)).
checked_call_result(unchecked(Why), _, _, _, _, _, _, S, stop(unchecked(Why), S)).

% conv_call_result(+Conv, +Fns, +Globals, +Mode, +F, +Ys, +Packet, +Res, +Env0,
% +S0, -Result): the result of an indirect call to F on Ys, with the
% call's conversion Conv.
conv_call_result(trap(Why), _, _, _, _, _, _, _, _, S0, stop(trap(Why), S0)).
conv_call_result(same, Fns, Globals, Mode, F, Ys, Packet, Res, Env0, S0, Result) :-
    call_packet(Fns, Globals, Mode, F, Ys, Packet, S0, Out, S),
    call_outcome_result(Out, Res, Env0, S, Result).
conv_call_result(conv(CallerWords, CalleeWords), Fns, Globals, Mode, F, Ys, Packet,
                 Res, Env0, S0, Result) :-
    call_packet(Fns, Globals, Mode, F, Ys, Packet, S0, Out0, S),
    converted_outcome(CallerWords, CalleeWords, Out0, Out),
    call_outcome_result(Out, Res, Env0, S, Result).

/* indirect_call_conv(+CalleeRet, +Params, +Res, +Args, +Xs, -Ys, -Conv):
   a call through a function pointer. When the classes the call site
   passes and expects give the callee's signature (w and l are the same
   word), it is a direct call. Otherwise it goes through the callee's
   generic entry: each argument and result word is 8 bytes with its lower
   beside it, so a p word read as an integer is its address and an
   integer read as p has no capability. Too few arguments trap before
   entry. Only a normal return checks the number of result words.
   Conv is same, conv(CallerWords, CalleeWords) or trap(Why). */
indirect_call_conv(Ret, Params, Res, Args, Xs, Ys, Conv) :-
    length(Params, NParams),
    length(Args, NArgs),
    result_words(Res, CallerWords),
    % A data function's words are counted when it returns.
    ( Ret == data -> CalleeWords = CallerWords ; return_words(Ret, CalleeWords) ),
    findall(K, member(param(K, _), Params), ParamClasses),
    findall(K, member(arg(K, _), Args), ArgClasses),
    (   NArgs < NParams -> Conv = trap(argument_size)
    ;   length(Xs1, NParams), append(Xs1, _, Xs),
        length(ArgClasses1, NParams), append(ArgClasses1, _, ArgClasses),
        maplist(generic_word, ArgClasses1, ParamClasses, Xs1, Ys),
        (   maplist(word_class, CallerWords, WordClasses),
            maplist(word_class, CalleeWords, WordClasses)
        ->  Conv = same
        ;   Conv = conv(CallerWords, CalleeWords)
        )
    ).

% result_words(+Res, -Ks) and return_words(+Ret, -Ks): the classes of
% the words a call site reads and a function returns.
result_words(void, []).
result_words(result(_, K), [K]).
result_words(tuple(Tos), Ks) :- findall(K, member(result(_, K), Tos), Ks).

return_words(void, []).
return_words(tuple(Ks), Ks).
return_words(w, [w]).
return_words(l, [l]).
return_words(p, [p]).
return_words(s, [s]).
return_words(d, [d]).

% word_class(?K, ?Class): Class is p for p, and int for w and l, which
% are the same word.
word_class(w, int).
word_class(l, int).
word_class(p, p).
word_class(s, s).
word_class(d, d).

% generic_word(+From, +To, +X, -Y): Y is the word X written at class From
% and read at class To through the generic entry.
generic_word(w, To, X, Y) :- ( To == w -> Y = X ; int_word_as(To, X, Y) ).
generic_word(l, To, X, Y) :- int_word_as(To, X, Y).
generic_word(p, To, X, Y) :- pointer_word_as(To, X, Y).
generic_word(s, To, X, Y) :- int_word_as(To, X, Y).
generic_word(d, To, X, Y) :- int_word_as(To, X, Y).

int_word_as(w, X, Y) :- word_at_class(w, X, Y).
int_word_as(l, X, X).
int_word_as(p, X, ptr(X, none)).
int_word_as(s, X, Y) :- word_at_class(s, X, Y).
int_word_as(d, X, Y) :- word_at_class(d, X, Y).

% A p word read as an integer is its address. An integer held at p (see
% class_arg/2) is its own address: the defaulty case keeps the
% if-then-else.
pointer_word_as(w, X, Y) :- pointer_address(X, A), word_at_class(w, A, Y).
pointer_word_as(l, X, A) :- pointer_address(X, A).
pointer_word_as(p, X, X).
pointer_word_as(s, X, Y) :- pointer_address(X, A), word_at_class(s, A, Y).
pointer_word_as(d, X, Y) :- pointer_address(X, A), word_at_class(d, A, Y).

pointer_address(X, A) :- ( X = ptr(A0, _) -> A = A0 ; A = X ).

% converted_outcome(+CallerWords, +CalleeWords, +Out0, -Out): Out is the
% callee's outcome Out0 as a call site that reads CallerWords reads it.
% An outcome that does not return passes unchanged.
converted_outcome(CallerWords, CalleeWords, Out0, Out) :-
    (   outcome_words(Out0, Xs0)
    ->  (   CalleeWords == [], Out0 == ret -> Ks = [l], Packet = [0]
        ;   Ks = CalleeWords, Packet = Xs0
        ),
        length(CallerWords, N), length(Ks, Available),
        (   Available < N -> Out = trap(return_size)
        ;   length(Xs, N), append(Xs, _, Packet),
            length(CalleeWords1, N), append(CalleeWords1, _, Ks),
            maplist(generic_word, CalleeWords1, CallerWords, Xs, Ys),
            outcome_words(Out, Ys)
        )
    ;   Out = Out0
    ).

% outcome_words(?Out, ?Xs): the returning outcome Out returns the words
% Xs. Fails for an outcome that does not return.
outcome_words(ret, []).
outcome_words(ret(X), [X]).
outcome_words(rets(Xs), Xs) :- Xs = [_, _|_].

class_value_x(Ctx, Env, K, V, X) :- value_x(K, V, Ctx, Env, X).
arg_x(Ctx, Env, arg(K, V), X) :- value_x(K, V, Ctx, Env, X).

% res_result/5, store_res_result/4 and call_outcome_result/5 relate an
% operation's Res, or a callee's outcome, to the instruction's Result.
res_result(val(X), D, Env0, S, cont(Env, S)) :- put_assoc(D, Env0, X, Env).
res_result(ub(Why), _, _, S, stop(ub(Why), S)).
res_result(trap(Why), _, _, S, stop(trap(Why), S)).
res_result(unchecked(Why), _, _, S, stop(unchecked(Why), S)).

store_res_result(ok, Env, S, cont(Env, S)).
store_res_result(ub(Why), _, S, stop(ub(Why), S)).
store_res_result(trap(Why), _, S, stop(trap(Why), S)).
store_res_result(unchecked(Why), _, S, stop(unchecked(Why), S)).

call_outcome_result(ret(X), Res, Env0, S, cont(Env, S)) :-
    ret_env(Res, X, Env0, Env).
call_outcome_result(rets(Xs), Res, Env0, S, cont(Env, S)) :-
    rets_env(Res, Xs, Env0, Env).
call_outcome_result(ret, void, Env, S, cont(Env, S)).
% A data function's words, read as the call site reads them through the
% generic entry; too few fail its size check.
call_outcome_result(data(Xs), Res, Env0, S, Result) :-
    result_words(Res, Ks), length(Ks, N), length(Xs, NXs),
    (   NXs < N -> Result = stop(trap(return_size), S)
    ;   length(Xs1, N), append(Xs1, _, Xs),
        maplist(generic_word(p), Ks, Xs1, Ys),
        (   Ys == [] -> Out = ret ; Ys = [Y] -> Out = ret(Y) ; Out = rets(Ys) ),
        call_outcome_result(Out, Res, Env0, S, Result)
    ).
call_outcome_result(unreachable, _, _, S, stop(unreachable, S)).
call_outcome_result(ub(Why), _, _, S, stop(ub(Why), S)).
call_outcome_result(trap(Why), _, _, S, stop(trap(Why), S)).
call_outcome_result(unchecked(Why), _, _, S, stop(unchecked(Why), S)).
call_outcome_result(out_of_fuel, _, _, S, stop(out_of_fuel, S)).
call_outcome_result(unknown(Why), _, _, S, stop(unknown(Why), S)).

% ret_env(+Res, +X, +Env0, -Env) and rets_env(+Res, +Xs, +Env0, -Env):
% Env is Env0 with the returned word X, or words Xs, bound as the call
% site's Res reads them.
ret_env(result(T, K), X, Env0, Env) :- to_word_env(result(T, K), X, Env0, Env).
ret_env(void, _, Env, Env).

rets_env(tuple(Tos), Xs, Env0, Env) :- foldl(to_word_env, Tos, Xs, Env0, Env).
rets_env(void, _, Env, Env).

to_word_env(result(tmp(D), K), X0, Env0, Env) :-
    word_at_class(K, X0, X),
    put_assoc(D, Env0, X, Env).

% word_at_class(+K, ?X0, ?X): X is the word X0 taken at class K, its low
% bits(K) bits; a p word is itself.
word_at_class(w, X0, X) :- modulus(w, Mod), int_is(X, X0 mod Mod).
% A limit's snapshot (docs/bounds.md) is no integer; only check_limit
% reads it (ir.pl's limit_reads/2).
word_at_class(l, X0, X) :-
    (   nonvar(X0), X0 = limit(_, _) -> X = X0
    ;   modulus(l, Mod), int_is(X, X0 mod Mod)
    ).
word_at_class(p, X, X).
word_at_class(a, X, X).
word_at_class(f, X, X).
word_at_class(s, X0, X) :- must_be(integer, X0), X is X0 mod 4294967296.
word_at_class(d, X0, X) :- must_be(integer, X0), X is X0 mod 18446744073709551616.
word_at_class(x, X0, X) :- must_be(integer, X0), X is X0 mod (1 << 80).

% value_x(+K, +V, +Ctx, +Env, -X): X is the IR value V read at class K,
% which takes its low bits(K) bits. value_x_/5 indexes on the value. A
% symbol the module does not define is ptr(0, ext(Name)) in filc mode;
% in plain mode (which the validator rejects) the read fails.
value_x(K, V, Ctx, Env, X) :- value_x_(V, K, Ctx, Env, X).

value_x_(tmp(N), K, _, Env, X) :-
    (   get_assoc(N, Env, X0) -> true
    ;   format(atom(Msg), 'read of tmp(~w) before any assignment', [N]),
        throw(nanofil_error(Msg))
    ),
    word_at_class(K, X0, X).
value_x_(const(N), K, _, _, X) :-
    modulus(K, Mod),
    A is N mod Mod,
    constant_at_class(K, A, X).
value_x_(global(N), _, ctx(_, Globals, _, _, Mode, _), _, X) :-
    (   get_assoc(N, Globals, X0) -> X = X0
    ;   undefined_symbol(Mode, N, X)
    ).

% constant_at_class(+K, +A, -X): X is the constant A at class K; at p it
% is a pointer with no capability.
constant_at_class(w, A, A).
constant_at_class(l, A, A).
constant_at_class(p, A, ptr(A, none)).
constant_at_class(s, A, A).
constant_at_class(d, A, A).
constant_at_class(x, A, A).

undefined_symbol(filc, N, ptr(0, ext(N))).

% Flight's two components are read independently from the old
% environment. Projecting an address takes its low 64 bits; projecting
% a lower copies capability identity without inspecting it or its address.
flight_arg_x(Ctx, Env, address(P), X) :- !,
    value_x(p, P, Ctx, Env, ptr(A, _)),
    word_at_class(l, A, X).
flight_arg_x(Ctx, Env, V, X) :- value_x(l, V, Ctx, Env, X).

flight_cap(none, _, _, none).
flight_cap(lower(P), Ctx, Env, Cap) :- value_x(p, P, Ctx, Env, ptr(_, Cap)).

%% Operations

%! op_res(+Op, +K, +Mode, +Args, +S0, -Res, -S) is nondet.
%
%  Res is val(X), ub(Why) or trap(Why). Op is an IR term (ir.pl). Commit
%  before integer dispatch: float bits must never get CLP(Z) arithmetic,
%  even if a caller asks for a different result on backtracking.
op_res(cmp(C, CK), _, _, [A, B], S, val(R), S) :-
    memberchk(CK, [s, d, x]), !, ieee_compare(CK, C, A, B, R).
op_res(Op, K, _, Xs, S, val(R), S) :-
    memberchk(K, [s, d, x]), memberchk(Op, [add, sub, mul, div, neg, copy]), !,
    float_arithmetic(Op, K, Xs, R).
op_res(Op, K, Mode, Xs, S0, Res, S) :-
    op_kind(Op, Kind),
    kind_res(Kind, Op, K, Mode, Xs, S0, Res, S).

% kind_res(+Kind, +Op, +K, +Mode, +Args, +S0, -Res, -S): as op_res/7, for
% Op of Kind. Loads and allocs use the memory; the rest is arithmetic.
% A setjmp's first return (docs/setjmp.md): the checked pointer store of
% the runtime's jmpbuf into Buf, which traps as that store does, then 0.
% The jmpbuf is a special object no load or store may use, so the stored
% pointer has no capability; its address is Buf's own, nonzero as the
% jmpbuf's is, so it is not null and free through it traps. A second
% return is not modelled: longjmp is an external call.
kind_res(setjmp, setjmp(_), w, filc, [Buf, _], s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    Buf = ptr(A, _),
    store_res(filc, p, Mem0, Buf, ptr(A, none), Res0, Mem),
    checked_res(Res0, 0, Res).
kind_res(load, load(T), K, Mode, Args, S0, Res, S) :-
    load_op_res(T, K, Mode, Args, S0, Res, S).
kind_res(atomic_load, atomic_load(p), p, filc, [ptr(A, Cap)], s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    access_res(Mem0, A, Cap, 8, read, 8, Check),
    ( Check == ok -> atomic_pointer(Mem0, A, P, Mem), Res = val(P) ; Res = Check, Mem = Mem0 ).
kind_res(check, check(Lo, Hi, Rights, Align), a, filc, [ptr(A, Cap)],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    raw_address(A, Lo, B),
    Size is Hi - Lo,
    access_res(Mem, B, Cap, Size, Rights, Align, Res0),
    checked_res(Res0, ptr(A, Cap), Res).
% A check_ahead (docs/schedule.md) is its check of [Lo, AHi), the
% access's own requirement, with that check's trap; when that passes
% and [Lo, Hi) does not, it traps early(Why): a trap the reference
% program reaches later, which only the oracle's earlier-trap rule
% accepts (main.pl's pizlonation_verdict/4).
kind_res(check_ahead, check_ahead(Lo, Hi, Rights, Align, AHi), a, filc, [ptr(A, Cap)],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    raw_address(A, Lo, B),
    Need is AHi - Lo,
    access_res(Mem, B, Cap, Need, Rights, Align, Res0),
    (   Res0 = trap(Why) -> Res = trap(Why)
    ;   Size is Hi - Lo,
        access_res(Mem, B, Cap, Size, Rights, Align, Res1),
        (   Res1 = trap(Why) -> Res = trap(early(Why)) ; Res = val(ptr(A, Cap)) )
    ).
% A renew runs the check's whole access test on its own pointer P
% (docs/m7.md, round 4), which has the capability of Q1's: P may lie at
% a distance from Q1's pointer (docs/schedule.md). Only a freed object
% or a write to a read-only one is the program's trap, as the reference
% check's; any other failure means the span the validator relied on was
% false: unchecked(span).
kind_res(renew, renew(Lo, Hi, Rights, Align), a, filc, [ptr(_, Cap1), ptr(A, Cap)],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    Cap1 == Cap, !,
    raw_address(A, Lo, B),
    Size is Hi - Lo,
    access_res(Mem, B, Cap, Size, Rights, Align, Res0),
    renew_res(Res0, ptr(A, Cap), Mem, Res).
% P is not of the object Q1's check saw (pointer_distance/4 was wrong).
kind_res(renew, renew(_, _, _, _), a, filc, [_, _], S, unchecked(alias), S).
% A renew_hull (docs/forward.md) is a renew whose two sources both have
% P's capability: the same access test on P, the same traps; any other
% failure is unchecked(span), another object's source unchecked(alias).
kind_res(renew_hull, renew_hull(Lo, Hi, Rights, Align), a, filc,
         [ptr(_, CapL), ptr(_, CapH), ptr(A, Cap)], s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    CapL == Cap, CapH == Cap, !,
    raw_address(A, Lo, B),
    Size is Hi - Lo,
    access_res(Mem, B, Cap, Size, Rights, Align, Res0),
    renew_res(Res0, ptr(A, Cap), Mem, Res).
kind_res(renew_hull, renew_hull(_, _, _, _), a, filc, [_, _, _], S, unchecked(alias), S).
% A half check (docs/half.md) is its check of P, which has Q1's
% capability. Natively it tests only Bound, upper or lower, and for
% lower the free flag, then the read-only flag for a write and the
% alignment, as the check does. Where that test and the check disagree,
% the bound the validator took as known was false: unchecked(half).
kind_res(half_check, half_check(Bound, Lo, Hi, Rights, Align), a, filc, [ptr(_, Cap1), ptr(A, Cap)],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    Cap1 == Cap, !,
    raw_address(A, Lo, B),
    Size is Hi - Lo,
    access_res(Mem, B, Cap, Size, Rights, Align, Res0),
    (   half_passes(Bound, Mem, B, Size, Cap, Rights, Align, Passes)
    ->  half_res(Res0, Passes, ptr(A, Cap), Res)
    ;   Res = unchecked(half)
    ).
kind_res(half_check, half_check(_, _, _, _, _), a, filc, [_, _], S, unchecked(alias), S).
% A span test (docs/m7.md, round 5) compares the object's current
% bounds with the span, addresses modulo 2^64 as native code forms them;
% it is 0 for any capability that is not an object's, and never traps.
kind_res(span_test, span_test(Lo, Hi), w, filc, [ptr(A, Cap)],
         s(Mem, Fuel), val(G), s(Mem, Fuel)) :-
    Mem = mem(_, Rs, _, _),
    (   ( Cap = obj(Base) ; Cap = ro(Base) ),
        object_region(Base, Rs, region(Base, End, _, _)),
        raw_address(A, Lo, L), raw_address(A, Hi, H),
        Base =< L, L < H, H =< End
    ->  G = 1
    ;   G = 0
    ).
% renew_if is its check when G is 0. When G is 1 it runs the check's
% whole access test too: a freed object, a write to a read-only one and
% a misaligned address are the program's traps, which the native fast
% path tests itself; any other failure means the guard or the interval
% rules were wrong: unchecked(span).
kind_res(renew_if, renew_if(Lo, Hi, Rights, Align), a, filc, [ptr(A, Cap), G],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    raw_address(A, Lo, B),
    Size is Hi - Lo,
    access_res(Mem, B, Cap, Size, Rights, Align, Res0),
    (   G =:= 0 -> checked_res(Res0, ptr(A, Cap), Res)
    ;   Res0 = trap(misaligned) -> Res = trap(misaligned)
    ;   renew_res(Res0, ptr(A, Cap), Mem, Res)
    ).
% A limit (docs/bounds.md) is an opaque snapshot, which only check_limit
% reads (ir.pl's limit_reads/2): the capability and the access size it
% was taken for. Natively it holds the object's upper bound then, which
% changes only when the object is freed, and check_limit tests the free
% flag too; here a free empties the bounds the check reads directly.
kind_res(limit, limit(Size), l, filc, [ptr(_, Cap)], S, val(limit(Cap, Size)), S).
% check_limit is its check when its limit was taken of P's capability
% for its size. A limit of another capability or size means the
% validator's lower chain or the pass was wrong: unchecked(limit).
kind_res(check_limit, check_limit(Lo, Hi, Rights, Align), a, filc, [ptr(A, Cap), U],
         s(Mem, Fuel), Res, s(Mem, Fuel)) :-
    Size is Hi - Lo,
    (   U == limit(Cap, Size)
    ->  raw_address(A, Lo, B),
        access_res(Mem, B, Cap, Size, Rights, Align, Res0),
        checked_res(Res0, ptr(A, Cap), Res)
    ;   Res = unchecked(limit)
    ).
kind_res(ld, raw_load(T, Off), K, filc, [ptr(A, Cap)], S0, Res, S) :-
    raw_address(A, Off, B),
    load_op_res(T, K, filc, [ptr(B, Cap)], S0, Res0, S),
    raw_res(Res0, Res).
kind_res(ld_pointer, raw_load_pointer(Off, Effects), p, filc, [ptr(A, Cap)],
         s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    raw_address(A, Off, B),
    access_res(Mem0, B, Cap, 8, read, 8, Check),
    pointer_load_effects_res(Check, Effects, B, Mem0, Res, Mem).
kind_res(cas, cas(T), K, filc, [E, N, ptr(A, Cap)], S0, Res, S) :-
    cas_res(T, K, E, N, A, Cap, S0, Res, S).
kind_res(raw_cas, raw_cas(T, Off), K, filc, [ptr(A, Cap), E, N], S0, Res, S) :-
    raw_address(A, Off, B),
    cas_res(T, K, E, N, B, Cap, S0, Res0, S),
    raw_res(Res0, Res).
kind_res(alloc, alloc(Align), _, Mode, [Size], s(Mem0, Fuel), Res,
         s(Mem, Fuel)) :-
    alloc_res(Mode, Mem0, Align, Size, Res, Mem).
kind_res(va_arg, _, K, filc, [P], S0, Res, S) :-
    pointer_load_res(filc, [P], S0, Cursor, S1),
    va_cursor_res(Cursor, K, P, S1, Res, S).
kind_res(additive, Op, K, _, Xs, S, Res, S) :- additive_res(K, Op, Xs, Res).
kind_res(alu, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(shift, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(neg, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(select, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(copy, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(ptoi, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(itop, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(cmp, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(ext, Op, K, _, Xs, S, Res, S) :- alu(Op, K, Xs, Res).
kind_res(float_convert, ext(s), K, _, [X], S, val(R), S) :-
    ieee_convert(s, K, X, R).
kind_res(float_convert, ext(d), x, _, [X], S, val(R), S) :-
    ieee_convert(d, x, X, R).
kind_res(float_convert, truncd, s, _, [X], S, val(R), S) :-
    ieee_convert(d, s, X, R).
kind_res(float_convert, truncx, K, _, [X], S, val(R), S) :-
    ieee_convert(x, K, X, R).
kind_res(float_convert, sqrt, K, _, [X], S, val(R), S) :-
    ieee_sqrt(K, X, R).
kind_res(float_to_int, Op, K, _, [X], S, Res, S) :-
    float_integer(Op, K, X, Res).
kind_res(int_to_float, Op, K, _, [X], S, val(R), S) :-
    must_be(integer, X), integer_source(Op, X, N), ieee_from_int(K, N, R).
kind_res(cast, _, _, _, [X], S, val(X), S) :- must_be(integer, X).

float_arithmetic(copy, _, [X], X) :- must_be(integer, X).
float_arithmetic(neg, K, [X], R) :- ieee_neg(K, X, R).
float_arithmetic(Op, K, [X, Y], R) :- ieee_binary(K, Op, X, Y, R).

integer_source(swtof, X, N) :- signed(w, X, N).
integer_source(uwtof, X, X).
integer_source(sltof, X, N) :- signed(l, X, N).
integer_source(ultof, X, X).

float_integer(Op, K, X, Res) :-
    float_source(Op, From, Sign),
    modulus(K, M),
    ( From == x -> extended_integer(Sign, X, M, Res)
    ; sse_integer(From, Sign, K, X, M, V), R is V mod M, Res = val(R) ).

extended_integer(Sign, X, M, Res) :-
    ( Sign == signed -> Min is -(M // 2), Max is M // 2 - 1
    ; Min = 0, Max is M - 1 ),
    ( ieee_to_int(x, X, N), N >= Min, N =< Max
    -> R is N mod M, Res = val(R)
    ; Res = ub(float_conversion) ).

% Unsigned conversions use a signed 64-bit instruction. At or above
% 2^63 the long conversion subtracts that bias and flips the high bit.
% Of the nonfinite inputs only positive infinity takes this branch.
sse_integer(From, Sign, K, X, M, V) :-
    ( Sign == signed -> H is M // 2 ; H is 1 << 63 ),
    ( ieee_to_int(From, X, N) ->
        ( Sign == unsigned, K == l, N >= H ->
            ( N < 2 * H -> V = N ; V = 0 )
        ; N >= -H, N < H -> V = N
        ; V = H )
    ; Sign == unsigned, K == l, ieee_compare(From, gt, X, 0, 1) -> V = 0
    ; V = H ).

float_source(stosi, s, signed). float_source(stoui, s, unsigned).
float_source(dtosi, d, signed). float_source(dtoui, d, unsigned).
float_source(xtosi, x, signed). float_source(xtoui, x, unsigned).

% A va_arg of class K takes Step bytes at an Align-aligned cursor, as
% filc_get_next_ptr_bytes_for_va_arg does: a long double's cell is 16
% bytes at 16, of which it reads its 10.
va_cell(x, 16, 16) :- !.
va_cell(K, Size, 8) :- width_bytes(K, Size).

va_cursor_res(trap(Why), _, _, S, trap(Why), S).
va_cursor_res(val(ptr(A, Cap)), K, P, s(Mem0, Fuel), Res, S) :-
    va_cell(K, Step, Align), width_bytes(K, Size),
    Aligned is (A + Align - 1) // Align * Align,
    access_res(Mem0, Aligned, Cap, Step, read, 8, Check),
    va_checked_res(Check, K, P, Aligned, Size-Step, s(Mem0, Fuel), Res, S).

va_checked_res(trap(Why), _, _, _, _, S, trap(Why), S).
va_checked_res(ok, K, P, A, Size-Step, s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    Next is A + Step,
    store_res(filc, l, Mem0, P, Next, Store, Mem1),
    ( Store = trap(Why) -> Res = trap(Why), Mem = Mem1
    ; K == p -> pointer_access_load(ok, Mem1, A, Res, Mem)
    ; load_res(filc, Mem1, A, Size, Res, Mem) ).

%! checked_res(+Res0, +P, -Res) is det.
%
%  A check whose access_res/7 is Res0 yields P, proven, or traps.
checked_res(ok, P, val(P)).
checked_res(trap(Why), _, trap(Why)).

asm_in_x(Ctx, Env, _-V, X) :- value_x(w, V, Ctx, Env, X).

%! renew_res(+Res0, +P, +Mem, -Res) is det.
%
%  A renew (docs/m7.md, round 4) of P whose access_res/7 is Res0 yields
%  P, proven, or traps as the check it replaced would: a read-only trap
%  stands, and a freed object traps out of bounds. Any other failure
%  means the earlier check's bounds did not cover this access, which a
%  valid renew rules out, so it is unchecked(span), a broken pass.
renew_res(ok, P, _, val(P)).
renew_res(trap(readonly), _, _, trap(readonly)).
renew_res(trap(Why), ptr(_, Cap), mem(_, Rs, _, _), Res) :-
    Why \== readonly,
    (   ( Cap = obj(Base) ; Cap = ro(Base) ),
        object_region(Base, Rs, region(_, _, _, freed))
    ->  Res = trap(out_of_bounds)
    ;   Res = unchecked(span)
    ).

% half_passes(+Bound, +Mem, +B, +Size, +Cap, +Rights, +Align, -Passes):
% Passes is true when a half check's native test passes at address B
% (filc_amd64's half_bounds//5): upper, B + Size =< upper; lower, B
% taken signed at or above lower. Both require a live object, not
% read-only for a write, and aligned. Fails for a capability that is not
% an object's, whose header no half check may read.
half_passes(Bound, mem(_, Rs, _, _), B, Size, Cap, Rights, Align, Passes) :-
    ( Cap = obj(Base), Ro = false ; Cap = ro(Base), Ro = true ), !,
    object_region(Base, Rs, region(Base, End, _, Life)),
    (   half_bound(Bound, B, Size, Base, End, Life),
        \+ ( Rights == write, Ro == true ),
        B mod Align =:= 0
    ->  Passes = true
    ;   Passes = false
    ).

half_bound(upper, B, Size, _, End, live) :- B + Size =< End.
half_bound(lower, B, _, Base, _, live) :-
    ( B >= 1 << 63 -> S is B - (1 << 64) ; S = B ),
    S >= Base.

half_res(ok, true, P, val(P)).
half_res(trap(Why), false, _, trap(Why)).
half_res(ok, false, _, unchecked(half)).
half_res(trap(_), true, _, unchecked(half)).

%! raw_res(+Res0, -Res) is det.
%
%  A raw access is the access its check covers, made again without
%  trapping: what would have trapped is unchecked.
raw_res(val(X), val(X)).
raw_res(ok, ok).
raw_res(ub(Why), ub(Why)).
raw_res(trap(Why), unchecked(Why)).

% raw_address(+A, +Off, -B): B is the address A plus the constant Off.
raw_address(A, Off, B) :- B is (A + Off) mod 18446744073709551616.

alloc_pointer(plain, Base, Base).
alloc_pointer(filc, Base, ptr(Base, obj(Base))).

% load_op_res(+T, +K, +Mode, +Args, +S0, -Res, -S): Res is the result of
% a load of type T at class K. A load reads Size bytes and extends them
% as T names; load(l) takes them as they are.
load_op_res(p, _, Mode, Args, S0, Res, S) :-
    pointer_load_res(Mode, Args, S0, Res, S).
load_op_res(l, _, Mode, Args, S0, Res, S) :-
    int_load_res(Mode, 8, Args, S0, Res, S).
load_op_res(s, _, Mode, Args, S0, Res, S) :-
    int_load_res(Mode, 4, Args, S0, Res, S).
load_op_res(d, _, Mode, Args, S0, Res, S) :-
    int_load_res(Mode, 8, Args, S0, Res, S).
load_op_res(x, _, Mode, Args, S0, Res, S) :-
    int_load_res(Mode, 10, Args, S0, Res, S).
load_op_res(sw, K, Mode, Args, S0, Res, S) :-
    ext_load_res(sw, 4, K, Mode, Args, S0, Res, S).
load_op_res(uw, K, Mode, Args, S0, Res, S) :-
    ext_load_res(uw, 4, K, Mode, Args, S0, Res, S).
load_op_res(sh, K, Mode, Args, S0, Res, S) :-
    ext_load_res(sh, 2, K, Mode, Args, S0, Res, S).
load_op_res(uh, K, Mode, Args, S0, Res, S) :-
    ext_load_res(uh, 2, K, Mode, Args, S0, Res, S).
load_op_res(sb, K, Mode, Args, S0, Res, S) :-
    ext_load_res(sb, 1, K, Mode, Args, S0, Res, S).
load_op_res(ub, K, Mode, Args, S0, Res, S) :-
    ext_load_res(ub, 1, K, Mode, Args, S0, Res, S).

% load(p) exists in filc mode only. It reads the word and the capability
% the last store(p, ...) left there, none if there was none.
pointer_load_res(filc, [ptr(A, Cap)], s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    access_res(Mem0, A, Cap, 8, read, 8, Res0),
    pointer_access_load(Res0, Mem0, A, Res, Mem).

pointer_access_load(ok, Mem0, A, val(ptr(U, C)), Mem) :-
    load_res(filc, Mem0, A, 8, val(U), Mem),
    cell_lower(Mem, A, C).
pointer_access_load(trap(Why), Mem, _, trap(Why), Mem).

cell_lower(mem(_, _, _, Aux), A, C) :-
    (   get_assoc(A, Aux, Slot)
    ->  ( Slot = boxed(_, Lower) -> C = Lower ; C = Slot )
    ;   C = none
    ).

% An integer store may have changed primary bytes since publication.
% Only an atomic read or a pointer CAS uses the address in the box.
atomic_pointer(Mem0, A, ptr(U, C), Mem) :-
    Mem0 = mem(_, _, _, Aux),
    (   get_assoc(A, Aux, boxed(Address, Lower))
    ->  U = Address, C = Lower, Mem = Mem0
    ;   pointer_access_load(ok, Mem0, A, val(ptr(U, C)), Mem)
    ).

% Execute the supplied pointer-access protocol. Its local state keeps
% the lower and primary address separate until the load completes.
pointer_load_effects_res(ok, Effects, A, Mem0, val(P), Mem) :-
    foldl(pointer_load_effect(A), Effects,
          loaded(none, ptr(0, none), Mem0), loaded(_, P, Mem)).
pointer_load_effects_res(trap(Why), _, _, Mem, unchecked(Why), Mem).

pointer_load_effect(A, aux_read, loaded(_, ptr(U, _), Mem),
                    loaded(C, ptr(U, C), Mem)) :-
    cell_lower(Mem, A, C).
pointer_load_effect(_, lower_resolve, loaded(C, ptr(U, _), Mem),
                    loaded(C, ptr(U, C), Mem)).
pointer_load_effect(A, atomic_read, loaded(_, _, Mem0), loaded(C, ptr(U, C), Mem)) :-
    atomic_pointer(Mem0, A, ptr(U, C), Mem).
pointer_load_effect(A, address_read, loaded(C, ptr(_, Lower), Mem0),
                    loaded(C, ptr(U, Lower), Mem)) :-
    load_res(filc, Mem0, A, 8, val(U), Mem).

% The interpreter has no GC, aux allocation or asynchronous frees.
% Ensure/barrier/reload are therefore abstract identities, not a claim
% that native helpers cannot exit or fail. The observable writes still
% execute in list order: lower first, then primary bytes, without another
% bounds check after ensure-aux. Regions and Next are carried opaquely.
pointer_store_effects_res(ok, Effects, A, P, Mem0, ok, Mem) :-
    foldl(pointer_store_effect(A, P), Effects, Mem0, Mem).
pointer_store_effects_res(trap(Why), _, _, _, Mem, unchecked(Why), Mem).

pointer_store_effect(_, _, aux_ensure, Mem, Mem).
pointer_store_effect(_, _, lower_barrier, Mem, Mem).
pointer_store_effect(_, _, rooted_reload, Mem, Mem).
pointer_store_effect(A, ptr(U, C), atomic_write, mem(Bytes0, Rs, Next, Aux0),
                     mem(Bytes, Rs, Next, Aux)) :-
    int_is(Address, U mod (1 << 64)),
    put_assoc(A, Aux0, boxed(Address, C), Aux),
    le_bytes(8, Address, Written),
    written_bytes(Written, A, Bytes0, Bytes).
pointer_store_effect(A, ptr(_, C), lower_write,
                     mem(Bytes, Rs, Next, Aux0), mem(Bytes, Rs, Next, Aux)) :-
    stored_aux(cap(C), A, Aux0, Aux).
pointer_store_effect(A, ptr(U, _), address_write,
                     mem(Bytes0, Rs, Next, Aux), mem(Bytes, Rs, Next, Aux)) :-
    le_bytes(8, U, Written),
    written_bytes(Written, A, Bytes0, Bytes).

% cas_res(+T, +K, +E, +N, +A, +Cap, +S0, -Res, -S): the cas(T) of
% Expected E and New N at A (ir.pl): a write check of its width, at
% its width's alignment; then old, the T at A, and N written there when
% old's bytes are E's low bytes (for p, when the addresses are equal,
% whatever the capabilities). Res is old, as load(T) would give it.
cas_res(T, K, E, N, A, Cap, s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    access_size_align(cas(T), Size, Align),
    access_res(Mem0, A, Cap, Size, write, Align, Check),
    cas_checked(Check, T, K, E, N, A, Size, Mem0, Res, Mem).

cas_checked(trap(Why), _, _, _, _, _, _, Mem, trap(Why), Mem).
cas_checked(ok, p, _, ptr(EU, _), N, A, _, Mem0, val(ptr(U, C)), Mem) :-
    atomic_pointer(Mem0, A, ptr(U, C), Mem1),
    (   U =:= EU
    ->  pointer_store_effect(A, N, atomic_write, Mem1, Mem)
    ;   Mem = Mem1
    ).
cas_checked(ok, T, K, E, N, A, Size, Mem0, Res, Mem) :-
    T \== p,
    load_res(filc, Mem0, A, Size, val(U), Mem1),
    M is 1 << (8 * Size),
    (   U =:= E mod M
    ->  le_bytes(Size, N, Written),
        Mem1 = mem(Bytes0, Rs, Next, Aux),
        written_bytes(Written, A, Bytes0, Bytes),
        Mem = mem(Bytes, Rs, Next, Aux)
    ;   Mem = Mem1
    ),
    (   T == l -> Res = val(U) ; extended_res(val(U), T, K, Res) ).

ext_load_res(T, Size, K, Mode, Args, S0, Res, S) :-
    int_load_res(Mode, Size, Args, S0, Res0, S),
    extended_res(Res0, T, K, Res).

% extended_res(+Res0, +T, +K, -Res): Res is the loaded Res0 extended as
% T names and taken at class K.
extended_res(val(U), T, K, val(R)) :-
    extension(T, U, S),
    modulus(K, M),
    int_is(R, S mod M).
extended_res(ub(Why), _, _, ub(Why)).
extended_res(trap(Why), _, _, trap(Why)).

% int_load_res(+Mode, +Size, +Args, +S0, -Res, -S): Res is val(U), U the
% Size bytes at the address in Args, or why there is none.
int_load_res(Mode, Size, [A0], s(Mem0, Fuel), Res, s(Mem, Fuel)) :-
    address_access(Mode, A0, Mem0, Size, A, Res0),
    int_access_load(Res0, Mode, Mem0, A, Size, Res, Mem).

% address_access(+Mode, +A0, +Mem, +Size, -A, -Res): A is the address
% of the access value A0 and Res is ok when a Size-byte read there may
% go ahead. Fil-C checks the capability; plain mode checks the region
% when it reads.
address_access(plain, A, _, _, A, ok).
address_access(filc, ptr(A, Cap), Mem, Size, A, Res) :-
    access_res(Mem, A, Cap, Size, read, 1, Res).

int_access_load(ok, Mode, Mem0, A, Size, Res, Mem) :-
    load_res(Mode, Mem0, A, Size, Res, Mem).
int_access_load(trap(Why), _, Mem, _, _, trap(Why), Mem).

% additive_res(+K, +Op, +Xs, -Res): Res is the result of add or sub (Op)
% of class K on Xs. Pointer arithmetic keeps the capability.
additive_res(p, Op, [ptr(A, C), X], val(ptr(R, C))) :-
    modulus(l, M),
    pointer_offset(Op, A, X, M, R).
additive_res(w, Op, Xs, Res) :- alu(Op, w, Xs, Res).
additive_res(l, Op, Xs, Res) :- alu(Op, l, Xs, Res).

% pointer_offset(+Op, +A, +X, +M, -R): R is the address A plus (add) or
% minus (sub) X, modulo M.
pointer_offset(add, A, X, M, R) :- int_is(R, (A + X) mod M).
pointer_offset(sub, A, X, M, R) :- int_is(R, (A - X) mod M).

%! alu(+Op, +K, +Xs, -Res) is nondet.
%
%  Res is the result of the arithmetic Op of class K on Xs; add and sub
%  are integer here (additive_res/4). ptoi drops the capability; itop
%  has none.
alu(ptoi, _, [ptr(A, _)], val(A)).
alu(itop, _, [X], val(ptr(X, none))).

alu(add, K, [X, Y], val(R)) :- modulus(K, M), int_is(R, (X + Y) mod M).
alu(sub, K, [X, Y], val(R)) :- modulus(K, M), int_is(R, (X - Y) mod M).
alu(mul, K, [X, Y], val(R)) :- modulus(K, M), int_is(R, (X * Y) mod M).
alu(neg, K, [X], val(R)) :- modulus(K, M), int_is(R, (-X) mod M).
alu(copy, _, [X], val(X)).
% A select: an unknown choice gives both cases as solutions, as an
% unknown divisor does.
alu(select, _, [C, X, Y], val(R)) :-
    (   integer(C) -> ( C =:= 0 -> R = Y ; R = X )
    ;   C #= 0, R = Y
    ;   C #\= 0, R = X
    ).
alu(and, _, [X, Y], val(R)) :- int_is(R, X /\ Y).
alu(or, _, [X, Y], val(R)) :- int_is(R, X \/ Y).
alu(xor, _, [X, Y], val(R)) :- int_is(R, xor(X, Y)).
alu(udiv, _, [X, Y], Res) :- unsigned_division(X, Y, X // Y, Res).
alu(urem, _, [X, Y], Res) :- unsigned_division(X, Y, X mod Y, Res).
alu(div, K, [X, Y], Res) :- signed_division(K, X, Y, //, Res).
alu(rem, K, [X, Y], Res) :- signed_division(K, X, Y, rem, Res).
alu(shl, K, [X, Y], val(R)) :-
    shift_factor(K, Y, P),
    modulus(K, M),
    int_is(R, (X * P) mod M).
alu(shr, K, [X, Y], val(R)) :-
    shift_factor(K, Y, P),
    int_is(R, X // P).
alu(sar, K, [X, Y], val(R)) :-
    shift_factor(K, Y, P),
    signed(K, X, SX),
    modulus(K, M),
    int_is(R, (SX div P) mod M).
alu(ext(T), K, [X], val(R)) :-
    extension(T, X, S),
    modulus(K, M),
    int_is(R, S mod M).
alu(cmp(Cond, CK), _, [X, Y], val(B)) :- cond_bit(Cond, CK, X, Y, B).

% unsigned_division(+X, +Y, +Expr, -Res): Res is val of Expr, or val(0)
% when the divisor Y is zero, as Fil-C defines it since deluge (KillUB
% divides 0 by 1; docs/ub.md). An unknown Y gives both cases as
% solutions; a known one takes the fast path.
unsigned_division(_, Y, Expr, Res) :-
    (   integer(Y)
    ->  (   Y =:= 0 -> Res = val(0)
        ;   int_is(R, Expr), Res = val(R)
        )
    ;   Y #= 0, Res = val(0)
    ;   Y #\= 0, int_is(R, Expr), Res = val(R)
    ).

% Signed division is total too, as Fil-C defines it since deluge: a zero
% divisor gives 0 (quotient and remainder), and MIN / -1 wraps to MIN
% with remainder 0, which the general rule gives, since -MIN wraps to
% MIN at the class width. Known operands take the fast path; otherwise
% the two cases are disjoint constraints.
signed_division(K, X, Y, Fn, Res) :-
    signed(K, X, SX),
    signed(K, Y, SY),
    (   integer(SX), integer(SY)
    ->  (   SY =:= 0 -> Res = val(0)
        ;   modulus(K, M),
            division(Fn, SX, SY, Q),
            R is Q mod M,
            Res = val(R)
        )
    ;   SY #= 0, Res = val(0)
    ;   SY #\= 0,
        modulus(K, M),
        division(Fn, SX, SY, Q),
        R #= Q mod M,
        Res = val(R)
    ).

division(//, X, Y, Q) :- int_is(Q, X // Y).
division(rem, X, Y, Q) :- int_is(Q, X rem Y).

% The shift count is taken modulo the class width.
shift_factor(K, Y, P) :-
    class_bits(K, Bits),
    int_is(C, Y mod Bits),
    int_is(P, 2 ^ C).

% cond_bit(+Cond, +K, ?X, ?Y, ?B): B is 1 when X Cond Y holds at class
% K, else 0.
cond_bit(eq, _, X, Y, B) :- reify(X =:= Y, B).
cond_bit(ne, _, X, Y, B) :- reify(X =\= Y, B).
cond_bit(ult, _, X, Y, B) :- reify(X < Y, B).
cond_bit(ule, _, X, Y, B) :- reify(X =< Y, B).
cond_bit(ugt, _, X, Y, B) :- reify(X > Y, B).
cond_bit(uge, _, X, Y, B) :- reify(X >= Y, B).
cond_bit(slt, K, X, Y, B) :-
    signed_pair(K, X, Y, SX, SY),
    reify(SX < SY, B).
cond_bit(sle, K, X, Y, B) :-
    signed_pair(K, X, Y, SX, SY),
    reify(SX =< SY, B).
cond_bit(sgt, K, X, Y, B) :-
    signed_pair(K, X, Y, SX, SY),
    reify(SX > SY, B).
cond_bit(sge, K, X, Y, B) :-
    signed_pair(K, X, Y, SX, SY),
    reify(SX >= SY, B).

signed_pair(K, X, Y, SX, SY) :-
    signed(K, X, SX),
    signed(K, Y, SY).

% signed(+K, ?U, ?S): S is the two's-complement reading of U at class K.
signed(K, U, S) :-
    modulus(K, M),
    half_modulus(K, H),
    sign_extension(M, H, U, S).

% sign_extension(+M, +H, ?U, ?S): S is the two's-complement reading of
% the low bits of U, for a field of modulus M with sign threshold H. The
% first clause is the fast path for a known U; the cut commits to it, and
% the second clause states the same relation with constraints.
sign_extension(M, H, U, S) :-
    integer(U),
    !,
    L is U mod M,
    (   L >= H -> S is L - M ; S = L ).
sign_extension(M, H, U, S) :-
    L #= U mod M,
    Neg in 0..1,
    Neg #<==> (L #>= H),
    S #= L - Neg * M.

% extension(+T, ?X, ?S): S is the low bits of X that T names, sign- or
% zero-extended.
extension(sb, X, S) :- sign_extension(256, 128, X, S).
extension(ub, X, S) :- int_is(S, X mod 256).
extension(sh, X, S) :- sign_extension(65536, 32768, X, S).
extension(uh, X, S) :- int_is(S, X mod 65536).
extension(sw, X, S) :- sign_extension(4294967296, 2147483648, X, S).
extension(uw, X, S) :- int_is(S, X mod 4294967296).

%% Memory: mem(Bytes, Regions, Next, Aux)
%
% Each region(Base, End, Kind, Life) is shared by every capability with
% that Base. Only free changes a Fil-C object's bounds, monotonically
% to empty. Freed regions remain so zero-sized live objects and double
% frees are distinguishable. No reclamation or address reuse is modeled.
%
% Aux maps an aligned address to a capability or a boxed address and
% capability. An integer store leaves this entry alone.

% free_res(+P, +Mem0, -Res, -Mem): the pinned runtime's free_with_checks,
% object_for_deallocate and free_impl, for objects this interpreter owns.
% ext(_) has a placeholder address, not a known zero; it stays unsupported.
% Public run/5 also accepts integer p arguments: these have no capability.
free_res(A, Mem0, Res, Mem) :-
    integer(A), !,
    cap_free_res(none, A, Mem0, Res, Mem).
free_res(ptr(A, Cap), Mem0, Res, Mem) :-
    must_be(integer, A), must_be(callable, Cap),
    cap_free_res(Cap, A, Mem0, Res, Mem).

cap_free_res(ext(N), _, _, _, _) :-
    format(atom(Msg), 'cannot interpret free of external ~w', [N]),
    throw(nanofil_error(Msg)).
cap_free_res(none, A, Mem, Res, Mem) :-
    ( A =:= 0 -> Res = ok ; Res = trap(invalid_free) ).
cap_free_res(fn(_), A, Mem, Res, Mem) :-
    ( A =:= 0 -> Res = ok ; Res = trap(invalid_free) ).
cap_free_res(obj(Base), A, Mem0, Res, Mem) :-
    object_free_res(Base, A, Mem0, Res, Mem).
cap_free_res(ro(Base), A, Mem0, Res, Mem) :-
    object_free_res(Base, A, Mem0, Res, Mem).

% Null is a no-op even with an object's lower. Otherwise kind/address
% validation precedes the FREE test, as object_for_deallocate precedes
% free_impl. READONLY alone does not prevent deallocation of a heap object.
object_free_res(Base, A, mem(Bytes, Rs0, Next, Aux), Res,
                mem(Bytes, Rs, Next, Aux)) :-
    (   A =:= 0 -> Res = ok, Rs = Rs0
    ;   object_region(Base, Rs0, region(Base, End, Kind, Life)),
        (   Kind \== heap -> Res = trap(invalid_free), Rs = Rs0
        ;   A =\= Base -> Res = trap(invalid_free), Rs = Rs0
        ;   Life == freed -> Res = trap(double_free), Rs = Rs0
        ;   select(region(Base, End, Kind, Life), Rs0, Rest),
            Rs = [region(Base, Base, heap, freed)|Rest], Res = ok
        )
    ).

% object_region(+Base, +Rs, -Region): capabilities refer to registered
% identities. An injected unknown base is outside the interpreter domain,
% not authority for the live object that happens to contain its address.
object_region(Base, Rs, Region) :-
    must_be(integer, Base),
    (   memberchk(region(Base, End, Kind, Life), Rs)
    ->  Region = region(Base, End, Kind, Life)
    ;   throw(nanofil_error('capability names an unregistered object'))
    ).

%! load_res(+Mode, +Mem0, +A, +Size, -Res, -Mem) is det.
%
%  Res is val(U), U the little-endian value of the Size bytes at A, or
%  ub(...). In plain mode an access outside every live region is
%  undefined. In filc mode the access was checked against its capability
%  already. Mem is Mem0 with any unwritten byte read now made a fresh
%  variable (plain mode).
load_res(Mode, mem(Bytes0, Rs, Next, Aux), A, Size, Res,
         mem(Bytes, Rs, Next, Aux)) :-
    must_be(integer, A),
    (   ( Mode == filc ; in_live_region(Rs, A, Size) )
    ->  length(Read, Size),
        bytes_at(Read, Mode, A, Bytes0, Bytes),
        le_value(Read, U),
        Res = val(U)
    ;   Bytes = Bytes0,
        Res = ub(out_of_bounds(A, Size))
    ).

%! store_res(+Mode, +Width, +Mem0, +Addr, +X, -Res, -Mem) is det.
%
%  Mem is Mem0 with X written at Addr as Width, when Res is ok.
store_res(plain, Width, mem(Bytes0, Rs, Next, Aux), A, X, Res,
          mem(Bytes, Rs, Next, Aux)) :-
    width_bytes(Width, Size),
    must_be(integer, A),
    (   in_live_region(Rs, A, Size)
    ->  le_bytes(Size, X, Written),
        written_bytes(Written, A, Bytes0, Bytes),
        Res = ok
    ;   Bytes = Bytes0,
        Res = ub(out_of_bounds(A, Size))
    ).
store_res(filc, Width, Mem0, ptr(A, Cap), X, Res, Mem) :-
    width_bytes(Width, Size),
    width_word(Width, X, V, Align, Stored),
    access_res(Mem0, A, Cap, Size, write, Align, Res),
    access_store(Res, Mem0, A, Size, V, Stored, Mem).

% width_word(+Width, ?X, ?V, -Align, -Stored): a Fil-C store of Width
% writes the integer V of the value X, needs alignment Align, and Stored
% is cap(C) for the capability C of a store(p, ...), or none.
width_word(b, V, V, 1, none).
width_word(h, V, V, 1, none).
width_word(w, V, V, 1, none).
width_word(l, V, V, 1, none).
width_word(s, V, V, 1, none).
width_word(d, V, V, 1, none).
width_word(x, V, V, 8, none).
width_word(p, ptr(V, C), V, 8, cap(C)).

%! access_store(+Res, +Mem0, +A, +Size, +V, +Stored, -Mem) is det.
%
%  Mem is Mem0 after a checked store with result Res.
access_store(ok, mem(Bytes0, Rs, Next, Aux0), A, Size, V, Stored,
             mem(Bytes, Rs, Next, Aux)) :-
    le_bytes(Size, V, Written),
    written_bytes(Written, A, Bytes0, Bytes),
    stored_aux(Stored, A, Aux0, Aux).
access_store(trap(_), Mem, _, _, _, _, Mem).

stored_aux(none, _, Aux, Aux).
stored_aux(cap(C), A, Aux0, Aux) :- put_assoc(A, Aux0, C, Aux).

%! access_res(+Mem, +A, +Cap, +Size, +Kind, +Align, -Res) is det.
%
%  Fil-C's access check, Res ok or trap(Why). Cap is none, obj(Base)
%  for a writable object, ro(Base) for read-only data, fn(F) for a
%  function object (zero size, so every access fails the bounds check)
%  or ext(Name) for a symbol defined outside the module, which the
%  interpreter cannot follow. Cap must be known: an unknown capability
%  (an unknown p argument) raises an instantiation error, as an unknown
%  address does. An unregistered Base is outside the interpreter's
%  domain. The trap reasons and their order are those of the backend's
%  access check, so a check and the raw access it covers agree.
access_res(mem(_, Rs, _, _), A, Cap, Size, Kind, Align, Res) :-
    must_be(integer, A),
    must_be(callable, Cap),
    cap_access_res(Cap, Rs, A, Size, Kind, Align, Res).

cap_access_res(none, _, _, _, _, _, trap(null_capability)).
cap_access_res(fn(_), _, _, _, _, _, trap(out_of_bounds)).
cap_access_res(ext(N), _, _, _, _, _, _) :-
    format(atom(Msg), 'cannot interpret an access to external ~w', [N]),
    throw(nanofil_error(Msg)).
cap_access_res(obj(Base), Rs, A, Size, _, Align, Res) :-
    object_region(Base, Rs, region(Base, End, _, _)),
    (   A >= Base, A + Size =< End
    ->  aligned_res(A, Align, Res)
    ;   Res = trap(out_of_bounds)
    ).
cap_access_res(ro(Base), Rs, A, Size, Kind, Align, Res) :-
    object_region(Base, Rs, region(Base, End, _, _)),
    (   A >= Base, A + Size =< End
    ->  readonly_access_res(Kind, A, Align, Res)
    ;   Res = trap(out_of_bounds)
    ).

readonly_access_res(read, A, Align, Res) :- aligned_res(A, Align, Res).
readonly_access_res(write, _, _, trap(readonly)).

aligned_res(A, Align, Res) :-
    (   A mod Align =:= 0 -> Res = ok ; Res = trap(misaligned) ).

% in_live_region(+Rs, +A, +Size): the access [A, A+Size) lies inside one
% live region. A and the regions are integers here, so the if-then-else
% in the callers is sound. The cut commits to the first such region.
in_live_region(Rs, A, Size) :-
    member(region(Base, End, _, live), Rs),
    A >= Base,
    A + Size =< End,
    !.

% bytes_at(?Xs, +Mode, +A, +Bytes0, -Bytes): Xs are the bytes at A,
% A+1, ... in Bytes0; Bytes is Bytes0 with each unwritten byte among
% them bound. An unwritten byte is unknown in plain mode and zero in filc
% mode, since Fil-C allocations are zeroed.
bytes_at([], _, _, Bytes, Bytes).
bytes_at([X|Xs], Mode, A, Bytes0, Bytes) :-
    (   get_assoc(A, Bytes0, X) -> Bytes1 = Bytes0
    ;   unwritten_byte(Mode, A, X, Bytes0, Bytes1)
    ),
    A1 is A + 1,
    bytes_at(Xs, Mode, A1, Bytes1, Bytes).

unwritten_byte(filc, _, 0, Bytes, Bytes).
unwritten_byte(plain, A, X, Bytes0, Bytes) :-
    X in 0..255,
    put_assoc(A, Bytes0, X, Bytes).

% written_bytes(+Xs, +A, +Bytes0, -Bytes): Bytes is Bytes0 with the bytes
% Xs at A, A+1, ...
written_bytes([], _, Bytes, Bytes).
written_bytes([X|Xs], A, Bytes0, Bytes) :-
    put_assoc(A, Bytes0, X, Bytes1),
    A1 is A + 1,
    written_bytes(Xs, A1, Bytes1, Bytes).

% le_value(+Bytes, ?U) and le_bytes(+N, ?X, -Bytes): U is the
% little-endian value of Bytes; Bytes are the N low bytes of X.
le_value([], 0).
le_value([X|Xs], U) :- le_value(Xs, U1), int_is(U, X + 256 * U1).

le_bytes(N, X, Bs) :-
    length(Bs, N),
    low_bytes(Bs, X).

% low_bytes(?Bs, ?X): Bs are the length(Bs) low bytes of X.
low_bytes([], _).
low_bytes([B|Bs], X) :-
    int_is(B, X mod 256),
    int_is(X1, X // 256),
    low_bytes(Bs, X1).

% alloc_res(+Mode, +Mem0, +Align, +Size, -Res, -Mem): the heap
% allocation `alloc(Align)` of Size bytes. Fil-C refuses an object of
% more than max_allocation_size/1 bytes before it allocates anything
% (filc_prepare_allocate_object/1: "attempt to allocate object that is
% too big"), and one its address space cannot hold ("out of memory");
% both are safety errors.
alloc_res(Mode, Mem0, Align, Size, Res, Mem) :-
    must_be(integer, Size),
    (   Mode == filc, max_allocation_size(Max), Size > Max
    ->  Res = trap(too_big), Mem = Mem0
    ;   alloc_base(Mode, Mem0, Align, Size, Base, Mem1)
    ->  alloc_pointer(Mode, Base, P), Res = val(P), Mem = Mem1
    ;   Res = trap(out_of_memory), Mem = Mem0
    ).

% max_allocation_size(-Max): FILC_MAX_ALLOCATION_SIZE, PAS_MAX_ADDRESS,
% 2^48 - 1.
max_allocation_size(281474976710655).

% alloc_base(+Mode, +Mem0, +Align, +Size, -Base, -Mem) is semidet: Base
% is a new region of Size bytes in Mem. Allocations are aligned (Fil-C's
% to at least 16, as filc_allocate_with_alignment aligns them),
% with Fil-C bounds rounded to 16 as prepare_allocate_object does (zero
% stays zero). A 16-byte gap separates distinct, never-reused identities.
% Fails when Next would pass the end of the address space
% (address_space/2): the runtime is out of memory.
alloc_base(Mode, mem(Bytes, Rs, Next0, Aux), Align0, Size, Base,
           mem(Bytes, [region(Base, End, Kind, live)|Rs], Next, Aux)) :-
    must_be(integer, Size),
    alloc_align(Mode, Align0, Align),
    alloc_extent(Mode, Size, Extent, Kind),
    Base is (Next0 + Align - 1) // Align * Align,
    End is Base + Extent,
    allocation_stride(Mode, Size, Extent, Stride),
    Next is Base + Stride + 16,
    address_space(Mode, Next).

% address_space(+Mode, +Next): Next is within the address space. Fil-C's
% objects lie below 2^48, libpas's address space (PAS_ADDRESS_BITS), so
% an address never wraps inside one, and two addresses of one object are
% less than 2^63 apart (the Rocq model's objects_fit). Plain mode sets no
% limit.
address_space(plain, _).
address_space(filc, Next) :- Next =< 281474976710656.
address_space(local, Next) :- Next =< 281474976710656.

alloc_extent(plain, Size, Size, stack).
alloc_extent(filc, Size, Extent, heap) :- Extent is (Size + 15) // 16 * 16.
alloc_extent(local, Size, Size, stack).

allocation_stride(plain, _, Extent, Extent).
allocation_stride(filc, _, Extent, Extent).
allocation_stride(local, Size, _, Stride) :- Stride is (Size + 15) // 16 * 16.

alloc_align(plain, Align, Align).
alloc_align(filc, Align0, Align) :- Align is max(Align0, 16).
alloc_align(local, _, 16).

stack_base(4294967296).
data_base(65536).

/* initial_memory(+Mode, +M, -Globals, -Mem): Mem holds every data
   definition, each in its own region, with its bytes. Globals maps a
   name to its address, or in filc mode to a pointer value: data objects
   are aligned to 16 or their stricter Align with their size rounded up
   to 8, as Fil-C's are, and
   each function gets an address and a fn capability. */
initial_memory(plain, module(Items), Globals, mem(Bytes, Rs, Stack, Aux)) :-
    empty_assoc(Aux),
    data_base(DataBase),
    empty_assoc(Globals0),
    foldl(plain_layout, Items, DataBase-Globals0-[], _-Globals-Rs),
    empty_assoc(Bytes0),
    foldl(plain_contents(Globals), Items, Bytes0, Bytes),
    stack_base(Stack).
initial_memory(filc, module(Items), Globals, mem(Bytes, Rs, Stack, Aux)) :-
    data_base(DataBase),
    empty_assoc(Globals0),
    foldl(filc_layout, Items, DataBase-Globals0-[], _-Globals1-Rs),
    foldl(alias_global, Items, Globals1, Globals),
    empty_assoc(Bytes0),
    empty_assoc(Aux0),
    foldl(filc_contents(Globals), Items, Bytes0-Aux0, Bytes-Aux),
    stack_base(Stack).

% plain_layout(+Item, +A0-Globals0-Rs0, -A-Globals-Rs): Globals and Rs
% add to Globals0 and Rs0 the address and region of Item placed at the
% next address from A0 that its alignment allows; a function takes no
% space.
plain_layout(data(Name, _, Align, DataItems), A0-Globals0-Rs0,
             A-Globals-[region(Base, End, global, live)|Rs0]) :-
    Base is (A0 + Align - 1) // Align * Align,
    foldl(item_size, DataItems, 0, Size),
    End is Base + Size,
    put_assoc(Name, Globals0, Base, Globals),
    A is End + 16.
plain_layout(func(_, _, _, _, _), State, State).

% plain_contents(+Globals, +Item, +Bytes0, -Bytes), filc_contents/4:
% Bytes (and in filc mode Aux) add the bytes (and capabilities) of Item.
plain_contents(Globals, data(Name, _, _, Items), Bytes0, Bytes) :-
    get_assoc(Name, Globals, A),
    maplist(item_bytes(Globals), Items, ItemBytes),
    append(ItemBytes, DataBytes),
    written_bytes(DataBytes, A, Bytes0, Bytes).
plain_contents(_, func(_, _, _, _, _), Bytes, Bytes).

% filc_layout(+Item, +A0-Globals0-Rs0, -A-Globals-Rs): place Item at
% the next address from A0 aligned to 16 or, if stricter, its Align.
% A weak declaration (extern(weak)) takes no space: its symbol stays
% undefined, a null pointer (undefined_symbol/3).
filc_layout(data(_, extern(weak), _, []), State, State) :- !.
filc_layout(data(Name, Linkage, Align0, Items), A0-Globals0-Rs0,
            A-Globals-[region(Base, End, global, live)|Rs0]) :-
    Align is max(Align0, 16),
    Base is (A0 + Align - 1) // Align * Align,
    foldl(item_size, Items, 0, Size),
    End is Base + (Size + 7) // 8 * 8,
    data_cap(Linkage, Base, Cap),
    put_assoc(Name, Globals0, ptr(Base, Cap), Globals),
    A is End + 16.
filc_layout(alias(_, _, _), State, State).
filc_layout(func(Name, _, _, _, _), A0-Globals0-Rs, A-Globals-Rs) :-
    Base is (A0 + 15) // 16 * 16,
    put_assoc(Name, Globals0, ptr(Base, fn(Name)), Globals),
    A is Base + 16.

% data_cap(+Linkage, +Base, -Cap): the capability of data at Base.
data_cap(export, Base, obj(Base)).
data_cap(local, Base, obj(Base)).
data_cap(weak, Base, obj(Base)).        % no other definition here
data_cap(ro(_), Base, ro(Base)).
data_cap(tls(_), Base, obj(Base)).      % one thread: one instance
data_cap(init(_, _), Base, ro(Base)).   % a table entry, never run here

filc_contents(_, data(_, extern(weak), _, []), State, State) :- !.
filc_contents(Globals, data(Name, _, _, Items), Bytes0-Aux0, Bytes-Aux) :-
    get_assoc(Name, Globals, ptr(Base, _)),
    foldl(filc_item_contents(Globals), Items, Base-Bytes0-Aux0, _-Bytes-Aux).
filc_contents(_, func(_, _, _, _, _), State, State).
filc_contents(_, alias(_, _, _), State, State).

% alias_global(+Item, +Globals0, -Globals): an alias's address is its
% target's, the same pointer.
alias_global(alias(Name, _, Target), Globals0, Globals) :- !,
    get_assoc(Target, Globals0, P), put_assoc(Name, Globals0, P, Globals).
alias_global(_, Globals, Globals).

% filc_item_contents(+Globals, +Item, +At0-Bytes0-Aux0, -At-Bytes-Aux):
% Item written at At0; At is the address after it. Data items are IR
% terms (ir.pl); the cut commits to the pointer item before the clause
% for every other item.
filc_item_contents(Globals, item(p, sym(S, Off)), At-Bytes0-Aux0,
                   At1-Bytes-Aux) :- !,
    (   At mod 8 =:= 0 -> true
    ;   throw(nanofil_error('pointer data item is not 8-aligned'))
    ),
    (   get_assoc(S, Globals, ptr(SymAddr, Cap)) -> true
    ;   SymAddr = 0, Cap = ext(S)
    ),
    U is (SymAddr + Off) mod 18446744073709551616,
    le_bytes(8, U, Written),
    written_bytes(Written, At, Bytes0, Bytes),
    put_assoc(At, Aux0, Cap, Aux),
    At1 is At + 8.
filc_item_contents(Globals, Item, At-Bytes0-Aux, At1-Bytes-Aux) :-
    item_bytes(Globals, Item, Written),
    written_bytes(Written, At, Bytes0, Bytes),
    length(Written, N),
    At1 is At + N.

% item_size(+Item, +Size0, -Size): Size is Size0 plus Item's size. The
% cut commits to a string before the clause for any other item of width
% b (a constant).
item_size(zero(N), Size0, Size) :- Size is Size0 + N.
item_size(item(b, str(Cs)), Size0, Size) :- !,
    length(Cs, N),
    Size is Size0 + N.
item_size(item(W, _), Size0, Size) :-
    width_bytes(W, N),
    Size is Size0 + N.

% item_bytes(+Globals, +Item, -Bs): Bs are the bytes of the data Item,
% one per character of a string. The cut commits to a string, as in
% item_size/3.
item_bytes(_, zero(N), Bs) :- length(Bs, N), maplist(=(0), Bs).
item_bytes(_, item(b, str(Cs)), Bs) :- !, maplist(char_code, Cs, Bs).
item_bytes(_, item(W, const(N)), Bs) :-
    width_bytes(W, Size),
    Bits is Size * 8,
    U is N mod (1 << Bits),
    le_bytes(Size, U, Bs).
item_bytes(Globals, item(l, sym(S, Off)), Bs) :-
    get_assoc(S, Globals, A),
    U is A + Off,
    le_bytes(8, U, Bs).

%% Printing

%! outcome_text(+Outcome, -Text) is det.
%
%  Text is the atom that prints Outcome: its integer return value, or
%  just the kind of a pointer, unknown or tuple result. A returned value
%  is an integer, an unknown (a variable, possibly constrained) or
%  ptr(Addr, Cap): a defaulty term, so ret_text/2 tests it.

outcome_text(ret(V), T) :- ret_text(V, T).
outcome_text(rets(_), 'ret tuple').
outcome_text(ret, ret).
outcome_text(data(Xs), T) :- length(Xs, N), format(atom(T), 'ret data ~w words', [N]).
outcome_text(unreachable, unreachable).
outcome_text(ub(Why), T) :- format(atom(T), 'ub ~w', [Why]).
outcome_text(trap(Why), T) :- format(atom(T), 'trap ~w', [Why]).
outcome_text(unchecked(Why), T) :- format(atom(T), 'unchecked ~w', [Why]).
outcome_text(out_of_fuel, out_of_fuel).
outcome_text(unknown(asm(M, Xs)), T) :- format(atom(T), 'unknown asm ~w ~w', [M, Xs]).

ret_text(V, T) :-
    (   integer(V) -> format(atom(T), 'ret ~w', [V])
    ;   var(V) -> T = 'ret unknown'
    ;   V = ptr(_, _) -> T = 'ret pointer'
    ;   T = 'ret unknown'
    ).
