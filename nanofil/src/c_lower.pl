/*  Lowering from C to IR (milestone 4b), in the style of cproc: it turns
    the parsed translation unit into an IR module for the Fil-C backend.

    Every local variable and parameter lives in an alloc'd object, and
    the allocs are hoisted into the entry block; with -O, promote turns
    them into temporaries. Pointers are class `p`, so the output is a
    Fil-C module.

    Expressions are lowered from c_types' typed trees (elaborate/3). The
    tree says what each expression is and what its operands are
    converted to, and the elaborator has checked C's constraints, so
    lowering only translates: lower//3 for values, place//3 for objects
    and functions.

    A narrow integer (char, short, bool) is always held sign- or
    zero-extended to 32 bits in a `w`, so conversions only extend when
    the source type has values the target cannot represent.

    ## Values

    | Value | Is |
    |---|---|
    | `v(Value, Type)` | an rvalue: Value is an IR value, Type a C type |
    | `lv(Addr, Type)` | an object at Addr, a `p` value: an lvalue, or a member of a struct rvalue |
    | `fd(Callee, Type)` | a function designator; Callee is an IR value, `global(Symbol)` for a named function |

    ## State

    The lowering nonterminals describe a one-element list holding the
    state, accessed through the semicontext nonterminals state//1 and
    state//2 and called with phrase/3 at the entry points. The state is
    `st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)`:

    | Field | Is |
    |---|---|
    | Env | the c_types environment `e(Ords, Tags, Defs, Next)` |
    | Cur | `cur(Label, Phis)`, the open block, or `none` after a jump; dead code then opens an unreachable block |
    | Insts, Blocks | reversed instructions and blocks, temporarily paired with origin IDs |
    | Allocs | `build(RevAllocs, ActiveOrigins, OriginCounter, RevRecords, index(Bindings, Hints, ActiveLoc))`; independent of executable names |
    | N | the counter for fresh temporaries and labels |
    | Labels | an assoc from C goto labels to IR labels |
    | Cases | the enclosing switch's `case(Value, Label)`, `range(Lo, Hi, Label)` (a GNU case range of 4096 values or more) and `default(Label)` |

    The context argument Ctx is
    `ctx(Function, ReturnType, Break, Continue, Loc)`, where Break and
    Continue are `some(Label)`, or `none` outside a loop or switch.

    ## The environment

    Besides what c_types keeps there, the environment's Defs hold:

    - `gdef(Symbol)`: a global definition;
    - `lit(Symbol)`: a string literal;
    - `func_name(Function)`: the symbol of that function's `__func__`;
    - `deferred(Symbol)`: a static inline function, lowered only if
      something refers to it;
    - `inline_copy(Symbol)`, `inline_copy_of(Local)`: the local function
      that direct calls of Symbol use: an always_inline inline-only
      definition's copy, or a fortify overload (overload_wrapper/5).

    Next numbers string and compound literals as well as struct ids.

    ## Variable names

    | Name | Is |
    |---|---|
    | State0, State | `st/8` terms |
    | Env0 ... Env | the environment |
    | Ctx | the context |
    | Loc | a source location |
    | R | a `v`, `lv` or `fd` value term; Value0 is one before conversion |
    | V | an IR value |
    | L-prefixed names | IR labels |
    | Ebs | eightbytes, `eb(Offset, Bytes, Class)` |
    | S0 ... S | `s(Env, Chunks, End)` in the static initializer predicates |
*/
:- module(c_lower, [c_module/2, c_module/3, c_module/4, c_toplevel_asm/2]).

:- use_module(library(lists)).
:- use_module(library(assoc)).
:- use_module(library(ordsets)).
:- use_module(library(pairs)).
:- use_module(library(dcgs)).
:- use_module(c_types).
:- use_module(ir, [op_kind/2, narrow_type/3, width_bytes/2, variadic_func/1, asm_fixed_regs/3, call_result_ok/4]).
:- use_module(c_parse, [compound_assignment/2]).
:- use_module(c_lex, [ident_start/1, ident_char/1, decimal/1]).
:- use_module(cfg, [inst_def/2]).
:- use_module(launder, [launder_module/2]).

%! c_module(+Items, -Module)
%
%  Module is the IR module of the top-level Items from c_parse:
%  module(Funcs) with the functions followed by the data of every
%  global and string literal. Throws a semantic error for C that
%  nanofil cannot lower.
c_module(Items, Module) :- c_module(Items, Module, _).

%! c_module(+Items, -Module, -Attributes)
%
%  As c_module/2; Attributes lists Sym-A for each function Sym of
%  Module whose definition has the attribute A, always_inline or
%  noinline. Only -O's inlining reads them (main.pl, inline.pl): the IR
%  has no field for them, so they are not in Module.
c_module(Items, Module, Attributes) :- c_module(Items, Module, Attributes, _).

%! c_module(+Items, -Module, -Attributes, -Env)
%
%  As c_module/3; Env is the completed type environment used by cc-layouts.
c_module(Items00, module(Funcs), Attributes, Env) :-
    empty_env(Env0),
    builtin_declarations(Builtins),
    append(Builtins, Items00, ItemsB),
    maplist(weakref_item(ItemsB), ItemsB, Items0),
    weak_aliases(Items0, Items, Aliases),
    findall(Name, external_inline_declaration(Items, Name), Names0),
    sort(Names0, ExternalNames),
    foldl(top_item(ExternalNames), Items, Funcss, Env0, Env1),
    foldl(weak_alias_item, Aliases, AliasItems, Env1, Env),
    append(Funcss, Funcs0a), append(Funcs0a, AliasItems, Funcs0),
    with_used_inlines(Funcs0, Env, Funcs1),
    weak_symbols(Items0, Env, Weak),
    weak_linkage(Weak, Funcs1, Funcs2),
    alias_kinds(Funcs2, Funcs3),
    filc_directives(Items00, Directives),
    module_asm_symbols(Directives, Funcs3, Funcs4, Final),
    unprototyped_calls(Funcs4, Funcs5),
    launder_module(Funcs5, Funcs6),
    variadic_declarations(Env, Final, Funcs6, Decls),
    append(Funcs6, Decls, Funcs),
    env_defs(Env, Defs),
    findall(S-always_inline, ( gen_assoc(inline_attribute(S0), Defs, always_inline),
                               final_symbol(Final, S0, S),
                               memberchk(func(S, _, _, _, _), Funcs) ), Always),
    findall(S-noinline, ( noinline_name(Items0, N), lookup_ordinary(Env, N, fn(_, S0, _)),
                          final_symbol(Final, S0, S),
                          memberchk(func(S, _, _, _, _), Funcs) ), Never0),
    sort(Never0, Never),
    append(Never, Always, Attributes).

% A fixed function can also take the argument snapshot. Use the C
% prototype and the final assembler name to identify variadic calls.
variadic_declarations(e(Ords, _, _, _), Final, Items, Decls) :-
    findall(S, ( gen_assoc(_, Ords, fn(func(_, _, variadic), S0, _)),
                 final_symbol(Final, S0, S) ), Names),
    findall(data(F, extern(variadic), 1, []),
            ( member(func(_, _, _, _, Bs), Items), member(block(_, _, Is, _), Bs),
              member(call(_, global(F), _), Is), memberchk(F, Names) ), Raw),
    sort(Raw, Decls).

/* unprototyped_calls(+Items0, -Items): a direct call made without a
   prototype in scope (callee unproto(S), from lower_node//3's call)
   whose arguments do not match the parameters of the function the
   module defines (C11 6.5.2.2p6: gmp's
   configure calls `void g(){}` with six arguments), calls through the
   function's address instead, as filcc -O0 does: every argument is
   passed, and the callee reads the parameters it declares, trapping on
   one that was not passed. Any other such call, which ir.pl's validator
   accepts (matching, or past a variadic definition's parameters), is a
   direct call. An alias can have a different prototype from its target.
   After module assembly has named all aliases, use the same address
   call for a mismatch, taking the address of the alias itself. */
unprototyped_calls(Items0, Items) :-
    findall(S-sig(Ks,V,R), ( member(F, Items0), F = func(S, _, R, Ps, _),
                        findall(K, member(param(K, _), Ps), Ks),
                        ( variadic_func(F) -> V = variadic ; V = fixed ) ), Pairs),
    list_to_assoc(Pairs, Functions),
    foldl(alias_signature(Functions), Items0, Functions, Defs),
    maplist(unprototyped_item(Defs), Items0, Items).

alias_signature(Functions, alias(S, _, T), Defs0, Defs) :-
    get_assoc(T, Functions, Sig), !, put_assoc(S, Defs0, alias(Sig), Defs).
alias_signature(_, _, Defs, Defs).

unprototyped_item(Defs, func(S, L, R, Ps, Bs0), func(S, L, R, Ps, Bs)) :- !,
    foldl(unprototyped_block(Defs), Bs0, Bs, 0, _).
unprototyped_item(_, Item, Item).

unprototyped_block(Defs, block(L, Phis, Insts0, J), block(L, Phis, Insts, J), N0, N) :-
    foldl(unprototyped_inst(Defs), Insts0, Insts1, N0, N),
    append(Insts1, Insts).

unprototyped_inst(Defs, call(Res, Callee, Args), Insts, N0, N) :-
    ( Callee = unproto(S) ; Callee = global(S) ),
    get_assoc(S, Defs, Entry),
    ( Entry = alias(sig(Ks,V,R)) -> true ; Callee = unproto(S), Entry = sig(Ks,V,R) ),
    findall(K, member(arg(K, _), Args), Ks1),
    \+ ( ( Ks1 == Ks ; V == variadic, append(Ks, _, Ks1) ),
         ( Entry = alias(_) -> catch(call_result_ok(S, S, Res, R), nanofil_error(_), fail) ; true ) ), !,
    N is N0 + 1,
    format(atom(T), 'unproto~w', [N0]),
    Insts = [let(tmp(T), p, copy, [global(S)]), call(Res, tmp(T), Args)].
unprototyped_inst(_, call(Res, unproto(S), Args), [call(Res, global(S), Args)], N, N) :- !.
unprototyped_inst(_, Inst, [Inst], N, N).

%! c_toplevel_asm(+Items, -Lines)
%
%  Lines are the assembly lines for the top-level asm among Items, as
%  clang's Fil-C compiles module asm (FilPizlonator.cpp,
%  compileModuleAsm): blank lines vanish, and `.symver L, V` becomes
%  `.symver pizlonated_L, pizlonated_V`, versioning the symbol of L's
%  getter, as filcc's objects do (docs/abi-findings.md, *Top-level
%  asm*), and `.filc_globl N` becomes `.globl pizlonated_N`. The other
%  Fil-C directives (.filc_rename, .filc_alias, .filc_weak_alias and
%  .filc_weak) change the module's symbols instead and leave no line
%  (module_asm_symbols/4). filcc crashes on any other text; nanofil
%  refuses it, and .filc_unsafe_export and an alias at an offset other
%  than 0 too.
c_toplevel_asm(Items, Lines) :-
    module_asm_lines(Items, Pairs),
    maplist(module_asm_line, Pairs, Liness),
    append(Liness, Lines).

module_asm_lines(Items, Pairs) :-
    findall(Loc-L,
            ( member(toplevel_asm(Loc, Template), Items),
              split_at(Template, [0'\n], Ls),
              member(L, Ls) ),
            Pairs).

module_asm_line(Loc-L, Lines) :-
    module_asm_directive(Loc-L, D),
    (   D = symver(LA, VA)
    ->  format(atom(Line), '.symver pizlonated_~w, pizlonated_~w', [LA, VA]),
        Lines = [Line]
    ;   D = globl(N)
    ->  format(atom(Line), '.globl pizlonated_~w', [N]),
        Lines = [Line]
    ;   Lines = []
    ).

% module_asm_directive(+Loc-Line, -D): D is the directive of one line of
% top-level asm, as FilPizlonator's MATokenizer reads it: none for a
% blank line, symver(L, V), globl(N), weak(N), rename(Old, New), or
% alias(Old, New, export) and alias(Old, New, weak) for .filc_alias and
% .filc_weak_alias.
module_asm_directive(Loc-L, D) :-
    atom_codes(A, L), atom_chars(A, Cs),
    (   phrase((ma_blank, ma_end), Cs) -> D = none
    ;   phrase(ma_directive(D0), Cs) -> D = D0
    ;   phrase((ma_blank, ".filc_", ma_id(_), ma_blank, ma_id(_), ma_blank, "+", ma_rest), Cs)
    ->  sema_error(Loc, 'top-level asm "~w": an alias at an offset is not supported', [A])
    ;   sema_error(Loc, 'top-level asm "~w" is not supported; only .symver and .filc_rename, .filc_alias, .filc_weak_alias, .filc_weak and .filc_globl are', [A])
    ).

ma_directive(D) -->
    ma_blank, ".", ma_id(Word), ma_white, ma_blank, ma_id(A), ma_blank, ma_zero_offset,
    (   ",", ma_blank, ma_id(B), ma_blank, ma_end,
        { atom_chars(W, Word), atom_chars(AA, A), atom_chars(BA, B),
          ma_pair(W, AA, BA, D) }
    ;   ma_end, { atom_chars(W, Word), atom_chars(AA, A), ma_single(W, AA, D) }
    ).

ma_pair(symver, L, V, symver(L, V)).
ma_pair(filc_symver, L, V, symver(L, V)).
ma_pair(filc_rename, Old, New, rename(Old, New)).
ma_pair(filc_alias, Old, New, alias(Old, New, export)).
ma_pair(filc_weak_alias, Old, New, alias(Old, New, weak)).

ma_single(filc_weak, N, weak(N)).
ma_single(filc_globl, N, globl(N)).

% An offset of zero, `+ 0`, which glibc's vtables.c gives its
% declare_object_symbol_alias aliases, is the same symbol as none. The
% IR's aliases have no offset, so any other is refused.
ma_zero_offset --> "+", !, ma_blank, ma_zeros, ma_blank.
ma_zero_offset --> [].

ma_zeros --> "0", ma_zeros_rest.
ma_zeros_rest --> "0", !, ma_zeros_rest.
ma_zeros_rest --> [].

ma_rest([], []).
ma_rest([_|Cs], Rest) :- ma_rest(Cs, Rest).

% filc_directives(+Items, -Ds): Ds are the Loc-D symbol directives of
% the unit's top-level asm, in source order, as FilPizlonator runs them
% after the module is built (compileModuleAsm): rename, alias, weak and
% globl. GNU as also exports the unversioned name of a default (@@)
% symbol version; compat (@) versions do not define that name.
filc_directives(Items, Ds) :-
    module_asm_lines(Items, Pairs),
    findall(Loc-D, ( member(Loc-L, Pairs), module_asm_directive(Loc-L, D0),
                     filc_directive(D0, D) ), Ds).

filc_directive(symver(L, V), alias(L, Name, export)) :-
    atom_chars(V, Cs), append(Ns, ['@', '@'|Ver], Cs),
    Ns = [_|_], Ver = [_|_],
    \+ memberchk('@', Ns), \+ memberchk('@', Ver),
    atom_chars(Name, Ns), Name \== L.
filc_directive(D, D) :- D \= none, D \= symver(_, _).

/* Fil-C's symbol directives, as FilPizlonator's compileModuleAsm runs
   them on the finished module, one after another (glibc's
   libc-symbols.h: hidden_proto is .filc_rename N, __GI_N; hidden_def
   .filc_alias __GI_N, N; hidden_weak .filc_weak_alias):

   - rename(Old, New): the symbol Old, defined or only referenced,
     is named New from then on, everywhere; nothing if the unit has no
     Old (LLVM's tree shake), an error if it already has a New.
   - alias(Old, New, L): New becomes a second symbol of linkage L for
     what Old names, which the unit must define. A New the unit only
     referenced (or declared weak) is that object from then on, as
     LLVM replaces the declaration; one it defines is an error, unless
     it is already the same alias.
   - weak(N): the definition N gets weak linkage.
   - globl(N): a definition N with local linkage gets export linkage
     (c_toplevel_asm/2 emits its .globl line).

   Each symbol is an identity whose name the directives change, so a
   later rename of an alias's target moves the alias with it, as an
   LLVM object would. Final is the assoc from each symbol of Items0 to
   its name in Items; a symbol not in it keeps its name. */
module_asm_symbols([], Items, Items, Final) :- !, empty_assoc(Final).
module_asm_symbols(Ds, Items0, Items, Final) :-
    findall(S, ( member(I, Items0), item_symbol(I, S) ), Named),
    symbol_refs(Items0, Refs0, []),
    append(Named, Refs0, Names0), sort(Names0, Names),
    findall(N-N, member(N, Names), NPs), list_to_assoc(NPs, Cur0),
    foldl(asm_symbol_directive(Items0), Ds, st(Cur0, [], [], []), st(Cur, Merged, Aliases, Links)),
    final_names(Cur, Merged, Final),
    foldl(asm_item(Final, Merged, Links), Items0, Items1, []),
    maplist(new_alias(Final), Aliases, AliasItems),
    append(Items1, AliasItems, Items).

item_symbol(func(S, _, _, _, _), S).
item_symbol(data(S, _, _, _), S).
item_symbol(alias(S, _, _), S).

% The identity a name stands for now, or none.
cur_id(Cur, N, Id) :- get_assoc(N, Cur, Id).

% Id is defined: a function or data item of Items0 that is not a weak
% declaration, or an alias a directive made. Kind is func or data, and
% Target the identity an alias resolves to.
defined_id(Items0, Aliases, Id, Target) :-
    (   memberchk(a(Id, _, T), Aliases) -> Target = T
    ;   memberchk(func(Id, _, _, _, _), Items0) -> Target = Id
    ;   member(data(Id, L, _, _), Items0), L \== extern(weak) -> Target = Id
    ;   memberchk(alias(Id, _, T), Items0) -> Target = T
    ).

asm_symbol_directive(_, Loc-rename(Old, New), st(Cur0, M, As, Ls), st(Cur, M, As, Ls)) :-
    (   cur_id(Cur0, Old, Id)
    ->  (   cur_id(Cur0, New, _)
        ->  sema_error(Loc, 'cannot rename ~w to ~w, which is taken', [Old, New])
        ;   del_assoc(Old, Cur0, Id, Cur1), put_assoc(New, Cur1, Id, Cur)
        )
    ;   Cur = Cur0
    ).
asm_symbol_directive(Items0, Loc-alias(Old, New, L), st(Cur0, M0, As0, Ls), st(Cur, M, As, Ls)) :-
    (   cur_id(Cur0, Old, OldId), defined_id(Items0, As0, OldId, Target) -> true
    ;   sema_error(Loc, 'alias ~w must point to a defined variable or function, not ~w', [New, Old])
    ),
    (   cur_id(Cur0, New, NewId)
    ->  (   (   memberchk(a(NewId, L, Target), As0)
            ;   memberchk(alias(NewId, L1, OldId), Items0),     % as FilPizlonator
                ( L1 == weak -> L == weak ; L \== weak )       % coalesces them
            )
        ->  Cur = Cur0, M = M0, As = As0
        ;   defined_id(Items0, As0, NewId, _)
        ->  sema_error(Loc, 'alias name ~w is already taken by a definition', [New])
        ;   alias_id(New, As0, AId),
            put_assoc(New, Cur0, AId, Cur), M = [NewId-Target|M0], As = [a(AId, L, Target)|As0]
        )
    ;   alias_id(New, As0, AId),
        put_assoc(New, Cur0, AId, Cur), M = M0, As = [a(AId, L, Target)|As0]
    ).
asm_symbol_directive(Items0, Loc-weak(N), st(Cur, M, As0, Ls), st(Cur, M, As, [Id-weak|Ls])) :-
    (   cur_id(Cur, N, Id), defined_id(Items0, As0, Id, _) -> true
    ;   sema_error(Loc, 'cannot do .filc_weak to ~w because it does not exist', [N])
    ),
    (   select(a(Id, _, T), As0, As1) -> As = [a(Id, weak, T)|As1] ; As = As0 ).
asm_symbol_directive(Items0, _-globl(N), st(Cur, M, As, Ls0), st(Cur, M, As, Ls)) :-
    (   cur_id(Cur, N, Id), defined_id(Items0, As, Id, _) -> Ls = [Id-export|Ls0]
    ;   Ls = Ls0
    ).

% A fresh identity for an alias a directive names New: one no symbol of
% the unit is, whatever names come later.
alias_id(New, As, alias_symbol(New, N)) :- length(As, N).

% final_names(+Cur, +Merged, -Final): the final name of every identity,
% and of every merged declaration the name of what it now is.
final_names(Cur, Merged, Final) :-
    assoc_to_list(Cur, NIs),
    findall(Id-N, ( member(N-Id, NIs), N \== Id ), Moved),
    list_to_assoc(Moved, F0),
    foldl(merged_name(Cur), Merged, F0, Final).

merged_name(Cur, Id-Target, F0, F) :-
    assoc_to_list(Cur, NIs),
    ( member(N-Target, NIs) -> true ; N = Target ),
    put_assoc(Id, F0, N, F).

%! final_symbol(+Final, +S0, -S)
%
%  S is the name module_asm_symbols/4 gave the symbol S0.
final_symbol(Final, S0, S) :- ( get_assoc(S0, Final, S1) -> S = S1 ; S = S0 ).

% An item with its symbols renamed; a weak declaration of a symbol an
% alias replaced goes.
asm_item(_, Merged, _, data(S, extern(weak), _, []), Is, Is) :-
    memberchk(S-_, Merged), !.
asm_item(Final, _, Links, I0, [I|Is], Is) :-
    rename_term(Final, I0, I1),
    (   item_symbol(I0, S), memberchk(S-L, Links) -> item_linkage(L, I1, I)
    ;   I = I1
    ).

item_linkage(L, func(S, L0, R, Ps, Bs), func(S, L1, R, Ps, Bs)) :- !, func_linkage(L, L0, L1).
item_linkage(L, data(S, L0, A, Is), data(S, L1, A, Is)) :- !, data_linkage(L, L0, L1).
item_linkage(L, alias(S, _, T), alias(S, L, T)).

func_linkage(weak, _, weak).
func_linkage(export, local, export) :- !.
func_linkage(export, L, L).

data_linkage(weak, L0, L) :- !,
    (   memberchk(L0, [export, local, weak]) -> L = weak
    ;   memberchk(L0, [ro(export), ro(local), ro(weak)]) -> L = ro(weak)
    ;   throw(nanofil_error(format('.filc_weak of data of linkage ~w is not supported', [L0])))
    ).
data_linkage(export, local, export) :- !.
data_linkage(export, ro(local), ro(export)) :- !.
data_linkage(export, tls(local), tls(export)) :- !.
data_linkage(export, L, L).

new_alias(Final, a(Id, L, T), alias(N, L, TN)) :-
    final_symbol(Final, Id, N), final_symbol(Final, T, TN).

% symbol_refs(+Term)//: the symbols Term references, global(S) and
% sym(S, Off).
symbol_refs(global(S)) --> { atom(S) }, !, [S].
symbol_refs(unproto(S)) --> { atom(S) }, !, [S].
symbol_refs(sym(S, _)) --> { atom(S) }, !, [S].
symbol_refs(T) --> { compound(T) }, !, { T =.. [_|As] }, symbol_refs_list(As).
symbol_refs(T) --> { is_list(T) }, !, symbol_refs_list(T).
symbol_refs(_) --> [].

symbol_refs_list([]) --> [].
symbol_refs_list([T|Ts]) --> symbol_refs(T), symbol_refs_list(Ts).

% rename_term(+Final, +T0, -T): T0 with each symbol S, an item's own name
% or a reference global(S) or sym(S, Off), renamed as Final says.
rename_term(Final, func(S0, L, R, Ps, Bs0), func(S, L, R, Ps, Bs)) :- !,
    final_symbol(Final, S0, S), rename_refs(Final, Bs0, Bs).
rename_term(Final, data(S0, L, A, Is0), data(S, L, A, Is)) :- !,
    final_symbol(Final, S0, S), rename_refs(Final, Is0, Is).
rename_term(Final, alias(S0, L, T0), alias(S, L, T)) :- !,
    final_symbol(Final, S0, S), final_symbol(Final, T0, T).
rename_term(Final, context(S0, R), context(S, R)) :- !, final_symbol(Final, S0, S).
rename_term(_, I, I).

rename_refs(Final, global(S0), global(S)) :- atom(S0), !, final_symbol(Final, S0, S).
rename_refs(Final, unproto(S0), unproto(S)) :- atom(S0), !, final_symbol(Final, S0, S).
rename_refs(Final, sym(S0, O), sym(S, O)) :- atom(S0), !, final_symbol(Final, S0, S).
rename_refs(Final, [T0|Ts0], [T|Ts]) :- !, rename_refs(Final, T0, T), rename_refs(Final, Ts0, Ts).
rename_refs(Final, T0, T) :-
    compound(T0), !, T0 =.. [F|As0], rename_refs(Final, As0, As), T =.. [F|As].
rename_refs(_, T, T).

% MATokenizer's whitespace (but newline) and identifiers: a letter or _
% and then letters, digits, _, $, @ and dots.
ma_blank --> ma_white, !, ma_blank.
ma_blank --> [].
ma_white --> [C], { memberchk(C, [' ', '\t', '\v', '\f', '\r']) }.
ma_id([C|Cs]) --> [C], { C \== '$', ident_start(C) }, !, ma_id_rest(Cs).
ma_id_rest([C|Cs]) --> [C], { ( ident_char(C) ; memberchk(C, ['@', '.']) ) }, !, ma_id_rest(Cs).
ma_id_rest([]) --> [].
ma_end([], []).

/* Weak symbols (GCC's weak attribute and #pragma weak; C11 J.5.11 lists
   such extensions as common, not standard). A name declared weak in any
   declaration of the translation unit, before or after its definition,
   is a weak symbol: its definition has linkage weak (ir.pl), which a
   strong definition elsewhere replaces, and if the unit only declares
   it, its uses refer to it through data of linkage extern(weak), so
   that it is null when no object of the program defines it, as clang's
   are (docs/abi-findings.md, *Weak symbols*). A weak alias,
   `__attribute__((weak, alias("t")))` or `#pragma weak n = t`, is the
   IR's alias(n, weak, t) (weak_alias_item/4). Weak static and
   thread-local names are refused. */
weak_attr(Specs) :-
    member(attr(Tokens), Specs),
    attr_word(Tokens, W), memberchk(W, [weak, '__weak__']), !.

% weak_aliases(+Items0, -Items, -Aliases): Items is Items0 with each weak
% alias declaration an ordinary declaration of its name, and Aliases its
% alias(Loc, Specs, Dcl, Target) terms, defined after the last item.
weak_aliases(Items0, Items, Aliases) :- weak_aliases(Items0, Items0, Items, Aliases).
weak_aliases(_, [], [], []) :- !.
weak_aliases(All, [decl(Loc, Specs, Inits)|Is0], [decl(Loc, Specs1, Inits)|Is],
             [alias(Loc, Specs1, Inits, Target)|As]) :-
    weak_attr(Specs), alias_target(Specs, Target), !,
    exclude(alias_attr, Specs, Specs0),
    extern_specs(Specs0, Specs1),
    weak_aliases(All, Is0, Is, As).
weak_aliases(All, [pragma_weak(Loc, Name, Target)|Is0], Is, [Alias|As]) :-
    Target \== none, !,
    (   member(decl(_, Specs0, Inits), All),
        Inits = [init(dcl(some(Name), _, _), none)]
    ->  exclude(alias_attr, Specs0, Specs1), extern_specs(Specs1, Specs),
        Alias = alias(Loc, Specs, Inits, Target)
    ;   sema_error(Loc, '#pragma weak ~w = ~w needs a declaration of ~w', [Name, Target, Name])
    ),
    weak_aliases(All, Is0, Is, As).
weak_aliases(All, [I|Is0], [I|Is], As) :- weak_aliases(All, Is0, Is, As).
alias_attr(attr(Tokens)) :-
    attr_word(Tokens, Word), memberchk(Word, [alias, '__alias__']), !.

% extern_specs(+Specs0, -Specs): an alias declares its name, never
% defines it, so an object alias is no tentative definition.
extern_specs(Specs0, Specs) :-
    (   member(storage(S), Specs0), memberchk(S, [extern, static]) -> Specs = Specs0
    ;   Specs = [storage(extern)|Specs0]
    ).

% weak_alias_item(+Alias, -Item, +Env0, -Env): Item is the IR alias of
% a weak alias: the unit's uses of its name stay references to its own
% symbol (weak_linkage/3), which a strong definition elsewhere replaces,
% as clang's do.
weak_alias_item(alias(Loc, Specs, Inits, Target), alias(Name, weak, Target, Kind-Loc), Env0, Env) :-
    (   Inits = [init(dcl(some(Name), _, none), none)] -> true
    ;   sema_error(Loc, 'alias is supported only for one declarator', [])
    ),
    decl_types(Specs, Inits, [d(_, Type, _, _, _)], Env0, Env),
    alias_kind(Type, Kind).

alias_kind(func(_, _, _), func) :- !.
alias_kind(_, data).

% alias_kinds(+Items0, -Items): Items is Items0 with each alias(Name,
% Linkage, Target, Kind-Loc) the IR's alias(Name, Linkage, Target),
% once its Target is a definition of the unit of kind Kind, a function
% for a function and an object for an object, as GCC and clang require.
% A Target that is itself an alias of the unit stands for the definition
% at the end of the chain, as the assembler resolves a .set to a symbol
% the object defines (glibc's strong_alias (chdir, __GI_chdir) after
% weak_alias (__chdir, chdir)); a cycle is refused.
alias_kinds(Items0, Items) :- maplist(alias_kind_item(Items0), Items0, Items).

alias_kind_item(Items, alias(Name, Linkage, Target0, Kind-Loc), alias(Name, Linkage, Target)) :- !,
    alias_chain_end(Items, Loc, [Name], Target0, Target),
    (   memberchk(func(Target, _, _, _, _), Items) -> Found = func
    ;   member(data(Target, L, _, _), Items), L \== extern(weak) -> Found = data
    ;   sema_error(Loc, 'alias ~w must point to a defined variable or function, not ~w', [Name, Target])
    ),
    (   Found == Kind -> true
    ;   sema_error(Loc, 'alias ~w of a ~w names the ~w ~w', [Name, Kind, Found, Target])
    ).
alias_kind_item(_, Item, Item).

alias_chain_end(Items, Loc, Seen, T0, T) :-
    (   memberchk(alias(T0, _, T1, _), Items)
    ->  (   memberchk(T0, Seen)
        ->  sema_error(Loc, 'alias ~w is part of a cycle of aliases', [T0])
        ;   alias_chain_end(Items, Loc, [T0|Seen], T1, T)
        )
    ;   T = T0
    ).

% weak_symbols(+Items, +Env, -Weak): Weak is the ordset of the symbols
% of the names Items declare weak, each Sym-Kind, Kind fn or data.
weak_symbols(Items, Env, Weak) :-
    findall(Loc-Name, weak_name(Items, Loc, Name), LNs0),
    findall(Loc-Name, ( common_name(Items, Loc, Name),
                        lookup_ordinary(Env, Name, gvar(_, _, _, _)) ), LNs1),
    append(LNs0, LNs1, LNs),
    foldl(weak_symbol(Env), LNs, Weak0, []),
    sort(Weak0, Weak).
weak_name(Items, Loc, Name) :-
    member(Item, Items),
    (   Item = pragma_weak(Loc, Name, _)
    ;   Item = decl(Loc, Specs, Inits), weak_attr(Specs),
        member(init(dcl(some(Name), _, _), _), Inits)
    ;   Item = fundef(Loc, Specs, dcl(some(Name), _, _), _), weak_attr(Specs)
    ).

% common_name(+Items, -Loc, -Name): Name, declared common at Loc, has a
% common symbol, which filcc emits as a weak definition: GCC's common
% attribute reaches a later declaration of Name, and applies when the
% unit defines Name only tentatively (C11 6.9.2p2), last by a declaration
% the attribute reaches. Thread-local and static names are never common
% (as clang); a function's common attribute is ignored.
common_name(Items, Loc, Name) :-
    nth1(I, Items, decl(Loc, Specs, Inits)), common_attr(Specs),
    member(init(dcl(some(Name), _, _), none), Inits),
    \+ ( member(decl(_, S, Is), Items), member(init(dcl(some(Name), _, _), V), Is),
          ( V \== none ; member(storage(C), S), memberchk(C, [static, thread_local, typedef]) ) ),
    once(( nth1(J, Items, decl(_, S, Is)), J >= I, \+ memberchk(storage(extern), S),
           memberchk(init(dcl(some(Name), _, _), none), Is) )).
common_attr(Specs) :-
    member(attr(Tokens), Specs),
    attr_word(Tokens, W), memberchk(W, [common, '__common__']), !.
weak_symbol(Env, Loc-Name) -->
    (   { lookup_ordinary(Env, Name, fn(_, Sym, Linkage)) }
    ->  { weak_public(Loc, Name, Linkage) }, [Sym-fn]
    ;   { lookup_ordinary(Env, Name, gvar(_, Sym, Storage, _)) }
    ->  {   Storage = thread_local(_)
        ->  sema_error(Loc, 'weak thread-local variable ~w is not supported', [Name])
        ;   Storage == static -> weak_public(Loc, Name, local)
        ;   true
        },
        [Sym-data]
    ;   []                  % #pragma weak of an undeclared name: unused
    ).
weak_public(Loc, Name, local) :- !,
    sema_error(Loc, 'weak declaration of ~w must have external linkage', [Name]).
weak_public(_, _, _).

% weak_linkage(+Weak, +Items0, -Items): Items is Items0 with the weak
% symbols' definitions weak, and an extern(weak) declaration of each
% one Items0 refers to without defining it.
weak_linkage([], Items, Items) :- !.
weak_linkage(Weak, Items0, Items) :-
    maplist(weak_item(Weak), Items0, Items1),
    findall(data(Sym, extern(weak), 1, []),
            ( member(Sym-_, Weak),
              \+ memberchk(func(Sym, _, _, _, _), Items0),
              \+ memberchk(data(Sym, _, _, _), Items0),
              \+ memberchk(alias(Sym, _, _, _), Items0),
              once(item_ref(Items0, Sym)) ),
            Decls),
    append(Items1, Decls, Items).
weak_item(Weak, func(S, export, R, Ps, Bs), func(S, weak, R, Ps, Bs)) :-
    memberchk(S-_, Weak), !.
weak_item(Weak, data(S, export, A, Is), data(S, weak, A, Is)) :-
    memberchk(S-_, Weak), !.
weak_item(Weak, data(S, ro(export), A, Is), data(S, ro(weak), A, Is)) :-
    memberchk(S-_, Weak), !.
weak_item(Weak, alias(S, export, T, K), alias(S, weak, T, K)) :-
    memberchk(S-_, Weak), !.
weak_item(_, Item, Item).

% C99 6.7.4: an inline body is an external definition unless ALL
% file-scope declarations are inline without extern. Inspect the whole
% translation unit: even a declaration after the body changes emission.
external_inline_declaration(Items, Name) :-
    member(Item, Items),
    (   Item = decl(_, Specs, Inits),
        member(init(dcl(some(Name), _, _), _), Inits)
    ;   Item = fundef(_, Specs, dcl(some(Name), _, _), _)
    ),
    \+ memberchk(storage(typedef), Specs),
    ( memberchk(storage(extern), Specs) ; \+ memberchk(fspec(inline), Specs) ).

% GNU inline reverses the C99 rule: an extern inline body is never the
% external definition, while a plain inline body is. The parser retains
% both spellings in the balanced tokens of specifier and suffix attrs.
% GNU89 mode (NANOFIL_STD=gnu89: -std=c90, gnu90 or -fgnu89-inline,
% where clang predefines __GNUC_GNU_INLINE__) gives every inline body
% the GNU rule, as glibc's extern __inline atoi relies on.
gnu_inline_rule(Specs) :-
    (   getenv('NANOFIL_STD', gnu89) -> true
    ;   member(attr(Attrs), Specs),
        attr_word(Attrs, Attr),
        memberchk(Attr, [gnu_inline, '__gnu_inline__']), !
    ).

always_inline(Specs) :-
    member(attr(Attrs), Specs), attr_word(Attrs, A),
    memberchk(A, [always_inline, '__always_inline__']), !.

% inline_attribute(+Specs, +Sym, +Env0, -Env): Env records a definition's
% always_inline attribute for c_module/3, which -O's wide inlining
% honours (inline.pl). Without it, Env is Env0.
inline_attribute(Specs, Sym, Env0, Env) :-
    (   always_inline(Specs) -> put_def(inline_attribute(Sym), always_inline, Env0, Env)
    ;   Env = Env0
    ).

% noinline_name(+Items, -Name): GNU's noinline attribute is on some
% declaration or the definition of the function Name, as weak_name/3
% finds weak. (A C23 [[gnu::noinline]] is not seen: c_parse keeps no
% C23 attribute.)
noinline_name(Items, Name) :-
    member(Item, Items),
    (   Item = decl(_, Specs, Inits), member(init(dcl(some(Name), _, _), _), Inits)
    ;   Item = fundef(_, Specs, dcl(some(Name), _, _), _)
    ),
    member(attr(Attrs), Specs), attr_word(Attrs, A),
    memberchk(A, [noinline, '__noinline__']).

external_inline_body(Specs, Storage, Name, ExternalNames) :-
    (   gnu_inline_rule(Specs)
    ->  Storage \== extern
    ;   memberchk(Name, ExternalNames)
    ).

/* with_used_inlines(+Funcs0, +Env0, -Items): Items is Funcs0, then
   every deferred static inline function they refer to, directly or
   through one another, then the global data. A static inline function
   is lowered only if something refers to it, as clang emits it only
   then; headers are full of ones nanofil cannot lower. Lowering one can
   refer to more, so this iterates until no new symbol turns up. */
with_used_inlines(Funcs0, Env0, Items) :-
    findall(Sym, func_symbol(Funcs0, Sym), Defined0),
    sort(Defined0, Defined),
    used_inlines(Funcs0, Defined, Env0, New, Env),
    global_data(Env, Data0),
    append(Funcs0, New, Funcs),
    % A constructor or destructor attribute on a function this unit only
    % declares registers nothing, as in clang, which registers one when
    % it emits the definition (libgpg-error's header declares
    % gpg_err_init so in every unit).
    exclude(undefined_init(Funcs), Data0, Data),
    append(Funcs, Data, Items).

undefined_init(Funcs, data(_, init(_, _), _, [item(p, sym(Sym, _))])) :-
    \+ memberchk(func(Sym, _, _, _, _), Funcs).

% used_inlines(+Scan, +Defined, +Env0, -New, -Env): New are the deferred
% inline functions that the functions Scan or the global data refer to
% and that are not in the ordset Defined, then those the new ones (or
% data they add) refer to, and so on. Each round scans only the
% functions the previous one lowered, and the sorted references are
% looked up once: rescanning every function per round, with a scan of
% the functions per reference, was quadratic for SQLite.
used_inlines(Scan, Defined, Env0, New, Env) :-
    env_defs(Env0, Defs),
    global_data(Env0, Data),
    findall(Sym, ( item_ref(Scan, Sym) ; item_ref(Data, Sym) ), Refs0),
    sort(Refs0, Refs1),
    ord_subtract(Refs1, Defined, Refs),
    include(deferred_def(Defs), Refs, Syms),
    (   Syms == []
    ->  New = [], Env = Env0
    ;   foldl(lower_inline, Syms, Newss, Env0, Env1),
        append(Newss, New0),
        findall(Sym, func_symbol(New0, Sym), Lowered0),
        sort(Lowered0, Lowered),
        ord_union(Defined, Lowered, Defined1),
        used_inlines(New0, Defined1, Env1, New1, Env),
        append(New0, New1, New)
    ).

func_symbol(Items, Sym) :- member(func(Sym, _, _, _, _), Items).
deferred_def(Defs, Sym) :- get_assoc(deferred(Sym), Defs, _).

% item_ref(+Items, -Sym): some function or data item of Items refers to
% symbol Sym (nondet, with repeats).
item_ref(Items, Sym) :-
    member(Item, Items),
    (   Item = func(_, _, _, _, Blocks),
        member(block(_, _, Insts, _), Blocks),
        member(Inst, Insts),
        (   Inst = let(_, _, _, Args), member(global(Sym), Args)
        ;   Inst = call(_, global(Sym), _)
        ;   Inst = call(_, unproto(Sym), _)
        )
    ;   Item = data(_, _, _, DataItems),
        member(item(p, sym(Sym, _)), DataItems)
    ;   Item = alias(_, _, Sym, _)
    ).

% lower_inline(+Sym, -Func, +Env0, -Env): Func is the deferred inline
% function Sym, lowered in the scope it was defined in.
lower_inline(Sym, Func, Env0, Env) :-
    env_defs(Env0, Defs),
    get_assoc(deferred(Sym), Defs, df(Loc, Name, Type, DclType, Body, Scope)),
    env_restore(Scope, Env0, Env1a),
    (   get_assoc(inline_copy_of(Sym), Defs, _)
    ->  bind_ordinary(Name, fn(Type, Sym, local), Env1a, Env1)
    ;   Env1 = Env1a
    ),
    function(Loc, Name, Type, DclType, Body, Env1, Env2, Func),
    env_scope(Env0, Scope0, _),
    env_restore(Scope0, Env2, Env).

%% Environment

env_defs(e(_, _, Defs, _), Defs).

% put_def(+Key, +Value, +Env0, -Env): Env is Env0 with Key defined as
% Value.
put_def(Key, Value, e(Ords, Tags, Defs0, Next), e(Ords, Tags, Defs, Next)) :-
    put_assoc(Key, Defs0, Value, Defs).

% next_id(-Id, +Env0, -Env): Id is Env0's next number, which Env has
% moved past.
next_id(Id, e(Ords, Tags, Defs, Id), e(Ords, Tags, Defs, Next)) :-
    Next is Id + 1.

%% Top level

% top_item(+ExternalNames, +Item, -Funcs, +Env0, -Env): Funcs are the IR
% functions a top-level item defines now (a static inline is deferred).
top_item(_, pragma_weak(_, _, _), [], Env, Env) :- !.
top_item(_, toplevel_asm(_, _), [], Env, Env) :- !.
top_item(_, static_assert(Loc, Expr, _), [], Env, Env) :- !,
    static_assert(Loc, Expr, Env).
top_item(_, decl(_, Specs, [init(Dcl, none)]), [], Env, Env) :-
    overload(Specs, Dcl, Env), !.
top_item(ExternalNames, fundef(Loc, Specs, dcl(some(Name), func(Ret, knr(Names, Decls)), Asm),
                                at(BL, block(Items))), Funcs, Env0, Env) :- !,
    % A K&R definition is lowered as the prototyped one knr_definition/6
    % rewrites it to.
    (   lookup_ordinary(Env0, Name, fn(func(_, Ps, _), _, _)), Ps \== unspecified
    ->  Prototyped = true
    ;   Prototyped = false
    ),
    knr_definition(Loc, knr(Names, Decls), Prototyped, Env0, Params, Locals),
    append(Locals, Items, Items1),
    top_item(ExternalNames, fundef(Loc, Specs, dcl(some(Name), func(Ret, Params), Asm),
                                   at(BL, block(Items1))), Funcs, Env0, Env1),
    % An identifier list does not give the function a prototype
    % (C11 6.9.1p7): calls after it convert their arguments by the
    % default argument promotions, as clang compiles them.
    (   Prototyped == false,
        lookup_ordinary(Env1, Name, fn(func(FRet, _, fixed), Sym, Linkage))
    ->  bind_ordinary(Name, fn(func(FRet, unspecified, fixed), Sym, Linkage), Env1, Env2),
        (   lookup_ordinary(Env2, qtype(Name), func(QRet, _, fixed))
        ->  bind_ordinary(qtype(Name), func(QRet, unspecified, fixed), Env2, Env)
        ;   Env = Env2
        )
    ;   Env = Env1
    ).
top_item(_, fundef(_, Specs, Dcl, _), [], Env, Env) :-
    overload(Specs, Dcl, Env), !.
top_item(_, fundef(Loc, Specs, Dcl, Body), [], Env0, Env) :-
    overload_wrapper(Specs, Dcl, Env0, Sym, Type), !,
    Dcl = dcl(some(Name), DclType, _),
    format(atom(Local), '~w.overload', [Sym]),
    env_scope(Env0, Scope, _),
    put_def(deferred(Local), df(Loc, Name, Type, DclType, Body, Scope), Env0, Env1),
    put_def(inline_copy(Sym), Local, Env1, Env2),
    put_def(inline_copy_of(Local), Sym, Env2, Env).
top_item(_, decl(Loc, Specs, Inits), Items, Env0, Env) :-
    alias_target(Specs, Target), !,
    alias_decl(Loc, Specs, Inits, Target, Items, Env0, Env).
top_item(_, decl(Loc, Specs, Inits), [], Env0, Env) :- !,
    catch(decl_types(Specs, Inits, Decls, Env0, Env1), not_constant,
          sema_error(Loc, 'array size is not a constant', [])),
    foldl(global_decl(Loc), Decls, Env1, Env2),
    foldl(init_decl(Loc, Specs), Decls, Env2, Env).
top_item(ExternalNames, fundef(Loc, Specs, dcl(some(Name), DclType, Asm), Body), Funcs,
         Env0, Env) :-
    decl_types(Specs, [init(dcl(some(Name), DclType, Asm), none)],
               [d(_, Type, Storage0, _, _)], Env0, Env1),
    prior_storage(Name, Storage0, Env1, Storage),
    global_decl(Loc, d(Name, Type, Storage, Asm, none), Env1, Env1a),
    init_decl(Loc, Specs, d(Name, Type, Storage, Asm, none), Env1a, Env1b),
    lookup_ordinary(Env1b, Name, fn(_, DefSym, _)),
    inline_attribute(Specs, DefSym, Env1b, Env2),
    (   memberchk(fspec(inline), Specs),
        (   Storage == static
        ;   \+ external_inline_body(Specs, Storage, Name, ExternalNames)
        )
    ->  Funcs = [],
        (   Storage == static
        ->  lookup_ordinary(Env2, Name, fn(_, Sym, _)),
            env_scope(Env2, Scope, _),
            put_def(deferred(Sym), df(Loc, Name, Type, DclType, Body, Scope),
                    Env2, Env)
        ;   always_inline(Specs), \+ gnu_inline_rule(Specs)
        ->  % clang inlines every call to an always_inline C99 inline-only
            % definition once it optimizes, so no unit need define the
            % symbol (ell's DEFINE_CLEANUP_FUNC): calls go to a local copy,
            % lowered if called; the function's address is still the
            % external one.
            local_inline_copy(always_inline, Loc, Name, Type, DclType, Body, Env2, Env)
        ;   gnu_inline_rule(Specs),
            lookup_ordinary(Env2, Name, fn(_, Sym, _)),
            \+ ( body_identifier(Body, X), names_symbol(X, Sym, Env2) )
        ->  % A GNU extern inline body is the function's meaning, as an
            % external definition must be (C11 6.7.4p7), and clang, which
            % sees it as available_externally, inlines its calls at -O2:
            % glibc defines __libc_use_alloca and __find_specmb nowhere
            % else. Calls go to a local copy too. One that names its own
            % symbol, as glibc's fortify wrappers do through an asm label
            % or a __builtin_ spelling, keeps calling the external one,
            % or the copy would call itself.
            local_inline_copy(gnu_inline, Loc, Name, Type, DclType, Body, Env2, Env)
        ;   Env = Env2      % a C99 inline-only definition
        )
    ;   Storage == static
    ->  % One nanofil cannot lower is deferred as a static inline is:
        % clang emits an unreferenced static function not at all, and
        % headers (amxcomplexintrin.h) define ones nanofil refuses. A
        % reference lowers it again, which raises the error then.
        catch(function(Loc, Name, Type, DclType, Body, Env2, Env3, Funcs0),
              Error, ( deferrable(Error) -> true ; throw(Error) )),
        (   var(Funcs0)
        ->  Funcs = [],
            lookup_ordinary(Env2, Name, fn(_, Sym, _)),
            env_scope(Env2, Scope, _),
            put_def(deferred(Sym), df(Loc, Name, Type, DclType, Body, Scope),
                    Env2, Env)
        ;   Funcs = Funcs0, Env = Env3
        )
    ;   vector_abi(Type, Env2, ctx(Name, none, none, none, Loc)),
        function(Loc, Name, Type, DclType, Body, Env2, Env, Funcs)
    ).

% local_inline_copy(+Kind, +Loc, +Name, +Type, +DclType, +Body, +Env0, -Env):
% calls of the function Name go to Name's Sym.Kind, a local copy of its
% inline Body, deferred and so lowered only if called. An always_inline
% copy keeps the attribute for -O's inlining.
local_inline_copy(Kind, Loc, Name, Type, DclType, Body, Env0, Env) :-
    lookup_ordinary(Env0, Name, fn(_, Sym, _)),
    format(atom(Local), '~w.~w', [Sym, Kind]),
    env_scope(Env0, Scope, _),
    put_def(deferred(Local), df(Loc, Name, Type, DclType, Body, Scope), Env0, Env1),
    put_def(inline_copy(Sym), Local, Env1, Env2),
    put_def(inline_copy_of(Local), Sym, Env2, Env3),
    (   Kind == always_inline -> put_def(inline_attribute(Local), always_inline, Env3, Env)
    ;   Env = Env3
    ).

% body_identifier(+Body, -X): X is an identifier the function body names.
body_identifier(id(X), X) :- atom(X).
body_identifier(T, X) :-
    compound(T), T \= id(_),
    arg(_, T, A), body_identifier(A, X).

% names_symbol(+X, +Sym, +Env): the identifier X calls or names a
% function of symbol Sym: itself, through an asm label, or as a
% __builtin_X spelling of it.
names_symbol(X, Sym, Env) :-
    (   lookup_ordinary(Env, X, fn(_, Sym, _)) -> true
    ;   atom_concat('__builtin_', B, X),
        (   B == Sym -> true
        ;   lookup_ordinary(Env, B, fn(_, Sym, _))
        )
    ).

/* GNU's constructor and destructor attributes, with an optional
   priority: the function runs before main (after exit), as clang emits
   it: an .init_array (.fini_array) entry, with the priority in the
   section's name, whose native forwarder hands the function object to
   the Fil-C runtime. nanofil records init(Kind, Sym) with the priority
   (none without one), and global_data/2 makes a data item of linkage
   init(Kind, Priority) holding the function (ir.pl). The item refers to
   the function, so a static one is lowered even if deferred. */
init_decl(Loc, Specs, d(Name, func(_, _, _), _, _, _), Env0, Env) :-
    findall(Kind-Prio, init_attr(Specs, Kind, Prio), Inits), Inits \== [], !,
    lookup_ordinary(Env0, Name, fn(_, Sym, _)),
    foldl(init_def(Loc, Sym), Inits, Env0, Env).
init_decl(_, _, _, Env, Env).

init_def(Loc, Sym, Kind-Prio, Env0, Env) :-
    (   Prio = bad
    ->  sema_error(Loc, 'the ~w priority of ~w is not an integer from 0 to 65535', [Kind, Sym])
    ;   next_id(N, Env0, Env1),
        put_def(init(Kind, Sym), N-Prio, Env1, Env)
    ).

% init_attr(+Specs, -Kind, -Priority) is nondet: Specs carry GNU's
% constructor (Kind ctor) or destructor (dtor) attribute, with
% Priority an integer, none without one, or bad.
init_attr(Specs, Kind, Prio) :-
    member(attr(Tokens), Specs),
    attr_entry(Tokens, Word, Rest),
    init_word(Word, Kind),
    (   Rest = [group(Arg)|_]
    ->  ( Arg = [int(Prio, _)], integer(Prio), between(0, 65535, Prio) -> true ; Prio = bad )
    ;   Prio = none
    ).

init_word(constructor, ctor).
init_word('__constructor__', ctor).
init_word(destructor, dtor).
init_word('__destructor__', dtor).

% rvals_discarded(+Args, +Ctx)//: evaluate Args for their effects.
rvals_discarded([], _) --> [].
rvals_discarded([A|As], Ctx) --> rval(A, Ctx, _), rvals_discarded(As, Ctx).

% deferrable(+Error): Error is a diagnostic of C that nanofil does not
% lower, not an internal failure, so a static function raising it can
% wait for a reference.
deferrable(nanofil_error(_)).

/* GCC's alias attribute: `int bg(int, char **) __attribute__((alias("fg")))`
   (dash's bgcmd). The name is bound to the target's symbol, as if
   declared with asm("fg"), so the translation unit's calls and
   addresses are the target's, as clang's are. An alias with external
   linkage also needs its own symbol for other translation units: the
   IR's alias(Name, export, Target), whose getter is the target's, as
   Fil-C's is (filc_amd64), so its address there is the target's too.
   A function alias of any type and an object alias are alike; the
   target must be a definition of the unit of the same kind
   (alias_kinds/2). Several declarators are refused. */
/* GNU's weakref(T), or weakref with alias(T), on a static declaration
   of N: N refers to the symbol T (GCC, Common Function Attributes,
   weakref), so the declaration is an extern one of N with asm label T.
   clang's reference is weak, null if no object defines T, unless the
   unit uses T otherwise; nanofil makes it weak when the unit does not
   declare T, so where it differs a missing T fails to link instead of
   reading null. Ruby's anyargs.h declares typed weakrefs of
   rb_define_method this way. */
weakref_item(All, decl(Loc, Specs0, [init(dcl(some(N), Syn, none), none)]),
             decl(Loc, Specs, [init(dcl(some(N), Syn, asm(T)), none)])) :-
    weakref_target(Specs0, T), !,
    (   memberchk(storage(static), Specs0) -> true
    ;   sema_error(Loc, 'weakref declaration of ~w must have internal linkage', [N])
    ),
    exclude(weakref_spec, Specs0, Specs1),
    (   member(decl(_, _, Is), All), member(init(dcl(some(T), _, _), _), Is) -> Weak = []
    ;   member(fundef(_, _, dcl(some(T), _, _), _), All) -> Weak = []
    ;   Weak = [attr([group([id(weak)])])]
    ),
    append([[storage(extern)], Weak, Specs1], Specs).
weakref_item(_, Item, Item).

weakref_target(Specs, T) :-
    member(attr(Tokens), Specs),
    attr_entry(Tokens, W, Rest), memberchk(W, [weakref, '__weakref__']), !,
    (   Rest = [group([str(Bytes)])|_] -> atom_codes(T, Bytes)
    ;   alias_target(Specs, T)
    ).

weakref_spec(storage(static)).
weakref_spec(attr(Tokens)) :-
    attr_word(Tokens, W), memberchk(W, [weakref, '__weakref__', alias, '__alias__']), !.

alias_target(Specs, Target) :-
    member(attr(Tokens), Specs),
    attr_entry(Tokens, Word, [group(Arg)|_]),
    memberchk(Word, [alias, '__alias__']), !,
    Arg = [str(Bytes)], atom_codes(Target, Bytes).

alias_decl(Loc, Specs, Inits, Target, Items, Env0, Env) :-
    (   Inits = [init(dcl(some(Name), DclType, none), none)] -> true
    ;   sema_error(Loc, 'alias is supported only for one declarator', [])
    ),
    extern_specs(Specs, Specs1),
    decl_types(Specs1, [init(dcl(some(Name), DclType, asm(Target)), none)],
               [d(_, Type, Storage, Asm, Init)], Env0, Env1),
    global_decl(Loc, d(Name, Type, Storage, Asm, Init), Env1, Env),
    (   Storage == static -> Items = []
    ;   alias_kind(Type, Kind), Items = [alias(Name, export, Target, Kind-Loc)]
    ).

/* clang's overloadable attribute: glibc's _FORTIFY_SOURCE headers add
   overloads of open, open64 and openat chosen by arity, which C cannot
   express. nanofil has no overloading: a declaration or definition
   marked overloadable whose type is not compatible with the visible
   declaration of its name is skipped, and calls reach that function
   (glibc's open). glibc's overloads only check the flags before calling
   it, so a valid program behaves alike. A compatible overloadable
   declaration is an ordinary redeclaration, except a static definition
   of a function with external linkage (overload_wrapper/5). */
overload(Specs, dcl(some(Name), DclType, Asm), Env) :-
    member(attr(Tokens), Specs),
    attr_word(Tokens, Word), memberchk(Word, [overloadable, '__overloadable__']), !,
    lookup_ordinary(Env, Name, fn(Visible, _, _)),
    decl_types(Specs, [init(dcl(some(Name), DclType, Asm), none)],
               [d(_, Type, _, _, _)], Env, _),
    \+ compatible_type(Visible, Type).

/* overload_wrapper(+Specs, +Dcl, +Env, -Sym, -Type): Dcl, with Specs, is
   a static overloadable definition of function Sym, which has external
   linkage: glibc's printf family under clang, whose pass_object_size
   parameter makes clang prefer it at every call while it mangles it as
   a function of its own. top_item/5 lowers it under its own symbol, as
   always_inline's local copies are, and direct calls of the name go
   there even after the program defines the function itself
   (cyrus-sasl's dprintf, which filcc's calls never reach); the name's
   address stays the external function's, as in clang. */
overload_wrapper(Specs, dcl(some(Name), DclType, Asm), Env, Sym, Type) :-
    member(attr(Tokens), Specs),
    attr_word(Tokens, Word), memberchk(Word, [overloadable, '__overloadable__']), !,
    lookup_ordinary(Env, Name, fn(Visible, Sym, Linkage)),
    Linkage \== local,
    decl_types(Specs, [init(dcl(some(Name), DclType, Asm), none)],
               [d(_, Type, static, _, _)], Env, _),
    compatible_type(Visible, Type).

% static_assert(+Loc, +Expr, +Env): throw a semantic error unless Expr
% is a nonzero constant.
static_assert(Loc, Expr, Env) :-
    (   catch(const_value(Expr, Env, Value, _), not_constant, fail)
    ->  true
    ;   sema_error(Loc, 'static assertion is not a constant', [])
    ),
    (   Value =\= 0
    ->  true
    ;   sema_error(Loc, 'static assertion failed', [])
    ).

% readonly_global(+Thread, +Name, +Sym, +Env0, -Env): Env records that
% static object Sym, declared as Name, is const (c_types
% readonly_object_type/1), so global_item/4 gives it linkage ro(L), as
% filcc gives it a read-only capability. A thread-local one is not, as
% in filcc.
readonly_global(none, Name, Sym, Env0, Env) :-
    lookup_ordinary(Env0, qtype(Name), RT), readonly_object_type(RT), !,
    put_def(readonly(Sym), true, Env0, Env).
readonly_global(_, _, _, Env, Env).

% global_decl(+Loc, +Decl, +Env0, -Env): Env binds the d/5 declaration
% Decl of a function or of an object with static or thread storage, and
% defines the object unless it is an extern without an initializer. A
% thread-local definition is data of linkage tls(L) (ir.pl).
global_decl(Loc, d(Name, Type1, Storage0, Asm, Init), Env0, Env) :-
    declared_symbol(Name, Asm, Env0, Sym),
    redeclared(Loc, Name, Sym, Type1, Env0, Type0),
    qualified_redeclared(Loc, Name, Sym, Type0, Env0, Env00),
    (   Storage0 = thread_local(Storage) -> Thread = tls ; Storage = Storage0, Thread = none ),
    (   Type0 = func(_, _, _)
    ->  (   Thread == tls                                   % 6.7.1p4
        ->  sema_error(Loc, 'function ~w cannot be _Thread_local', [Name])
        ;   true
        ),
        prior_storage(Name, Storage, Env00, Storage1),
        ( Storage1 == static -> Linkage = local ; Linkage = export ),
        (   Init \== none
        ->  sema_error(Loc, 'function ~w has an initializer', [Name])
        ;   true
        ),
        bind_ordinary(Name, fn(Type0, Sym, Linkage), Env00, Env)
    ;   static_type(Name, Type0, Loc),
        complete_array(Type0, Init, Type, Loc, Env00, none),
        bind_ordinary(Name, gvar(Type, Sym, Storage0, Init), Env00, Env1),
        (   Storage == extern, Init == none
        ->  Env = Env1
        ;   ( Storage == static -> Linkage0 = local ; Linkage0 = export ),
            thread_linkage(Thread, Linkage0, Linkage),
            define_global(Sym, Type, Linkage, Init, Loc, Env1, Env2a),
            readonly_global(Thread, Name, Sym, Env2a, Env2),
            data_alignment(Name, Sym, Env2, Env)
        )
    ).

% declared_symbol(+Name, +Asm, +Env, -Sym): a declaration of Name with
% Asm (asm(S) or none) names symbol Sym: S, else the symbol of Name's
% visible declaration with linkage, else Name. GCC applies an asm label
% to every later declaration and the definition (`void foo(void)
% asm("bar"); void foo(void) {...}` defines bar, filc/tests asmname). A
% block-scope static has no linkage, so a later extern does not take
% its function-qualified symbol. filc_test_support.h's memmoves, which
% filcc lowers as its builtin memmove and no library defines, are the
% runtime's zmemmove.
declared_symbol(_, asm(Sym), _, Sym) :- !.
declared_symbol(Name, none, Env, Sym) :-
    (   memberchk(Name, [zmemmove_union, zmemmove_builtin, zmemmove_builtin_volatile])
    ->  Sym = zmemmove
    ;   lookup_ordinary(Env, Name, Prev),
        ( Prev = fn(_, Sym0, _) ; Prev = gvar(_, Sym0, Storage, _), Storage \== static )
    ->  Sym = Sym0
    ;   Sym = Name
    ).

% prior_storage(+Name, +Storage0, +Env, -Storage): a function declared
% with Storage0 has Storage: static when Storage0 is not, and a visible
% declaration gave it internal linkage. A function declared without a
% storage class, or extern, takes the prior declaration's linkage (C11
% 6.2.2p4-5): libevent declares min_heap_ctor_ static inline and defines
% it without static.
prior_storage(Name, Storage0, Env, Storage) :-
    (   Storage0 \== static, lookup_ordinary(Env, Name, fn(_, _, local))
    ->  Storage = static
    ;   Storage = Storage0
    ).

% redeclared(+Loc, +Name, +Sym, +Type0, +Env, -Type): Type is what a
% declaration of Name (symbol Sym) as Type0 declares, given Name's
% visible declaration of the same symbol: their composite (C11 6.2.7p3),
% or a semantic error, as clang's, if they are of different kinds or
% incompatible types (6.7p4, 6.2.7p2). A declaration without one, or
% of another symbol (a block-scope static, an asm label), is Type0.
redeclared(Loc, Name, Sym, Type0, Env, Type) :-
    (   lookup_ordinary(Env, Name, Prev),
        ( Prev = fn(PType, PSym, _) ; Prev = gvar(PType, PSym, _, _) ),
        PSym == Sym
    ->  ( PType = func(_, _, _) -> K0 = function ; K0 = object ),
        ( Type0 = func(_, _, _) -> K = function ; K = object ),
        (   K0 == K
        ->  true
        ;   sema_error(Loc, 'redefinition of \'~w\' as different kind of symbol', [Name])
        ),
        (   composite_type(PType, Type0, Type, Env)    % a transparent union
        ->  true                                       % meets its members
        ;   same_enum_redeclared(Name, Sym, Env)
        ->  Type = Type0
        ;   Type0 = func(_, _, _)
        ->  sema_error(Loc, 'conflicting types for \'~w\'', [Name])
        ;   sema_error(Loc, 'redeclaration of \'~w\' with a different type', [Name])
        )
    ;   Type = Type0
    ).

% same_enum_redeclared(+Name, +Sym, +Env): the plain types of Name's
% declaration and an earlier one of Sym differ only where both name one
% enum, before and after its definition (c_types' enum_completed/4):
% their reflected types, which keep each enum's identity, agree. The
% later declaration's type, which sees the definition, is the composite.
same_enum_redeclared(Name, Sym, Env) :-
    lookup_ordinary(Env, qtype(Name), QT),
    env_defs(Env, Defs), get_assoc(qsym(Name, Sym), Defs, PQT),
    composite_type(PQT, QT, _, Env).

% qualified_redeclared(+Loc, +Name, +Sym, +Type, +Env0, -Env): Name's
% declaration, of qualified type qtype(Name) (c_types binds it first),
% agrees with every earlier declaration of Name as symbol Sym, also one
% whose scope has ended (a block-scope extern): compatible types have the
% same qualifiers (C11 6.7.3p10, 6.2.7p2; `extern const int x; int x;`
% is clang's error). redeclared/6 compares the unqualified types. Env
% records the composite under qsym(Name, Sym) for the next declaration;
% an alias, whose Sym is its target's, is not a redeclaration of it.
qualified_redeclared(Loc, Name, Sym, Type, Env0, Env) :-
    (   lookup_ordinary(Env0, qtype(Name), QT)
    ->  env_defs(Env0, Defs),
        (   get_assoc(qsym(Name, Sym), Defs, PQT)
        ->  (   composite_type(PQT, QT, C, Env0) -> true
            ;   Type = func(_, _, _)
            ->  sema_error(Loc, 'conflicting types for \'~w\'', [Name])
            ;   sema_error(Loc, 'redeclaration of \'~w\' with a different type', [Name])
            )
        ;   C = QT
        ),
        put_def(qsym(Name, Sym), C, Env0, Env)
    ;   Env = Env0
    ).

% thread_linkage(+Thread, +Linkage0, -Linkage): the data linkage of a
% definition of linkage Linkage0, thread-local if Thread is tls.
thread_linkage(none, Linkage, Linkage).
thread_linkage(tls, Linkage, tls(Linkage)).

% static_type(+Name, +Type, +Loc): an object Name at file scope or with
% linkage may have Type: nanofil supports it, and it is not variably
% modified (C11 6.7.6.2p2).
static_type(Name, Type, Loc) :-
    supported(Type, Loc),
    (   vm_type(Type)
    ->  sema_error(Loc, '~w has a variably modified type at file scope or with linkage', [Name])
    ;   true
    ).

/* Definitions of globals live in the environment's Defs under
   gdef(Symbol), string literals under lit(Symbol); both survive block
   scopes. A tentative definition (no initializer) does not replace one
   with an initializer. */
% data_alignment(+Name, +Sym, +Env0, -Env): the data Sym of object Name
% is aligned to Name's alignment request (c_types' object_alignment/5),
% if it has one, the strictest of its declarations'.
data_alignment(Name, Sym, Env0, Env) :-
    (   lookup_ordinary(Env0, qalign(Name), A), integer(A)
    ->  env_defs(Env0, Defs),
        ( get_assoc(galign(Sym), Defs, A0) -> A1 is max(A, A0) ; A1 = A ),
        put_def(galign(Sym), A1, Env0, Env)
    ;   Env = Env0
    ).

define_global(Sym, Type, Linkage, Init, Loc, Env0, Env) :-
    env_defs(Env0, Defs),
    (   get_assoc(gdef(Sym), Defs, g(_, _, Init0, _)), Init0 \== none
    ->  (   Init == none
        ->  Env = Env0
        ;   sema_error(Loc, '~w is initialized twice', [Sym])
        )
    ;   put_def(gdef(Sym), g(Type, Linkage, Init, Loc), Env0, Env)
    ).

% new_literal(+Lit, -Sym, +Env0, -Env): Sym is a fresh symbol that Env
% defines as literal Lit, a list of bytes (a char array) or
% w(ElemType, Values).
% func_literal(+Func, -Sym, +Env0, -Env): Sym is function Func's
% __func__, one static array however often it is named (6.4.2.2p1).
func_literal(Func, Sym, Env0, Env) :-
    env_defs(Env0, Defs),
    (   get_assoc(func_name(Func), Defs, Sym) -> Env = Env0
    ;   atom_codes(Func, Bytes),
        new_literal(Bytes, Sym, Env0, Env1),
        put_def(func_name(Func), Sym, Env1, Env)
    ).

% Equal literals of a unit are one object, as clang merges them (6.4.5p7
% leaves it unspecified): `p == "hello"` holds when p was set from
% another "hello" (filc/tests struct).
new_literal(Lit, Sym, Env0, Env) :-
    env_defs(Env0, Defs),
    (   get_assoc(lit_of(Lit), Defs, Sym0)
    ->  Sym = Sym0, Env = Env0
    ;   next_id(N, Env0, Env1),
        format(atom(Sym), 'str.~w', [N]),
        put_def(lit(Sym), Lit, Env1, Env2),
        put_def(lit_of(Lit), Sym, Env2, Env)
    ).

% str_elems(+Str, +ElemType, -Elems): string literal term Str can
% initialize an array of ElemType, and Elems are its elements. Str is
% str(Bytes) for a char array, or wstr(WideType, Values) for an
% integer array of its element's size.
str_elems(str(Bytes), ElemType, Bytes) :-
    is_char_type(ElemType).
str_elems(wstr(WideType, Values), ElemType, Values) :-
    int_type(ElemType),
    int_info(ElemType, Size, _),
    int_info(WideType, Size, _).
str_elems(list([entry([], Str)]), ElemType, Values) :-
    Str \= list(_), str_elems(Str, ElemType, Values).

% new_complit(+TypeName, +Type0, +Init, +Loc, -Sym, +Env0, -Env): Sym is
% a fresh symbol that Env defines as a file-scope compound literal, an
% unnamed static object, read-only if TypeName is const.
new_complit(TypeName, Type0, Init, Loc, Sym, Env0, Env) :-
    next_id(N, Env0, Env1),
    format(atom(Sym), 'complit.~w', [N]),
    complete_array(Type0, Init, Type, Loc, Env0, none),
    define_global(Sym, Type, local, Init, Loc, Env1, Env2),
    (   reflect_type(TypeName, Type0, Env0, RT), readonly_object_type(RT)
    ->  put_def(readonly(Sym), true, Env2, Env)
    ;   Env = Env2
    ).

% global_data(+Env0, -Data): Data are the data items of every global
% definition and string literal.
global_data(Env0, Data) :-
    global_items(Env0, [], GlobalData, Env),
    env_defs(Env, Defs),
    assoc_to_list(Defs, Pairs),
    findall(data(Sym, ro(local), Align, Items),
            (   member(lit(Sym)-Lit, Pairs),
                (   Lit = w(WideType, Values0)
                ->  int_info(WideType, Align, _),
                    memberchk(Align-Width, [2-h, 4-w])
                ;   Values0 = Lit, Align = 1, Width = b
                ),
                append(Values0, [0], Values),
                findall(item(Width, const(V)), member(V, Values), Items)
            ),
            LiteralData),
    % In declaration order (N), as clang lists them: the runtime runs
    % .init_array forward and .fini_array backward (filc/tests exittest).
    findall(N-data(Name, init(Kind, Prio), 8, [item(p, sym(Sym, 0))]),
            (   member(init(Kind, Sym)-(N-Prio), Pairs),
                format(atom(Name), '__nanofil_~w_~w', [Kind, Sym])
            ),
            Inits),
    keysort(Inits, SortedInits), pairs_values(SortedInits, InitData),
    append([GlobalData, LiteralData, InitData], Data).

% global_items(+Env0, +Done, -Data, -Env): Data are the data items of
% the global definitions whose symbols are not in Done. Initializers
% can define more globals (file-scope compound literals), so this
% repeats until there are no new ones; Done lists the symbols already
% emitted.
global_items(Env0, Done, Data, Env) :-
    env_defs(Env0, Defs),
    assoc_to_list(Defs, Pairs),
    % include/3, not findall/3, which would copy each initializer (gtk3's
    % 1.5 MB resource blob, 150 MB of syntax).
    include(new_gdef(Done), Pairs, NewPairs),
    maplist(gdef_pair, NewPairs, New),
    (   New == []
    ->  Data = [], Env = Env0
    ;   foldl(global_item, New, Data0, Env0, Env1),
        findall(NewSym, member(NewSym-_, New), NewSyms),
        append(Done, NewSyms, Done1),
        global_items(Env1, Done1, Data1, Env),
        append(Data0, Data1, Data)
    ).

new_gdef(Done, gdef(Sym)-_) :- \+ memberchk(Sym, Done).
gdef_pair(gdef(Sym)-G, Sym-G).

% global_item(+Sym-G, -Data, +Env0, -Env): Data is the data item of
% global definition G.
global_item(Sym-g(Type, Linkage00, Init, Loc),
            data(Sym, Linkage, Align, Items), Env0, Env) :-
    common_linkage(Linkage00, Init, Linkage0),
    env_defs(Env0, Defs0),
    (   get_assoc(readonly(Sym), Defs0, true), memberchk(Linkage0, [export, local, weak])
    ->  Linkage = ro(Linkage0)
    ;   Linkage = Linkage0
    ),
    catch(type_size_align(Type, Env0, _, Align0), bad(Why),
          sema_error(Loc, '~w has an unsupported type (~w)', [Sym, Why])),
    env_defs(Env0, Defs),
    ( get_assoc(galign(Sym), Defs, Requested) -> true ; Requested = 1 ),
    Align is max(Align0, Requested),
    ( get_assoc(initialized(Sym), Defs, Items)
    -> Env = Env0
    ; static_items(Type, Init, Loc, Env0, Env, Items)
    ).

% common_linkage(+Linkage0, +Init, -Linkage): under -fcommon (nanofil-cc
% sets NANOFIL_COMMON=1), an external object that the unit only defines
% tentatively (C11 6.9.2p2; Init none: no declaration initializes it) is
% a common symbol, which clang gives Fil-C as a weak definition: the
% link keeps one, and every unit's uses go through its getter. C11 J.5.11
% lists this as a common extension; GCC 10 and clang 11 made
% -fno-common the default, which older packages' duplicate tentative
% definitions need undone. A const one is common too; a thread-local one
% (tls) is not, as in clang. clang also keeps one with a section
% attribute strong, which nanofil ignores.
common_linkage(export, none, weak) :- getenv('NANOFIL_COMMON', '1'), !.
common_linkage(Linkage, _, Linkage).

%% Functions

%! function(+Loc, +Name, +Type, +DclType, +Body, +Env0, -Env, -Func) is det.
%
%  Func is the IR for the definition of function Name, of type Type,
%  with declarator DclType and body Body: the list [func(Sym, Linkage,
%  RetClass, Params, Blocks), context(Sym, Records)], the function and
%  its provenance records (provenance.pl), which function_/8 builds.
%  Env is Env0 with what the body defined outside its own scope.
%  Lowering is deterministic; once/1 keeps a function's choicepoints
%  from holding its states alive while the rest of the file is lowered.
%  A type nanofil refuses (bad/1, from c_types) is reported at the
%  function, unless a caller defers it (deferrable/1).
function(Loc, Name, Type, DclType, Body, Env0, Env, Func) :-
    % filcc returns a struct holding an _Atomic struct or union by its own
    % rules, and may call even a static function, its address escaped.
    (   Type = func(Ret, _, _), holds_vec(Ret, Env0, K), K \== 'a vector'
    ->  sema_error(Loc, 'a function returning ~w, or an aggregate holding one, is not supported', [K])
    ;   true
    ),
    catch(once(function_(Loc, Name, Type, DclType, Body, Env0, Env, Func)), bad(Why),
          sema_error(Loc, '~w uses a type nanofil does not support (~w)', [Name, Why])).

function_(Loc, Name, func(RetType, ParamTypes0, Variadic), DclType, Body,
         Env0, Env, [func(Sym, Linkage, RetClass, Params, Blocks), context(Sym, Records)]) :-
    lookup_ordinary(Env0, Name, fn(_, Sym, Linkage)),
    (   ParamTypes0 == unspecified
    ->  ParamTypes = []
    ;   ParamTypes = ParamTypes0
    ),
    (   zreturn_body(Body, Env0)
    ->  (   RetType == void -> RetClass = data
        ;   sema_error(Loc, 'zreturn in a function that does not return void is not supported', [])
        )
    ;   ret_class(Loc, RetType, Env0, RetClass)
    ),
    param_names(DclType, Names),
    param_mins(DclType, Env0, Mins),
    statement_expression_jumps(Body, Loc),
    bind_ordinary(enclosing(function), Name, Env0, FuncEnv),       % 6.4.2.2p1
    reflect_params(DclType, ParamTypes, FuncEnv, ParamEnv0),
    label_values(Body, ParamEnv0, ParamEnv),
    Ctx = ctx(Name, RetType, none, none, Loc),
    Lower = lowered_body(Loc, RetType, Variadic, Names, Mins, ParamTypes, Body, Ctx),
    call(Lower, ParamEnv, SretParams-Params0, State),
    append(SretParams, Params0, Params),
    State = st(EnvEnd, none, [], RevBlocks0, _, _, _, build(RevAllocs, _, _, RevRecords, _)),
    env_scope(Env0, Scope, _),
    env_restore(Scope, EnvEnd, Env),
    (   RetClass == data -> maplist(data_return, RevBlocks0, RevBlocks)
    ;   RevBlocks = RevBlocks0
    ),
    reverse(RevBlocks, [block(start, [], Insts0, Jump)|Rest]),
    reverse(RevAllocs, Allocs),
    append(Allocs, Insts0, Insts),
    maplist(context_block, [block(start, [], Insts, Jump)|Rest], Blocks, Sites0),
    append(Sites0, Sites), reverse(RevRecords, RawRecords),
    exclude(is_hint, RawRecords, Origins),
    findall(T-H, member(hint(T, H), RawRecords), HintPairs), list_to_assoc(HintPairs, Hints),
    findall(S-Os, member(site(S, Os), Sites), SitePairs), list_to_assoc(SitePairs, SiteMap),
    findall(value(T, Hint, Os),
            ( ( member(param(_, tmp(T)), Params), Os = [0]
              ; member(block(L, Phis, Is, _), Blocks),
                ( member(phi(tmp(T), _, _), Phis), get_assoc(phi(T), SiteMap, Os)
                ; nth0(I, Is, Inst), inst_def(Inst, T),
                  get_assoc(inst(L, I), SiteMap, Os) ) ),
              ( get_assoc(T, Hints, H) -> Hint = H ; Hint = none ) ), Values),
    append([Origins, Values, Sites], Records).

is_hint(hint(_, _)).

/* Fil-C's zargs() is the function's entry argument snapshot, the one
   va_start's cursor points into, at offset 0; zreturn(P) returns the
   words P points at as the call's result. A function that calls
   zreturn has the IR return class data (ir.pl), which needs the generic
   entry, and its other returns return no words, a null P
   (docs/zsys.md). */
zreturn_body(Body, Env) :-
    lookup_ordinary(Env, zreturn, fn(_, zreturn, _)),
    body_identifier(Body, zreturn), !.

data_return(block(L, Ps, Is, from(Os, ret)), block(L, Ps, Is, from(Os, ret(const(0))))) :- !.
data_return(B, B).

% lowered_body(...)(+ParamEnv, -Params, -State): the function's body
% lowered from ParamEnv.
lowered_body(Loc, RetType, Variadic, Names, Mins, ParamTypes, Body, Ctx,
             ParamEnv, SretParams-Params0, State) :-
    source_location(Loc, SourceLoc),
    empty_assoc(Empty),
    State0 = st(ParamEnv, cur(start, []), [], [], 0, Labels, [],
                build([], [0], 1, [origin(0, SourceLoc, statement(function), [])],
                      index(Empty, Empty, SourceLoc))),
    empty_assoc(Labels),
    phrase(( sret_param(RetType, SretParams),
             params(Names, Mins, ParamTypes, Ctx, Params00),
             { length(SretParams, NSret) },
             pad_params(Params00, NSret, Params0),
             variadic_entry(Variadic, RetType-ParamTypes, SretParams, Params0),
             vm_params(Names, ParamTypes, Ctx),
             stmt(Body, Ctx),
             fall_off(RetType),
             computed_dispatch,
             vm_jumps
           ),
           [State0], [State]).

context_block(block(L, Ps0, Is0, from(Os, J)), block(L, Ps, Is, J), Rs) :-
    maplist(context_phi, Ps0, Ps, PRs),
    context_insts(Is0, L, 0, Is, IRs),
    append([PRs, IRs, [site(jump(L), Os)]], Rs).
context_phi(from(Os, P), P, site(phi(T), Os)) :- P = phi(tmp(T), _, _).
context_insts([], _, _, [], []).
context_insts([from(Os, I)|Is0], L, N, [I|Is], [site(inst(L, N), Os)|Rs]) :-
    N1 is N + 1, context_insts(Is0, L, N1, Is, Rs).

% variadic_entry(+Variadic, +Types, +Sret, +Params)//: a variadic
% function takes the entry snapshot, a cursor past its fixed words. So
% does a function with a byval parameter, one whose parameters or
% result clang passes outside the fast signature (generic_only_type/2),
% or one of more than 16 words, which has no fast signature, unbound: the snapshot makes it
% generic-only, as clang makes it, and the packet it promotes to the
% heap holds the byval words, each pointer word with its capability.
variadic_entry(variadic, _, Sret, Params) -->
    { append(Sret, Params, All), length(All, N), Off is 8 * N },
    bind(builtin(va_args), tmp(va_args)),
    emit(let(tmp(va_args), p, va_args, [const(Off)])).
variadic_entry(fixed, RetType-Types, Sret, Params) -->
    env(Env),
    (   { (   member(Type, Types), abi_memory(Type), generic_only_type(Type, Env)
          ;   memtype(RetType), float_pair_type(RetType, Env)
          ;   x87_type(RetType, Env)
          ;   append(Sret, Params, All), length(All, NW), NW > 16
          ) }
    ->  { append(Sret, Params, All), length(All, N), Off is 8 * N },
        emit(let(tmp(va_args), p, va_args, [const(Off)]))
    ;   []
    ).

% ret_class(+Loc, +RetType, +Env, -Class): Class is the IR return class
% of a function returning RetType.
ret_class(_, void, _, void) :- !.
ret_class(_, ldouble, _, tuple([l, l])) :- !.
ret_class(Loc, Type, _, _) :-
    complex_type(Type, ldouble), !,
    sema_error(Loc, 'returning _Complex long double is not supported yet', []).
ret_class(_, Type, _, Class) :-
    type_class(Type, Class), !.
ret_class(Loc, Type, Env, Class) :-
    memtype(Type),
    !,
    ret_shape(Type, Env, Loc, Shape),
    (   Shape = words([eb(_, _, K0)]) -> Class = K0
    ;   Shape = words([eb(_, _, K1), eb(_, _, K2)]) -> Class = tuple([K1, K2])
    ;   Class = void
    ).
ret_class(Loc, Type, _, _) :-
    sema_error(Loc, 'returning ~w is not supported yet', [Type]).

% sret_param(+RetType, -Params)//: Params are the hidden parameters of a
% function returning RetType. A struct over 16 bytes is returned through
% a pointer the caller passes first, as clang does; the function itself
% returns nothing.
sret_param(RetType, Params) -->
    env(Env),
    (   { memtype(RetType), ret_shape(RetType, Env, unknown, sret) }
    ->  fresh(P),
        bind('%sret', sret(P)),
        { Params = [param(p, P)] }
    ;   { Params = [] }
    ).

% param_names(+DclType, -Names): Names are the parameter names, each
% some(Name) or none, from the function's own declarator: the outermost func, since declarator types
% are built outermost first.
param_names(func(_, unspecified), []) :- !.
param_names(func(_, params(Params, _)), Names) :-
    findall(Name, member(param(_, dcl(Name, _, _)), Params), Names).

% param_mins(+DclType, +Env, -Mins): each parameter's minimum alignment,
% its typedef's (inherited_alignment/4) or 1, as clang lays it out.
param_mins(func(_, unspecified), _, []) :- !.
param_mins(func(_, params(Params, _)), Env, Mins) :-
    findall(Min,
            ( member(param(Specs, dcl(_, Syntax, _)), Params),
              ( Syntax == base, inherited_alignment(Specs, base, Env, [align(Min)])
              -> true ; Min = 1 ) ),
            Mins).

% params(+Names, +Mins, +Types, +Ctx, -Params)//: Params are the IR parameters,
% and each named one is stored into a local. A struct or union comes in
% one word per eightbyte.
params([], _, [], _, []) --> [].
params([Name|Names], [Min|Mins], [Type|Types], Ctx, Params) -->
    { abi_memory(Type) },
    !,
    env(Env),
    { ctx_loc(Ctx, Loc), arg_words(Type, Env, Loc, Ebs) },
    fresh_params(Ebs, Params0, Values),
    su_param_local(Name, Type, Min, Ebs, Values),
    params(Names, Mins, Types, Ctx, Params1),
    { pad16_mark(Type, Env, Params0, Params2), append(Params2, Params1, Params) }.
params([Name|Names], [Min|Mins], [Type|Types], Ctx, [param(Class, P)|Params]) -->
    { ctx_loc(Ctx, Loc),
      supported(Type, Loc),
      (   type_class(Type, Class) -> true
      ;   sema_error(Loc, 'parameter of type ~w is not supported yet', [Type])
      ) },
    fresh(P),
    param_local(Name, Type, Min, P),
    params(Names, Mins, Types, Ctx, Params).

% su_param_local(+Name, +Type, +Min, +Ebs, +Values)// and
% param_local(+Name, +Type, +Min, +P)//: a named parameter of Type, which came
% in as the words Values (eightbytes Ebs) or the temporary P, is stored
% into a local it is bound to; an unnamed one is dropped.
su_param_local(none, _, _, _, _) --> [].
su_param_local(some(Name), Type, Min, Ebs, Values) -->
    local_slot(Type, Min, Addr),
    bind(Name, var(Addr, Type)),
    name_values(Values, Addr, piece),
    store_words(Ebs, Values, Addr).

param_local(none, _, _, _) --> [].
param_local(some(Name), Type, Min, P) -->
    local_slot(Type, Min, Addr),
    bind(Name, var(Addr, Type)),
    name_value(P, Addr, value),
    store_typed(Type, P, Addr).

% vm_params(+Names, +Types, +Ctx)//: on entry, the size expressions of
% each variably modified parameter are evaluated, in order, after every
% parameter is bound (C11 6.9.1p10); the parameter's binding then has
% the evaluated type.
vm_params([], [], _) --> [].
vm_params([Name|Names], [Type0|Types], Ctx) -->
    (   { Name = some(N), vm_type(Type0) }
    ->  env(Env),
        { lookup_ordinary(Env, N, var(Addr, _)) },
        realized(Type0, Type, Ctx),
        env(Env1), { bind_ordinary(N, var(Addr, Type), Env1, Env2) }, set_env(Env2)
    ;   []
    ),
    vm_params(Names, Types, Ctx).

% fresh_params(+Ebs, -Params, -Values)//: one fresh parameter per
% eightbyte; Values are their temporaries.
fresh_params([], [], []) --> [].
fresh_params([eb(_, _, Class)|Ebs], [param(Class, P)|Params], [P|Values]) -->
    fresh(P),
    fresh_params(Ebs, Params, Values).

% fall_off(+RetType)//: end the body; falling off the end returns as a
% bare return would.
fall_off(RetType) -->
    cur(Cur),
    cur_fall_off(Cur, RetType).

% cur_fall_off(+Cur, +RetType)//: the end of the body when Cur is the
% current block: nothing after a jump, else a bare return.
cur_fall_off(none, _) --> [].
cur_fall_off(cur(_, _), RetType) --> zero_ret(RetType).

% zero_ret(+RetType)//: return without a value (zero, if the function
% has a result).
zero_ret(RetType) -->
    env(Env),
    (   { RetType == void } -> term(ret)
    ;   { RetType == ldouble } -> term(rets([const(0), const(0)]))
    ;   { memtype(RetType), ret_shape(RetType, Env, unknown, Shape) }
    ->  (   { Shape = words([_, _]) } -> term(rets([const(0), const(0)]))
        ;   { Shape = words(_) } -> term(ret(const(0)))
        ;   term(ret)
        )
    ;   term(ret(const(0)))
    ).

%% State primitives

% state(-S)//: S is the state. state(-S0, +S)//: the state is S0 and
% becomes S. The semicontext of the one-element state list.
state(S), [S] --> [S].

state(S0, S), [S] --> [S0].

% Metadata has its own counter; it never consumes a temporary or label.
build_state(B0, B) -->
    state(st(E, C, Is, Bs, N, Ls, Cs, B0), st(E, C, Is, Bs, N, Ls, Cs, B)).
active_origins(Os) --> build_state(build(A, Os, N, R, X), build(A, Os, N, R, X)).
metadata(Index) --> build_state(build(A, Os, N, R, Index), build(A, Os, N, R, Index)).
record(R) -->
    build_state(build(A, Os, N, Rs, X0), build(A, Os, N, [R|Rs], X)),
    { indexed_record(R, X0, X) }.

indexed_record(binding(Id, Name, T, Loc), index(B0, H, O), index(B, H, O)) :- !,
    put_assoc(Id, B0, binding(Id, Name, T, Loc), B).
indexed_record(hint(T, Hint), index(B, H0, O), index(B, H, O)) :- !,
    put_assoc(T, H0, Hint, H).
indexed_record(origin(_, _, _, _), X, X).

% The index's third part is the location of the active origin, the only
% one a binding asks for; an assoc of every origin's (half a million in
% SQLite) was a sixth of lowering. enter_origin//3 gives the parent's
% origins and location, which restore_origin//1 makes active again.
enter_origin(Loc0, Description, saved(Parent, ParentLoc)) -->
    build_state(build(A, Parent, N, Rs, index(B, H, ParentLoc)),
                build(A, [N], Next, Rs, index(B, H, Loc))),
    { Next is N + 1, source_location(Loc0, Loc) },
    record(origin(N, Loc, Description, Parent)).
restore_origin(saved(Os, Loc)) -->
    build_state(build(A, _, N, Rs, index(B, H, _)), build(A, Os, N, Rs, index(B, H, Loc))).
source_location(F:L, at(F, L)) :- !.
source_location(_, none).

binding_context(Name, var(tmp(B), _)) --> !,
    env(Env), metadata(index(_, _, Loc)),
    { expression_type(id(Name), Env, T) },
    record(binding(B, Name, T, Loc)), name_value(tmp(B), tmp(B), address).
binding_context(Name, gvar(_, Sym, _, _)) --> !,
    env(Env), metadata(index(Bindings, _, _)),
    ( { get_assoc(global(Sym), Bindings, _) } -> []
    ; { expression_type(id(Name), Env, T) },
      record(binding(global(Sym), Name, T, none)) ).
binding_context(_, _) --> [].

name_values([], _, _) --> [].
name_values([V|Vs], B, Role) --> name_value(V, B, Role), name_values(Vs, B, Role).
name_value(tmp(T), tmp(B), Role) --> !,
    metadata(index(Bindings, Hints, _)),
    ( { address_binding(B, Bindings, Hints, Id), \+ get_assoc(T, Hints, _) }
    -> record(hint(T, named(Id, Role)))
    ; [] ).
name_value(_, _, _) --> [].

address_binding(B, Bindings, Hints, Id) :-
    ( get_assoc(B, Bindings, _) -> Id = B ; get_assoc(B, Hints, named(Id, address)) ).

stored_name(store(W, V, Addr)) --> !, access_name(store(W), V, Addr).
stored_name(let(V, K, load(Op), [Addr])) --> !, access_name(load(K, Op), V, Addr).
stored_name(_) --> [].

% A zero-offset field or partial access is not the whole C object.
access_name(Access, V, tmp(A)) --> !,
    metadata(index(Bs, Hs, _)),
    ( { address_binding(A, Bs, Hs, B), get_assoc(B, Bs, binding(_, _, T, _)),
        unqualified(T, U), scalar_access(Access, U) }
    -> name_value(V, tmp(A), value)
    ; [] ).
access_name(_, _, _) --> [].
scalar_access(store(W), T) :- store_width(T, W).
scalar_access(load(K, Op), T) :- load_op(T, K, Op).

typed_origin(X, Ctx, Parent) -->
    env(Env),
    { X =.. [Category, Type, Node], ctx_loc(Ctx, Loc),
      shallow_node(Node, Env, Form),
      ( ground(Type) -> Description = typed(Category, Type, Form)
      ; Description = generated(lower, Form) ) },
    enter_origin(Loc, Description, Parent).

% Keep the operation and resolved binding, not recursive typed trees.
shallow_node(id(Name), Env, binding(B)) :-
    lookup_ordinary(Env, Name, var(tmp(B), _)), !.
shallow_node(id(Name), Env, binding(global(Sym))) :-
    lookup_ordinary(Env, Name, gvar(_, Sym, _, _)), !.
shallow_node(Node, _, Form) :-
    Node =.. [Op|Args], include(atomic, Args, Atoms), Form =.. [Op|Atoms].

result_name(val(_, load(obj(_, id(Name)))), v(V, _)) --> !,
    env(Env),
    ( { lookup_ordinary(Env, Name, var(Addr, _)) } -> name_value(V, Addr, value) ; [] ).
result_name(_, _) --> [].

% Readers (cur//1, env//1, cases//1) leave the state as it is; set_*//1
% replace one field; fresh//1 and label//1 take the next number.

cur(Cur) --> state(st(_, Cur, _, _, _, _, _, _)).

%! env(-Env)// is det.
%
%  Env is the lowering state's semantic environment (c_types.pl's
%  e/4); set_env//1 replaces it. The state is st(Env, Cur, Insts,
%  Blocks, N, Labels, Cases, Build), the header comment's table.
env(Env) --> state(st(Env, _, _, _, _, _, _, _)).

set_env(Env) -->
    state(st(_, Cur, Insts, Blocks, N, Labels, Cases, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)).

bind(Name, Value) -->
    env(Env0),
    { bind_ordinary(Name, Value, Env0, Env) },
    set_env(Env),
    binding_context(Name, Value).

fresh(tmp(Temp)) -->
    state(st(Env, Cur, Insts, Blocks, N0, Labels, Cases, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)),
    { N is N0 + 1,
      number_codes(N0, Cs), atom_codes(Temp, [0'v|Cs]) }.

label(Label) -->
    state(st(Env, Cur, Insts, Blocks, N0, Labels, Cases, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)),
    { N is N0 + 1,
      number_codes(N0, Cs), atom_codes(Label, [0'L|Cs]) }.

% ensure_live//: make sure there is a current block, opening an
% unreachable one after a jump.
ensure_live -->
    cur(Cur),
    cur_live(Cur).

% cur_live(+Cur)//: the current block is Cur, or a new one if Cur is
% none.
cur_live(none) --> label(Label), set_cur(cur(Label, [])).
cur_live(cur(_, _)) --> [].

set_cur(Cur) -->
    state(st(Env, _, Insts, Blocks, N, Labels, Cases, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)).

% emit(+Inst)//: append Inst with its active typed origin. These private
% wrappers disappear before c_module/2 returns; they are never IR.
emit(Inst) --> ensure_live, stored_name(Inst), active_origins(Os), push_inst(from(Os, Inst)).

push_inst(Inst) -->
    state(st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs),
          st(Env, Cur, [Inst|Insts], Blocks, N, Labels, Cases, Allocs)).

% term(+Jump)//: end the current block with Jump.
term(Jump) --> ensure_live, close_block(Jump).

close_block(Jump) -->
    active_origins(Os),
    state(st(Env, cur(Label, Phis), Insts, Blocks, N, Labels, Cases, Allocs),
          st(Env, none, [], [block(Label, Phis, BlockInsts, from(Os, Jump))|Blocks],
             N, Labels, Cases, Allocs)),
    { reverse(Insts, BlockInsts) }.

% start(+Label)//: begin block Label, falling through from a live
% current block.
start(Label) -->
    cur(Cur),
    cur_fallthrough(Cur, Label),
    set_cur(cur(Label, [])).

% cur_fallthrough(+Cur, +Label)//: a live current block Cur ends with a
% jump to Label; after a jump (none) there is nothing to end.
cur_fallthrough(none, _) --> [].
cur_fallthrough(cur(_, _), Label) --> term(goto(Label)).

% start_phi(+Label, +Phis)//: begin block Label, reached only by jumps.
start_phi(Label, Phis) -->
    active_origins(Os), { maplist(from_origins(Os), Phis, Located) },
    set_cur(cur(Label, Located)).

from_origins(Os, I, from(Os, I)).

% here(-Label)//: Label is the current block's label.
here(Label) --> ensure_live, cur(cur(Label, _)).

add_alloc(Inst) -->
    build_state(build(As, Os, N, Rs, X), build([from(Os, Inst)|As], Os, N, Rs, X)).

cases(Cases) --> state(st(_, _, _, _, _, _, Cases, _)).

set_cases(Cases) -->
    state(st(Env, Cur, Insts, Blocks, N, Labels, _, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)).

% goto_label(+Name, -Label)//: Label is the IR label of C label Name,
% made on first use.
goto_label(Name, Label) -->
    state(st(Env, Cur, Insts, Blocks, N0, Labels0, Cases, Allocs),
          st(Env, Cur, Insts, Blocks, N, Labels, Cases, Allocs)),
    {   get_assoc(Name, Labels0, Label)
    ->  N = N0, Labels = Labels0
    ;   N is N0 + 1,
        format(atom(Label), 'L~w', [N0]),
        put_assoc(Name, Labels0, Label, Labels)
    }.

% let(+Class, +Op, +Args, -Dest)//: emit an instruction into Dest, a
% fresh temporary.
let(Class, Op, Args, Dest) -->
    fresh(Dest),
    emit(let(Dest, Class, Op, Args)).

% vla_slot(+Type, +Min, +Ctx, -Addr)//: Addr points at a new object of the
% variable length array Type, allocated where its declaration is
% reached, with its length as evaluated then (C11 6.2.4p7, 6.7.6.2p5),
% aligned to Min at least.
vla_slot(Type, Min, Ctx, Addr) -->
    extent(Type, Ctx, Size),
    env(Env),
    { element_type(Type, Elem),
      catch(type_size_align(Elem, Env, _, Align0), bad(Why), throw(nanofil_error(Why))),
      Align is max(4, max(Min, Align0)) },
    let(p, alloc(Align), [Size], Addr).

qualified_with(qualified(Qs, _), Q) :- memberchk(Q, Qs).

% atomic_or_volatile(+T): an object of qualified type T is loaded
% atomically if it is a pointer: _Atomic, or volatile as Fil-C has it.
atomic_or_volatile(T) :- atomic_qualified(T), !.
atomic_or_volatile(T) :- qualified_with(T, volatile).

% element_type(+Type, -Elem): Elem is the innermost element type of
% array Type, or Type itself.
element_type(array(T, _), E) :- !, element_type(T, E).
element_type(T, T).

% local_slot(+Type, -Addr)//: Addr points at a new local object of
% Type, an alloc in the entry block; local_slot(+Type, +Min, -Addr)//
% aligns it to Min at least.
local_slot(Type, Addr) --> local_slot(Type, 1, Addr).
local_slot(Type, Min, Addr) -->
    env(Env),
    { catch(type_size_align(Type, Env, Size0, Align0), bad(Why),
            throw(nanofil_error(Why))),
      Align is max(4, max(Align0, Min)),
      Size is max(Size0, 1) },
    fresh(Addr),
    add_alloc(let(Addr, p, alloc(Align), [const(Size)])).

%% Context

ctx_loc(ctx(_, _, _, _, Loc), Loc).

ctx_at(ctx(Func, Ret, Break, Cont, _), Loc, ctx(Func, Ret, Break, Cont, Loc)).

% loop_ctx(+Ctx0, +LBreak, +LCont, -Ctx), switch_ctx(+Ctx0, +LBreak,
% -Ctx): Ctx is Ctx0 inside a loop or switch whose break jumps to
% LBreak and continue to LCont.
loop_ctx(ctx(Func, Ret, _, _, Loc), LBreak, LCont,
         ctx(Func, Ret, some(LBreak), some(LCont), Loc)).

switch_ctx(ctx(Func, Ret, _, Cont, Loc), LBreak,
           ctx(Func, Ret, some(LBreak), Cont, Loc)).

%% Statements

% A lexical prepass gives each statement-expression boundary its AST path.
% Gotos may stay inside or leave boundaries, never enter one (including a
% sibling). Case dispatch must originate inside the same boundary. Keeping
% this separate from emission also checks forward gotos and unevaluated code.
% It also refuses a label defined twice in the function (6.8.1p3), as
% clang does, at the second definition (GNU local labels have names of
% their own by then, c_parse's local_labels//1).
statement_expression_jumps(Body, Loc) :-
    phrase(jump_regions(Body, [], [], [], Loc), Events),
    findall(Name-LLoc, member(label_region(Name, _, LLoc), Events), Defs),
    (   append(_, [Name-_|Later], Defs), memberchk(Name-Again, Later)
    ->  sema_error(Again, 'redefinition of label ~w', [Name])
    ;   true
    ),
    maplist(check_jump_region(Events), Events).

check_jump_region(Events, jump(Name, From, Loc)) :- !,
    (   member(label_region(Name, To, _), Events),
        \+ append(_, To, From)
    ->  sema_error(Loc, 'goto into a statement expression is not allowed', [])
    ;   true
    ).
check_jump_region(_, _).

% Visit leaves before matching compound shapes: on Trealla an atom built
% by atom_chars/2 (e.g. the field name "label") can unify with label/2.
% Recursing into its unbound "body" would then grow regions indefinitely.
jump_regions(Term, _, _, _, _) --> { atomic(Term) }, !.
jump_regions(at(Loc, Term), Path, Regions, Switch, _) --> !,
    jump_regions(Term, Path, Regions, Switch, Loc).
jump_regions(stmtexpr(Block), Path, Regions, Switch, Loc) --> !,
    jump_regions(Block, [0|Path], [Path|Regions], Switch, Loc).
jump_regions(label(Name, Body), Path, Regions, Switch, Loc) --> !,
    [label_region(Name, Regions, Loc)],
    jump_regions(Body, [0|Path], Regions, Switch, Loc).
jump_regions(goto(Name), _, Regions, _, Loc) --> !,
    [jump(Name, Regions, Loc)].
jump_regions(switch(Expr, Body), Path, Regions, Switch, Loc) --> !,
    jump_regions(Expr, [0|Path], Regions, Switch, Loc),
    jump_regions(Body, [1|Path], Regions, Regions, Loc).
jump_regions(case(Expr, Body), Path, Regions, Switch, Loc) --> !,
    { check_case_region(Regions, Switch, Loc) },
    jump_regions(Expr, [0|Path], Regions, Switch, Loc),
    jump_regions(Body, [1|Path], Regions, Switch, Loc).
jump_regions(default(Body), Path, Regions, Switch, Loc) --> !,
    { check_case_region(Regions, Switch, Loc) },
    jump_regions(Body, [0|Path], Regions, Switch, Loc).
jump_regions(Term, Path, Regions, Switch, Loc) -->
    (   { compound(Term), Term =.. [_|Args] }
    ->  jump_region_args(Args, 0, Path, Regions, Switch, Loc)
    ;   []
    ).

jump_region_args([], _, _, _, _, _) --> [].
jump_region_args([Arg|Args], I, Path, Regions, Switch, Loc) -->
    jump_regions(Arg, [I|Path], Regions, Switch, Loc),
    { J is I + 1 },
    jump_region_args(Args, J, Path, Regions, Switch, Loc).

check_case_region(Regions, Switch, Loc) :-
    (   Regions == Switch -> true
    ;   sema_error(Loc, 'switch dispatch into a statement expression is not allowed', [])
    ).

%! stmt(+Stmt, +Ctx)// is det.
%
%  Lowers statement Stmt, an at(Loc, S) term, in context Ctx; stmt_//2
%  lowers S itself, and an origin record ties its instructions to Loc.
%  Lowering a statement is deterministic: committing to it keeps the
%  choicepoints of a large function (sqlite3WhereCodeOneLoopStart) from
%  holding every earlier state alive.
stmt(Stmt, Ctx, S0, S) :- once(stmt_at(Stmt, Ctx, S0, S)).

stmt_at(at(Loc, Stmt), Ctx0) -->
    { ctx_at(Ctx0, Loc, Ctx), functor(Stmt, Kind, _) },
    enter_origin(Loc, statement(Kind), Parent),
    stmt_(Stmt, Ctx), restore_origin(Parent).

% Declaration and loop helpers update the enclosing source context.
located(Kind, Loc) --> enter_origin(Loc, statement(Kind), _).

% loop_located(+Ctx)//: a loop's condition or step, in a block of its
% own after the body, is at the loop statement's location.
loop_located(Ctx) --> { ctx_loc(Ctx, Loc) }, located(loop, Loc).

stmt_(block(Items), Ctx) -->
    save_scope(Scope), env(Env), { cleanup_keys(Env, Outer) },
    items(Items, Ctx),
    scope_cleanups(Outer),
    restore_scope(Scope).
stmt_(null, _) --> [].
/* An asm whose template is blank, as filcc's handleInlineAsm counts it,
   emits no instruction, so it leaves every operand as it was; its
   operands are only evaluated (asm_outputs//2, asm_inputs//2): "+r"
   reads and writes back the same value, a pointer's capability
   included, "=r" writes an unspecified value, which leaving the object
   unchanged is, unless an input of its type is tied to it ("0"), whose
   value it then receives (ell's DO_NOT_OPTIMIZE), memory-class operands of any complete type are neither
   read nor written, and inputs are evaluated, an "r" pointer input too
   (libgcrypt's wipememory, `asm volatile("\\n" :: "r"(p) : "memory")`;
   filcc passes the pointer's address and the blank asm uses nothing). These are libgcrypt's,
   xxhash's and elfutils' optimization barriers. "x" (an SSE register)
   and "t" or "f" (the x87 stack) on any floating type are register
   operands like "r", as glibc's math_opt_barrier and math_force_eval
   use them. A "memory" or
   "cc" clobber needs nothing: no pass of nanofil keeps a value of
   escaped memory across an instruction (promote takes only locals
   whose address does not escape, copy and the backend's caches only
   temporaries), so every access stays in program order as across a
   call. "=r" on a pointer, another constraint or clobber, and asm goto
   are refused. */
stmt_(asm_empty(Outs, Ins, Clobbers, Goto), Ctx) --> !,
    { ctx_loc(Ctx, Loc),
      (   Goto == goto
      ->  sema_error(Loc, 'asm goto is not supported', [])
      ;   true
      ),
      forall(member(C, Clobbers),
             (   memberchk(C, [memory, cc]) -> true
             ;   sema_error(Loc, 'an asm clobber other than "memory" or "cc" is not supported (~w)', [C])
             )) },
    asm_outputs(Outs, Ctx, Places),
    asm_inputs(Ins, Outs-Places, Ctx, Ties),
    asm_ties(Ties).

/* Any other asm runs instructions nanofil cannot check. filcc's
   handleInlineAsm compiles some of them to a run-time error and passes
   the rest through after validateSafeInlineAsm; nanofil passes none
   through. Where filcc certainly refuses, nanofil calls zsafety_error
   with filcc's message up to its colon (filcc follows it with the
   call's LLVM IR, whose attribute and metadata numbers nanofil has no
   counterpart for; it uses the template), so a program that never runs
   the asm, such as GLib's G_BREAKPOINT behind a debug flag, behaves as
   under filcc. A fixed-register instruction (cpuid, xgetbv, rdtsc,
   rdtscp, lfence, sfence, pause, mfence) is lowered to asm_fixed or
   fence (docs/asm-fixed.md); everywhere else, where filcc may accept
   the asm, nanofil refuses it at compile time (asm_runtime_reason/6). */
stmt_(asm(Template, Outs, Ins, Clobbers, Goto), Ctx) --> !,
    env(Env0),
    { ctx_loc(Ctx, Loc),
      maplist(asm_operand(out, Env0, Loc), Outs, OutKs),
      maplist(asm_operand(in, Env0, Loc), Ins, InKs),
      atom_codes(T, Template) },
    (   { asm_runtime_reason(Goto, OutKs, InKs, Clobbers, Template, Reason) }
    ->  { format(codes(Msg), 'cannot handle inline asm (~w): ~w', [Reason, T]),
          new_literal(Msg, Sym, Env0, Env) },
        set_env(Env),
        foldl(asm_operand_effects(Ctx), Outs, OutKs),
        foldl(asm_operand_effects(Ctx), Ins, InKs),
        let(p, copy, [global(Sym)], Addr),
        emit(call(void, global(zsafety_error), [arg(p, Addr)]))
    ;   { Goto \== goto,
          asm_fixed_form(Template, Outs, Ins, OutKs, InKs, Clobbers, Env0, M, OutRegs, InRegs) }
    ->  asm_fixed_lowered(M, Outs, OutRegs, Ins, InRegs, Ctx)
    ;   { sema_error(Loc, 'inline asm "~w" is not supported: nanofil cannot check its instructions', [T]) }
    ).

% An asm with a memory operand passes a pointer to code that nothing
% checks. clang's Fil-C compiles it to a run-time error, which a program
% reaches only if it runs the asm (gnulib's x87 control-word accesses in
% fpucw.h, under long double printf); nanofil calls zsafety_error alike
% (docs/abi-findings.md, *Inline asm*). Any other asm is refused.
stmt_(unsupported_asm(memory(Template)), _) --> !,
    { atom_codes(T, Template),
      format(codes(Msg), 'cannot handle inline asm (inline assembly with pointer argument is not supported): ~w', [T]) },
    env(Env0),
    { new_literal(Msg, Sym, Env0, Env) },
    set_env(Env),
    let(p, copy, [global(Sym)], Addr),
    emit(call(void, global(zsafety_error), [arg(p, Addr)])).
stmt_(unsupported_asm(_), Ctx) -->
    { ctx_loc(Ctx, Loc),
      sema_error(Loc, 'inline asm is not supported, except the empty barrier asm volatile("" ::: "memory")', []) }.
stmt_(expr(Expr), Ctx) --> judged_rval(Expr, Ctx, _).
stmt_(if(Cond, Then, Else), Ctx) -->
    judged(Cond, Ctx),
    label(LThen), label(LElse), label(LJoin),
    cond_jump(Cond, Ctx, LThen, LElse),
    start(LThen), stmt(Then, Ctx), term(goto(LJoin)),
    start(LElse), ( { Else == none } -> [] ; stmt(Else, Ctx) ),
    start(LJoin).
stmt_(while(Cond, Body), Ctx) -->
    label(LCond), label(LBody), label(LEnd), cleanup_targets([LEnd, LCond]),
    start(LCond), loop_located(Ctx), judged(Cond, Ctx),
    cond_jump(Cond, Ctx, LBody, LEnd),
    start(LBody),
    { loop_ctx(Ctx, LEnd, LCond, BodyCtx) },
    stmt(Body, BodyCtx),
    term(goto(LCond)),
    start(LEnd).
stmt_(do(Body, Cond), Ctx) -->
    label(LBody), label(LCond), label(LEnd), cleanup_targets([LEnd, LCond]),
    start(LBody),
    { loop_ctx(Ctx, LEnd, LCond, BodyCtx) },
    stmt(Body, BodyCtx),
    start(LCond), loop_located(Ctx), judged(Cond, Ctx),
    cond_jump(Cond, Ctx, LBody, LEnd),
    start(LEnd).
stmt_(for(Init, Cond, Step, Body), Ctx) -->
    save_scope(Scope), env(Env0), { cleanup_keys(Env0, Outer) },
    (   { Init == none } -> []
    ;   { Init = expr(InitExpr) } -> judged_rval(InitExpr, Ctx, _)
    ;   item(Init, Ctx)
    ),
    label(LCond), label(LBody), label(LStep), label(LEnd),
    cleanup_targets([LEnd, LStep]),
    start(LCond), loop_located(Ctx),
    (   { Cond == none } -> term(goto(LBody))
    ;   judged(Cond, Ctx), cond_jump(Cond, Ctx, LBody, LEnd)
    ),
    start(LBody),
    { loop_ctx(Ctx, LEnd, LStep, BodyCtx) },
    stmt(Body, BodyCtx),
    start(LStep), loop_located(Ctx),
    ( { Step == none } -> [] ; judged_rval(Step, Ctx, _) ),
    term(goto(LCond)),
    start(LEnd),
    scope_cleanups(Outer),
    restore_scope(Scope).
stmt_(switch(Expr, Body), Ctx) -->
    judged_rval(Expr, Ctx, Value0),
    { Value0 = v(_, Type0), ctx_loc(Ctx, Loc) },
    {   int_type(Type0) -> integer_promotion(Type0, Type)
    ;   sema_error(Loc, 'switch on a non-integer', [])
    },
    convert(Value0, Type, v(Value, _)),
    label(LDispatch), label(LEnd), cleanup_targets([LEnd]),
    term(goto(LDispatch)),
    cases(Outer), set_cases([]),
    { switch_ctx(Ctx, LEnd, BodyCtx) },
    env(Env0),
    { vm_scopes(Env0, Scopes),
      ( lookup_ordinary(Env0, 'vm.switch', OuterScopes) -> true ; OuterScopes = [] ),
      bind_ordinary('vm.switch', Scopes, Env0, Env1) },
    set_env(Env1),
    stmt(Body, BodyCtx),
    env(Env2), { bind_ordinary('vm.switch', OuterScopes, Env2, Env3) }, set_env(Env3),
    term(goto(LEnd)),
    cases(Cases0), set_cases(Outer),
    { reverse(Cases0, Cases), distinct_cases(Cases, Type, Loc) },
    start(LDispatch), dispatch(Cases, Value, Type, LEnd),
    start(LEnd).
stmt_(case(Expr, Body), Ctx) -->
    env(Env),
    { ctx_loc(Ctx, Loc), case_values(Expr, Env, Loc, Values) },
    vm_case(Ctx),
    label(Label), start(Label),
    cases(Cases0),
    {   Values = range(L, H) -> New = [range(L, H, Label)]
    ;   findall(case(V, Label), member(V, Values), New0), reverse(New0, New)
    },
    { append(New, Cases0, Cases) },
    set_cases(Cases),
    stmt(Body, Ctx).
stmt_(default(Body), Ctx) -->
    vm_case(Ctx),
    label(Label), start(Label),
    cases(Cases), set_cases([default(Label)|Cases]),
    stmt(Body, Ctx).
stmt_(break, ctx(_, _, Break, _, Loc)) -->
    jump_cleanups(Break),
    target_jump(Break, Loc, 'break outside a loop or switch').
stmt_(continue, ctx(_, _, _, Cont, Loc)) -->
    jump_cleanups(Cont),
    target_jump(Cont, Loc, 'continue outside a loop').
stmt_(return(none), Ctx) -->
    { Ctx = ctx(_, RetType, _, _, _) },
    env(Env), { cleanup_keys(Env, Ks) }, run_cleanups(Ks),
    zero_ret(RetType).
stmt_(return(Expr), Ctx) -->
    { Expr \== none, Ctx = ctx(_, RetType, _, _, Loc) },
    judged_rval(Expr, Ctx, Value0),
    env(Env), { cleanup_keys(Env, Ks) },
    returned_cleanup_var(Expr, RetType, Ks, Loc),
    (   { RetType == void } -> run_cleanups(Ks), term(ret)
    ;   { abi_memory(RetType) }
    ->  assign_convert(Expr, Value0, RetType, Loc, v(V, _)),
        abi_source(RetType, V, Addr0),
        return_cleanups(RetType, Addr0, Addr),
        return_struct(RetType, Addr, Loc)
    ;   assign_convert(Expr, Value0, RetType, Loc, v(Value, _)),
        run_cleanups(Ks),
        term(ret(Value))
    ).
stmt_(goto(Name), Ctx) -->
    { ctx_loc(Ctx, Loc) },
    vm_goto(Name, Loc),
    goto_label(Name, Label),
    goto_cleanups(Name, Label, Target),
    term(goto(Target)).
% GNU goto *E: E is one of the function's label values (c_types'
% label_value/3), the label's number. Every goto * of the function
% stores it in one local and jumps to the function's single dispatch
% block (computed_dispatch//0), so an interpreter's many gotos share
% one search.
stmt_(computed_goto(E), Ctx) -->
    rval(E, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    (   { V0 = v(_, ptr(_)) } -> []
    ;   { sema_error(Loc, 'goto * of a non-pointer', []) }
    ),
    convert(V0, ulong, v(X, _)),
    env(Env), { cleanup_keys(Env, Ks) },
    (   { Ks == [] } -> []
    ;   { sema_error(Loc, 'goto * in the scope of a variable with a cleanup attribute is not supported', []) }
    ),
    % Each address-taken label is a target of this goto, from the
    % scopes open here (alsa-lib's goto * among labels inside a VLA's
    % scope), not from the dispatch block's.
    { ( lookup_ordinary(Env, 'labels.taken', Targets) -> true ; Targets = [] ) },
    foldl(vm_goto_from(Loc), Targets),
    state(st(_, _, _, _, _, Labels0, _, _)),
    (   { get_assoc(computed(goto), Labels0, dispatch(LDispatch, Slot, _)) } -> []
    ;   label(LDispatch), local_slot(ulong, Slot),
        state(st(E1, C1, I1, B1, N1, Labels1, Cs1, A1),
              st(E1, C1, I1, B1, N1, Labels2, Cs1, A1)),
        { put_assoc(computed(goto), Labels1, dispatch(LDispatch, Slot, Loc), Labels2) }
    ),
    store_typed(ulong, X, Slot),
    term(goto(LDispatch)).
stmt_(label(Name, Body), Ctx) -->
    vm_label(label(Name)),
    goto_label(Name, Label),
    label_cleanups(Name, Label),
    start(Label),
    stmt(Body, Ctx).
stmt_(decl(Loc, Specs, Inits), Ctx) -->
    item(decl(Loc, Specs, Inits), Ctx).

% asm_operand_effects(+Ctx, +Op, +Kind)//: evaluate an operand of an asm
% that traps, as clang does before the trap: an output's or memory
% operand's lvalue, an input's value.
asm_operand_effects(Ctx, op(C, E), K-C) -->
    (   { K == mem ; sub_atom(C, 0, _, _, '=') ; sub_atom(C, 0, _, _, '+') }
    ->  env(Env), { ctx_loc(Ctx, Loc), elaborate(E, Env, Loc, X) }, place(X, Ctx, _)
    ;   judged_rval(E, Ctx, _)
    ).

% asm_outputs(+Ops, +Ctx, -Places)//, asm_inputs(+Ops, +Outs-Places,
% +Ctx, -Ties)//: a blank asm's operands (stmt_//2's asm_empty), Places
% the outputs' lvalues and Ties the T-V-Addr stores of the values of
% inputs tied to outputs, made after every input is evaluated.
asm_outputs([], _, []) --> [].
asm_outputs([op(C, E)|Os], Ctx, [P|Ps]) -->
    { ctx_loc(Ctx, Loc),
      (   memberchk(C, ['+r', '=r']) -> Class = reg
      ;   asm_float_reg(C, Class) -> true
      ;   memberchk(C, ['=m', '+m', '=mr', '+mr', '=rm', '+rm', '=g', '+g']) -> Class = mem
      ;   sema_error(Loc, 'the asm output constraint "~w" is not supported', [C])
      ) },
    env(Env),
    { elaborate(E, Env, Loc, X) },
    place(X, Ctx, P),
    { (   P = lv(_, T0), unqualified(T0, T), asm_output_type(Class, C, T, Env) -> true
      ;   Class == mem
      ->  sema_error(Loc, 'an asm memory operand must have a complete object type', [])
      ;   sema_error(Loc, 'an asm operand must have integer or floating type', [])
      ) },
    asm_outputs(Os, Ctx, Ps).

% asm_output_type(+Class, +C, +T, +Env): an operand of type T with
% constraint C, of Class reg or mem, means nothing in a blank asm. Its
% lvalue is evaluated; nothing is read or written: the asm leaves an
% object it may read or write unchanged, and "=r" writes an unspecified
% value, which leaving the object unchanged is. A memory-class operand
% ("=m", "+m", "=mr", "g") may have any complete object type (but "+g"
% and "+mr" a scalar, as clang requires), as filcc
% passes such an asm through; "+r" on a pointer gives the pointer back,
% capability and all; "=r" on a pointer, whose capability the asm would
% have to make up, is refused.
asm_output_type(mem, C, T, Env) :-
    T \= func(_, _, _), complete_type(T, Env),
    % clang refuses a read-write operand that may be a register
    % ("+g", "+mr") of a type no register holds.
    (   memberchk(C, ['+mr', '+rm', '+g']) -> ( asm_value_type(T) ; T = ptr(_) ) ; true ).

asm_output_type(reg, _, T, _) :- asm_value_type(T), !.
asm_output_type(reg, '+r', ptr(_), _).
asm_output_type(float, _, T, _) :- memberchk(T, [float, double, ldouble]).

% asm_float_reg(?C, ?Class): C is an output constraint of a floating
% register, "x" (SSE) or "t" and "f" (x87), whose operands c_lower
% takes of any floating type: glibc's barriers choose between "x" and
% "t" by sizeof, so the branch not taken names a long double "x" too,
% which clang drops before it allocates registers.
asm_float_reg('=x', float).
asm_float_reg('+x', float).
asm_float_reg('=t', float).
asm_float_reg('+t', float).
asm_float_reg('=f', float).
asm_float_reg('+f', float).

asm_inputs([], _, _, []) --> [].
asm_inputs([op(C, E)|Os], OPs, Ctx, Ties) -->
    { ctx_loc(Ctx, Loc),
      (   memberchk(C, [r, g, i, n, m, x, t, f]) -> true
      ;   atom_number(C, N), integer(N), OPs = Outs-Places,
          nth0(N, Outs, op(OC, _)), memberchk(OC, ['=r', '=x', '=t', '=f']),
          nth0(N, Places, lv(Addr, T))
      ->  true
      ;   sema_error(Loc, 'the asm input constraint "~w" is not supported', [C])
      ) },
    env(Env),
    (   { nonvar(Addr) }
    ->  % Tied to "=r" output N: the asm leaves the input's value in the
        % output's register, so the output receives it.
        judged_rval(E, Ctx, v(V, T1)),
        { unqualified(T1, U), unqualified(T, U), ( asm_value_type(U) ; U == ldouble ) -> true
        ; sema_error(Loc, 'an asm input tied to an output must have its integer or floating type', []) },
        { Ties = [U-V-Addr|Ties1] }
    ;   { Ties = Ties1 },
        asm_input(C, E, Env, Loc, Ctx)
    ),
    asm_inputs(Os, OPs, Ctx, Ties1).

asm_ties([]) --> [].
asm_ties([T-V-Addr|Ts]) --> store_typed(T, V, Addr), asm_ties(Ts).

asm_input(C, E, Env, Loc, Ctx) -->
    (   { memberchk(C, [m, g]) }
    ->  % A memory-class input of any complete object type: evaluated
        % (an "m" operand as an lvalue), never read.
        (   { C == m }
        ->  { elaborate(E, Env, Loc, X) }, place(X, Ctx, P),
            { P = lv(_, T0) -> true ; sema_error(Loc, 'an asm "m" operand must be an lvalue', []) }
        ;   judged_rval(E, Ctx, v(_, T0))
        ),
        { unqualified(T0, T),
          (   T \= func(_, _, _), complete_type(T, Env) -> true
          ;   sema_error(Loc, 'an asm memory operand must have a complete object type', [])
          ) }
    ;   asm_reg_input(C, E, Env, Loc, Ctx)
    ).

asm_reg_input(C, E, Env, Loc, Ctx) -->
    { (   memberchk(C, [i, n])
      ->  (   catch(const_value(E, Env, _, _), not_constant, fail) -> true
          ;   sema_error(Loc, 'the asm "~w" operand is not an integer constant', [C])
          )
      ;   true
      ) },
    judged_rval(E, Ctx, v(_, T0)),
    { unqualified(T0, T),
      (   memberchk(C, [x, t, f])
      ->  (   memberchk(T, [float, double, ldouble]) -> true
          ;   sema_error(Loc, 'an asm "~w" operand must have floating type', [C])
          )
      ;   asm_value_type(T) -> true
      ;   C == r, T = ptr(_) -> true      % libgcrypt's wipememory barrier
      ;   sema_error(Loc, 'an asm operand must have integer or floating type', [])
      ) }.

asm_value_type(T) :- arithmetic_type(T), T \== ldouble.

% asm_operand(+Dir, +Env, +Loc, +Op, -Kind): Kind is K-C for an operand
% with constraint C: K is mem if clang passes its address (an output
% constraint with m or g, an input "m"), else ptr, value or other by
% its type after decay, or vector for a GNU vector, which clang passes
% as a value (fftw's "=x" output) but no nanofil asm form accepts.
asm_operand(Dir, Env, Loc, op(C, E), K-C) :-
    elaborate(E, Env, Loc, X), tree_type(X, T0), unqualified(T0, T),
    atom_chars(C, Cs),
    (   Dir == out, ( memberchk(m, Cs) ; memberchk(g, Cs) ) -> K = mem
    ;   Dir == in, C == m -> K = mem
    ;   memberchk(T, [ptr(_), array(_, _), func(_, _, _)]) -> K = ptr
    ;   asm_value_type(T) -> K = value
    ;   T = vec(_, _, _) -> K = vector
    ;   K = other
    ).

/* asm_fixed_form(+Template, +Outs, +Ins, +OutKs, +InKs, +Clobbers, +Env,
   -M, -OutRegs, -InRegs): filcc passes the asm through and nanofil
   runs it as asm_fixed(M, ...) (docs/asm-fixed.md), or as fence for
   mfence. The template is one nonblank line, split at newlines and
   semicolons, whose lowercased mnemonic is in ir:asm_fixed_regs/3 or is
   mfence, with no operands. Every operand is an integer (a pointer
   operand traps first, asm_runtime_reason/6) in one register: an output
   "=R" or "+R" ("&" allowed), an input "R" or a digit tied to an "="
   output, R one of a, b, c, d, S and D, each register named once on
   each side. Clobbers are memory, cc or general registers other than
   sp and bp. filcc's coverage rules hold: each register cpuid, rdtsc
   or rdtscp writes is an output or a clobber, and xgetbv has its c
   input and its a and d outputs. An output in a register M does not
   write must be tied to an input, whose value it gets. OutRegs and
   InRegs are the outputs' and inputs' registers, in order. */
asm_fixed_form(Template, Outs, Ins, OutKs, InKs, Clobbers, Env, M, OutRegs, InRegs) :-
    split_asm_lines(Template, Lines0),
    findall(A, ( member(L0, Lines0), atom_codes(L1, L0), normalize_space(atom(A0), L1),
                 A0 \== '', downcase_atom(A0, A) ), [M]),
    ( asm_fixed_regs(M, _, Writes) -> true ; M == mfence, Writes = [] ),
    forall(member(K-_, OutKs), K == value),
    forall(member(K-_, InKs), K == value),
    forall(( member(op(_, E), Outs) ; member(op(_, E), Ins) ),
           ( catch(expression_type(E, Env, T0), _, fail), value_type(T0, T1),
             unqualified(T1, T), int_type(T) )),
    maplist(asm_fixed_output, Outs, OutRegs),
    length(Outs, NOut),
    maplist(asm_fixed_input(Outs, OutRegs, NOut), Ins, InRegs),
    findall(R, ( nth0(I, Outs, op(C, _)), sub_atom(C, 0, 1, _, '+'), nth0(I, OutRegs, R) ), PlusRegs),
    findall(R, ( nth0(J, InRegs, R0), nth0(J, Ins, op(D, _)),
                 ( R0 == tied -> atom_number(D, N), nth0(N, OutRegs, R) ; R = R0 ) ),
            TiedRegs),
    append(PlusRegs, TiedRegs, AllIns),
    is_set(OutRegs), is_set(AllIns),
    forall(member(C, Clobbers), ( asm_clobber_family(C, F), F \== sp, F \== bp )),
    maplist(asm_clobber_family, Clobbers, ClobFs),
    findall(F, ( member(R, OutRegs), asm_letter_family(R, F) ), OutFs),
    append(OutFs, ClobFs, Covered),
    (   M == xgetbv
    ->  memberchk(c, AllIns), memberchk(a, OutRegs), memberchk(d, OutRegs)
    ;   forall(( member(R, Writes), asm_letter_family(R, F) ), memberchk(F, Covered))
    ),
    % an output M does not write must receive a tied input's value
    forall(( nth0(I, Outs, op(C, _)), nth0(I, OutRegs, R), \+ memberchk(R, Writes) ),
           (   sub_atom(C, 0, 1, _, '+')
           ;   nth0(J, InRegs, tied), nth0(J, Ins, op(D, _)), atom_number(D, I)
           )).

asm_fixed_output(op(C, _), R) :-
    atom_chars(C, [P|Cs]), memberchk(P, ['=', '+']),
    exclude(==('&'), Cs, [R]), asm_letter_family(R, _).

asm_fixed_input(Outs, _, NOut, op(C, _), R) :-
    (   atom_number(C, N), integer(N), N >= 0, N < NOut
    ->  nth0(N, Outs, op(OC, _)), sub_atom(OC, 0, 1, _, '='), R = tied
    ;   atom_chars(C, [R]), asm_letter_family(R, _)
    ).

% asm_fixed_lowered(+M, +Outs, +OutRegs, +Ins, +InRegs, +Ctx)//: as clang
% evaluates an asm: the outputs' lvalues and "+" outputs' values, then
% the inputs, one tied to a wider output zero-extended to its width; then
% M on the registers it reads, each the low 32 bits of its input, 0 for one no input names (filcc's is unspecified), an input
% in a register M does not read being dropped; then each output stored:
% the 32-bit register M wrote, zero-extended, truncated, or bit 0 for a
% _Bool (clang's i1 truncation), or, in a register M does not write, its
% tied input's whole value, converted likewise. An output's type is its
% place's, a bit-field's included.
asm_fixed_lowered(M, Outs, OutRegs, Ins, InRegs, Ctx) -->
    asm_fixed_places(Outs, OutRegs, Ctx, Places, PlusVals),
    asm_fixed_inputs(Ins, InRegs, OutRegs, Places, Ctx, InVals),
    { append(PlusVals, InVals, Vals0),
      tied_values(Ins, InRegs, InVals, Ties),
      ( M == mfence -> Reads = [], Writes = [] ; asm_fixed_regs(M, Reads, Writes) ) },
    asm_fixed_reads(Reads, Vals0, IRIns),
    { findall(R, ( member(R, Writes), memberchk(R, OutRegs) ), Written) },
    asm_fixed_temps(Written, IROuts),
    (   { M == mfence } -> emit(fence) ; emit(asm_fixed(M, IRIns, IROuts)) ),
    asm_fixed_stores(Outs, 0, OutRegs, Places, PlusVals, Ties, IROuts, Ctx).

asm_fixed_places([], [], _, [], []) --> [].
asm_fixed_places([op(C, E)|Os], [R|Rs], Ctx, [P|Ps], Vals) -->
    env(Env), { ctx_loc(Ctx, Loc), elaborate(E, Env, Loc, X) },
    place(X, Ctx, P),
    (   { sub_atom(C, 0, 1, _, '+') }
    ->  place_read(P, Ctx, V), { Vals = [R-V|Vals1] }
    ;   { Vals = Vals1 }
    ),
    asm_fixed_places(Os, Rs, Ctx, Ps, Vals1).

asm_fixed_inputs([], [], _, _, _, []) --> [].
asm_fixed_inputs([op(C, E)|Os], [R0|Rs], OutRegs, Places, Ctx, [R-V|Vs]) -->
    judged_rval(E, Ctx, V0),
    (   { R0 == tied }
    ->  { atom_number(C, N), nth0(N, OutRegs, R), nth0(N, Places, P),
          place_type(P, TO), V0 = v(_, TI) },
        env(Env),
        (   { type_size_align(TI, Env, SI, _), type_size_align(TO, Env, SO, _), SI < SO,
              unsigned_type(TI, UI) }
        ->  convert(V0, UI, V)
        ;   { V = V0 }
        )
    ;   { R = R0, V = V0 }
    ),
    asm_fixed_inputs(Os, Rs, OutRegs, Places, Ctx, Vs).

place_type(lv(_, T0), T) :- unqualified(T0, T).
place_type(bits(_, T0, _, _), T) :- unqualified(T0, T).

% tied_values(+Ins, +InRegs, +InVals, -Ties): Ties are N-V, input value
% V tied to output N.
tied_values([], [], [], []).
tied_values([op(C, _)|Os], [R|Rs], [_-V|Vs], Ties) :-
    (   R == tied -> atom_number(C, N), Ties = [N-V|Ties1] ; Ties = Ties1 ),
    tied_values(Os, Rs, Vs, Ties1).

asm_fixed_reads([], _, []) --> [].
asm_fixed_reads([R|Rs], Vals, [R-W|Ins]) -->
    (   { memberchk(R-V, Vals) }
    ->  convert(V, uint, v(W0, _)), w_operand(V, W0, W)
    ;   { W = const(0) }
    ),
    asm_fixed_reads(Rs, Vals, Ins).

% w_operand(+V, +W0, -W)//: W is W0 as a w operand: an 8-byte value's
% low 32 bits.
w_operand(_, const(N), const(N)) --> !.
w_operand(v(_, T), W0, W) -->
    (   { type_class(T, l) } -> let(w, copy, [W0], W) ; { W = W0 } ).

asm_fixed_temps([], []) --> [].
asm_fixed_temps([R|Rs], [R-T|Ts]) --> fresh(T), asm_fixed_temps(Rs, Ts).

asm_fixed_stores([], _, [], [], _, _, _, _) --> [].
asm_fixed_stores([_|Os], I, [R|Rs], [P|Ps], PlusVals, Ties, IROuts, Ctx) -->
    { place_type(P, T) },
    (   { memberchk(R-Tmp, IROuts) }
    ->  { V0 = v(Tmp, uint) }
    ;   { memberchk(R-V0, PlusVals) -> true ; memberchk(I-V0, Ties) }
    ),
    (   { T == bool }
    ->  binary(and, V0, v(const(1), int), Ctx, V1), convert(V1, bool, V)
    ;   convert(V0, T, V)
    ),
    place_write(P, V, Ctx, _),
    { I1 is I + 1 },
    asm_fixed_stores(Os, I1, Rs, Ps, PlusVals, Ties, IROuts, Ctx).

% asm_runtime_reason(+Goto, +OutKs, +InKs, +Clobbers, +Template, -Reason):
% filcc certainly compiles the asm to the run-time error "cannot handle
% inline asm (Reason)". handleInlineAsm refuses asm goto, then a
% pointer result, then a pointer argument (an address for a memory
% operand among them); validateSafeInlineAsm then checks constraints
% and clobbers, and refuses the first line, split at newlines and
% semicolons, whose mnemonic it does not know. The cases are probed
% against the pinned filcc at -O0 and -O2 (tests/c/prog/asm-refused.c);
% nanofil claims a mnemonic refusal only for operands and clobbers the
% probe saw pass validation and the first nonblank line's mnemonic
% (c_types filcc_refused_mnemonic/1). asm goto with a pointer operand
% crashes clang's Fil-C, so it is not claimed.
asm_runtime_reason(goto, OutKs, InKs, _, _, 'asm goto is not supported') :- !,
    append(OutKs, InKs, Ks),
    \+ ( member(K-_, Ks), memberchk(K, [mem, ptr, other, vector]) ).
asm_runtime_reason(_, OutKs, _, _, _, 'inline assembly with pointer return type is not supported') :-
    memberchk(ptr-_, OutKs), !,
    \+ memberchk(mem-_, OutKs).
asm_runtime_reason(_, OutKs, InKs, _, _, 'inline assembly with pointer argument is not supported') :-
    ( memberchk(mem-_, OutKs) ; memberchk(mem-_, InKs) ; memberchk(ptr-_, InKs) ), !,
    \+ memberchk(other-_, OutKs), \+ memberchk(other-_, InKs).
asm_runtime_reason(_, OutKs, InKs, _, _, Reason) :-
    forall(member(K-_, OutKs), K == value),
    forall(member(K-_, InKs), K == value),
    append(OutKs, InKs, Ks),
    forall(member(_-C, Ks), asm_known_constraint(C)),
    member(_-C, Ks), asm_ir_constraint(C, IR), \+ asm_validated_constraint(IR), !,
    format(atom(Reason), 'unsupported constraint for safe inline asm: ~w', [IR]).
asm_runtime_reason(_, OutKs, InKs, Clobbers, Template, Reason) :-
    forall(member(K-C, OutKs), ( K == value, asm_register_output(C, _) )),
    forall(member(K-C, InKs), ( K == value, asm_validated_input(C) )),
    findall(F, ( member(_-C, OutKs), asm_register_output(C, F), F \== none ), OutFs),
    maplist(asm_clobber_family, Clobbers, ClobFs0),
    append(OutFs, ClobFs0, Covered0), exclude(==(none), Covered0, Covered),
    split_asm_lines(Template, Lines),
    asm_lines_reason(Lines, Covered, Reason).

% asm_lines_reason(+Lines, +Covered, -Reason): validateSafeInlineAsm
% checks the lines in order and Reason is the first refusal, given the
% register families Covered by output constraints and clobbers. A line
% must be one asm_line/3 knows: one it passes, or the one it refuses;
% for any other line nanofil cannot tell, and fails (the asm is then
% refused at compile time).
asm_lines_reason([Line|Lines], Covered, Reason) :-
    atom_codes(L, Line), normalize_space(atom(A), L),
    (   A == '' -> asm_lines_reason(Lines, Covered, Reason)
    ;   asm_line(A, Covered, Verdict),
        (   Verdict = refused(Reason) -> true
        ;   asm_lines_reason(Lines, Covered, Reason)
        )
    ).

% asm_line(+A, +Covered, -Verdict): what validateSafeInlineAsm makes of
% the line A, probed against the pinned filcc (tests/c/prog/asm-refused.c):
% - a first word with clang's {AT&T|Intel} alternatives, which the IR
%   writes $( $| $), names no mnemonic: refused with that word;
% - a mnemonic its table lacks (c_types filcc_refused_mnemonic/1);
% - cpuid without operands writes eax, ebx, ecx and edx, each of which
%   an output constraint or a clobber must cover, checked in that order;
% - xor or mov (l, q or none) of two literal registers of one width
%   writes the second, which must be covered ("literal register %R not
%   covered ..."); reading the first needs nothing.
asm_line(A, Covered, Verdict) :-
    atomic_list_concat([W0|Ops0], ' ', A), downcase_atom(W0, W),
    atomic_list_concat(Ops0, '', Ops),
    (   sub_atom(W, _, _, _, '{')
    ->  atom_chars(W, WCs), maplist(asm_alternative, WCs, Parts),
        atomic_list_concat(Parts, M),
        format(atom(R), 'unsupported mnemonic for safe inline asm: ~w', [M]),
        Verdict = refused(R)
    ;   filcc_refused_mnemonic(W)
    ->  format(atom(R), 'unsupported mnemonic for safe inline asm: ~w', [W]),
        Verdict = refused(R)
    ;   W == cpuid, Ops == ''
    ->  (   member(Reg-F, [eax-ax, ebx-bx, ecx-cx, edx-dx]), \+ memberchk(F, Covered)
        ->  format(atom(R), 'cpuid output ~w not covered by output constraint or clobber', [Reg]),
            Verdict = refused(R)
        ;   Verdict = passed
        )
    ;   memberchk(W, [xor, xorl, xorq, mov, movl, movq]),
        atomic_list_concat(['', S, D], '%%', Ops), atom_concat(S1, ',', S),
        asm_register(S1, _, Width), asm_register(D, FD, Width),
        \+ memberchk(FD, [sp, bp])
    ->  (   memberchk(FD, Covered) -> Verdict = passed
        ;   format(atom(R), 'literal register %~w not covered by output constraint or clobber', [D]),
            Verdict = refused(R)
        )
    ).

asm_alternative('{', '$(') :- !.
asm_alternative('|', '$|') :- !.
asm_alternative('}', '$)') :- !.
asm_alternative(C, C).

% asm_register_output(+C, -Family): output constraint C is one the
% validator accepts as a register, = or + and r or a fixed register;
% Family is the fixed register's (none for r).
asm_register_output(C, F) :-
    atom_chars(C, [P, L]), memberchk(P, ['=', '+']),
    (   L == r -> F = none ; asm_letter_family(L, F) ).

asm_letter_family(a, ax).
asm_letter_family(b, bx).
asm_letter_family(c, cx).
asm_letter_family(d, dx).
asm_letter_family('S', si).
asm_letter_family('D', di).

% asm_clobber_family(+C, -F): clobber C is memory or cc (F none) or a
% general-purpose register other than sp and bp, of family F, which
% validateSafeInlineAsm accepts; fails for any other.
asm_clobber_family(C, none) :- memberchk(C, [memory, cc]), !.
asm_clobber_family(C, F) :-
    ( atom_concat('%', R, C) -> true ; R = C ),
    asm_register(R, F, _), \+ memberchk(F, [sp, bp]).

% asm_register(?Name, ?Family, ?Width): a general-purpose register.
asm_register(Name, F, W) :-
    member(F-Names, [ax-[rax, eax, ax, al], bx-[rbx, ebx, bx, bl], cx-[rcx, ecx, cx, cl],
                     dx-[rdx, edx, dx, dl], si-[rsi, esi, si, sil], di-[rdi, edi, di, dil],
                     sp-[rsp, esp, sp, spl], bp-[rbp, ebp, bp, bpl]]),
    nth1(I, Names, Name), nth1(I, [64, 32, 16, 8], W).
asm_register(Name, F, W) :-
    between(8, 15, N), atom_concat(r, N, F),
    member(Suffix-W, [''-64, d-32, w-16, b-8]), atom_concat(F, Suffix, Name).

% asm_ir_constraint(+C, -IR): the constraint clang writes in the IR for
% a value operand's GCC constraint C: + becomes = (its tied input is a
% digit), a fixed register letter its {reg}, g is imr, the rest as
% written (lib/CodeGen/CGStmt.cpp, X86's convertConstraint). An operand
% whose constraint allows memory and is passed by address is a pointer
% argument, which asm_operand/5 classifies as mem.
asm_ir_constraint(C, IR) :-
    atom_chars(C, Cs),
    asm_constraint_prefix(Cs, Ps0, Body),
    maplist(asm_ir_prefix, Ps0, Ps),
    maplist(asm_ir_letter, Body, BCss), append(BCss, BCs),
    append(Ps, BCs, IRCs), atom_chars(IR, IRCs).

% asm_ir_letter(+L, -Cs): clang's SimplifyConstraint writes g as imr
% and X86's convertConstraint each fixed register letter as its {reg},
% also within a longer constraint ("Nd" is N{dx}).
asm_ir_letter(g, [i, m, r]) :- !.
asm_ir_letter(L, Cs) :- asm_fixed_register(L, Reg), !, atom_chars(Reg, Cs).
asm_ir_letter(L, [L]).

asm_constraint_prefix([P|Cs], [P|Ps], Body) :-
    memberchk(P, ['=', '+', '&', '%']), !, asm_constraint_prefix(Cs, Ps, Body).
asm_constraint_prefix(Body, [], Body).

asm_ir_prefix('+', '=') :- !.
asm_ir_prefix(P, P).

asm_fixed_register(a, '{ax}').
asm_fixed_register(b, '{bx}').
asm_fixed_register(c, '{cx}').
asm_fixed_register(d, '{dx}').
asm_fixed_register('S', '{si}').
asm_fixed_register('D', '{di}').

% asm_known_constraint(+C): C's letters are ones whose lowering by clang
% asm_ir_constraint/2 knows: register classes, fixed registers, r, m, g,
% i, n, e and N, digits.
asm_known_constraint(C) :-
    atom_chars(C, Cs), asm_constraint_prefix(Cs, _, Body), Body = [_|_],
    forall(member(L, Body),
           ( memberchk(L, [r, m, g, i, n, e, 'N', q, 'Q', x, y, v, a, b, c, d, 'S', 'D']) ; char_code_digit(L) )).

% asm_validated_constraint(+IR): validateSafeInlineAsm accepts an
% operand constraint IR in its first loop (FilPizlonator.cpp): after
% the prefixes =, +, & and %, a register class r, q, Q, x, y, v or Yk, a
% fixed register of a general-purpose family, or a matching digit
% string. Every other operand constraint is refused there, first in the
% IR's order, outputs then inputs, with "unsupported constraint for safe
% inline asm: IR".
asm_validated_constraint(IR) :-
    atom_chars(IR, Cs), asm_constraint_prefix(Cs, _, Rest), atom_chars(R, Rest),
    (   memberchk(R, [r, q, 'Q', x, y, v, 'Yk']) -> true
    ;   memberchk(R, ['{ax}', '{bx}', '{cx}', '{dx}', '{si}', '{di}']) -> true
    ;   Rest = [_|_], forall(member(D, Rest), char_code_digit(D))
    ).

char_code_digit(D) :- char_code(D, N), N >= 0'0, N =< 0'9.

asm_validated_input(r).
asm_validated_input(C) :- asm_letter_family(C, _).
asm_validated_input(C) :- atom_length(C, 1), decimal(C).

split_asm_lines(Template, Lines) :-
    split_at(Template, [0'\n, 0';], Lines).
split_at(Cs, Seps, [L|Ls]) :-
    (   append(L, [Sep|Rest], Cs), memberchk(Sep, Seps)
    ->  split_at(Rest, Seps, Ls)
    ;   L = Cs, Ls = []
    ).

% case_values(+Expr, +Env, +Loc, -Values): the values a case label
% matches: its constant, or each of a GNU range Lo ... Hi, none when Lo
% exceeds Hi (GCC, Case Ranges). A range of fewer than 4096 values is
% expanded; a longer one is range(Lo, Hi), which dispatch//4 tests as an
% interval (cryptsetup's utf16_encode_unichar, case 0 ... 0xd7ffU).
case_values(range(Lo, Hi), Env, Loc, Values) :- !,
    case_constant(Lo, Env, Loc, L), case_constant(Hi, Env, Loc, H),
    (   H - L >= 4096 -> Values = range(L, H)
    ;   H < L -> Values = []
    ;   numlist(L, H, Values)
    ).
case_values(Expr, Env, Loc, [Value]) :- case_constant(Expr, Env, Loc, Value).

case_constant(Expr, Env, Loc, Value) :-
    (   catch(const_value(Expr, Env, Value, _), not_constant, fail) -> true
    ;   sema_error(Loc, 'case label is not a constant', [])
    ).

% computed_dispatch//: the dispatch block of the function's goto *, if
% any: among its address-taken labels by number, any other value
% reaching unreachable, a Fil-C panic. Each such label is a target of
% every goto *, so none may be in a variably modified scope one of
% them is not (stmt_//2 records them).
computed_dispatch -->
    state(st(Env, _, _, _, _, Labels, _, _)),
    (   { get_assoc(computed(goto), Labels, dispatch(LDispatch, Slot, Loc)) }
    ->  start(LDispatch),
        let(l, load(l), [Slot], X),
        { lookup_ordinary(Env, 'labels.taken', Names) },
        label_cases(Names, 1, Loc, Cases),
        label(LTrap),
        dispatch(Cases, X, ulong, LTrap),
        start(LTrap), term(unreachable)
    ;   []
    ).

label_cases([], _, _, []) --> [].
label_cases([Name|Names], N, Loc, [case(N, Label)|Cases]) -->
    goto_label(Name, Label),
    { N1 is N + 1 },
    label_cases(Names, N1, Loc, Cases).

% label_values(+Body, +Env0, -Env): Env is Env0 with each label whose
% address Body takes (&&L, label_addr(L)) bound to its number, 1, 2, ...
% in order of first use, and 'labels.taken' to their list.
label_values(Body, Env0, Env) :-
    phrase(label_addrs(Body), Names0),
    list_to_ord_set(Names0, Set),
    first_uses(Names0, Set, Names),
    foldl(label_number, Names, 1-Env0, _-Env1),
    bind_ordinary('labels.taken', Names, Env1, Env).

label_addrs(label_addr(Name)) --> !, [Name].
label_addrs(T) --> { compound(T), !, T =.. [_|Args] }, label_addrs_list(Args).
label_addrs(_) --> [].
label_addrs_list([]) --> [].
label_addrs_list([A|As]) --> label_addrs(A), label_addrs_list(As).

first_uses([], _, []).
first_uses([N|Ns], Left0, Firsts) :-
    (   ord_memberchk(N, Left0)
    ->  ord_del_element(Left0, N, Left), Firsts = [N|Firsts1]
    ;   Left = Left0, Firsts = Firsts1
    ),
    first_uses(Ns, Left, Firsts1).

label_number(Name, N-Env0, N1-Env) :-
    bind_ordinary(label_addr(Name), N, Env0, Env), N1 is N + 1.

% target_jump(+Target, +Loc, +Error)//: a jump to the break or
% continue Target, some(Label); none is semantic error Error at Loc.
target_jump(some(Label), _, _) --> term(goto(Label)).
target_jump(none, Loc, Error) --> { sema_error(Loc, Error, []) }.

% A block scope: save_scope(Scope) on entry, restore_scope(Scope) on exit.
save_scope(Scope) -->
    env(Env),
    { env_scope(Env, Scope, _) }.

restore_scope(Scope) -->
    env(Env0),
    { env_restore(Scope, Env0, Env) },
    set_env(Env).

% items(+Items, +Ctx)//, item(+Item, +Ctx)//: lower the items of a block,
% statements and declarations.
items([], _) --> [].
items([Item|Items], Ctx) --> item(Item, Ctx), items(Items, Ctx).

item(at(Loc, Stmt), Ctx) --> !, stmt(at(Loc, Stmt), Ctx).
item(static_assert(Loc, Expr, _), _) --> !,
    env(Env),
    { static_assert(Loc, Expr, Env) }.
item(decl(Loc, Specs, Inits), Ctx0) -->
    env(Env0),
    { catch(decl_types(Specs, Inits, Decls, Env0, Env), not_constant,
            sema_error(Loc, 'array size is not a constant', [])) },
    set_env(Env),
    { ctx_at(Ctx0, Loc, Ctx) },
    enter_origin(Loc, statement(decl), Parent),
    vm_typedefs(Specs, Inits, Ctx),
    (   { \+ memberchk(storage(typedef), Specs), cleanup_attr(Specs, Fn) }
    ->  cleanup_decls(Decls, Loc, Fn, Ctx)
    ;   local_decls(Decls, Ctx)
    ),
    restore_origin(Parent).

% local_decls(+Decls, +Ctx)//, local_decl(+Decl, +Ctx)//: lower
% block-scope declarations. Functions and extern objects are global, a
% static object is a global with a function-qualified name, anything
% else is a local slot.
local_decls([], _) --> [].
local_decls([Decl|Decls], Ctx) -->
    local_decl(Decl, Ctx),
    local_decls(Decls, Ctx).

local_decl(d(Name, Type0, Storage0, Asm, Init), Ctx) -->
    { ctx_loc(Ctx, Loc),
      (   Storage0 = thread_local(Storage) -> Thread = tls
      ;   Storage = Storage0, Thread = none
      ) },
    (   { Type0 = func(_, _, _) ; Storage == extern }
    ->  env(Env0),
        { global_decl(Loc, d(Name, Type0, Storage0, Asm, Init), Env0, Env) },
        set_env(Env)
    ;   { Thread == tls, Storage \== static }              % 6.7.1p3
    ->  { sema_error(Loc, '_Thread_local ~w at block scope must also be static or extern', [Name]) }
    ;   { Storage == static }
    ->  { supported(Type0, Loc),
          (   vla_type(Type0)                               % 6.7.6.2p2
          ->  sema_error(Loc, '~w is a variable length array with static storage', [Name])
          ;   true
          ) },
        realized(Type0, Type1, Ctx),      % a pointer to one is allowed
        env(Env0),
        { Ctx = ctx(Func, _, _, _, _),
          next_id(K, Env0, Env1),
          format(atom(Sym), '~w.~w.~w', [Func, Name, K]),
          complete_array(Type1, Init, Type, Loc, Env0, none),
          bind_ordinary(Name, gvar(Type, Sym, Storage0, Init), Env1, Env2),
          thread_linkage(Thread, local, Linkage),
          define_global(Sym, Type, Linkage, Init, Loc, Env2, Env2b),
          readonly_global(Thread, Name, Sym, Env2b, Env2a),
          data_alignment(Name, Sym, Env2a, Env3),
          % Resolve block-scope names before the scope is restored.
          static_items(Type, Init, Loc, Env3, Env4, Items),
          put_def(initialized(Sym), Items, Env4, Env) },
        set_env(Env),
        vm_scope(Type)
    ;   realized(Type0, Type1, Ctx),
        env(Env),
        { complete_array(Type1, Init, Type, Loc, Env, whole),
          check_local_type(Type, Env, Loc, Name) },
        { lookup_ordinary(Env, qalign(Name), A), integer(A) -> true ; A = 1 },
        (   { vla_type(Type) }
        ->  { Init == none -> true                          % 6.7.9p3
            ; sema_error(Loc, 'a variable length array cannot be initialized', []) },
            vla_slot(Type, A, Ctx, Addr)
        ;   local_slot(Type, A, Addr)
        ),
        bind(Name, var(Addr, Type)),
        vm_scope(Type),
        (   { Init == none } -> []
        ;   init(Addr, Type, Init, Ctx)
        )
    ).

% check_local_type(+Type, +Env, +Loc, +Name): throw a semantic error
% unless Type is a type a local object Name can have.
check_local_type(Type, Env, Loc, Name) :-
    supported(Type, Loc),
    (   vla_type(Type) -> element_type(Type, Elem) ; Elem = Type ),
    catch(( type_size_align(Elem, Env, _, _) -> true ; true ), bad(Why),
          sema_error(Loc, '~w has a type nanofil does not support (~w)',
                     [Name, Why])).

% vm_typedefs(+Specs, +Inits, +Ctx)//: a block-scope typedef of a
% variably modified type evaluates its size expressions where it is
% declared, once (C11 6.7.8p3); the name then has the evaluated type.
vm_typedefs(Specs, Inits, Ctx) -->
    (   { memberchk(storage(typedef), Specs) } -> vm_typedef_names(Inits, Ctx)
    ;   []
    ).

vm_typedef_names([], _) --> [].
vm_typedef_names([init(dcl(some(Name), _, _), _)|Inits], Ctx) -->
    env(Env0),
    (   { lookup_ordinary(Env0, Name, typedef(Type0)), vm_type(Type0) }
    ->  realized(Type0, Type, Ctx),
        env(Env1), { bind_ordinary(Name, typedef(Type), Env1, Env) }, set_env(Env),
        vm_scope(Type)
    ;   []
    ),
    vm_typedef_names(Inits, Ctx).

/* complete_array(+Type0, +Init, -Type, +Loc, +Env, +Whole): Type is
   Type0 with the size of an array of unknown size taken from its
   initializer Init, counting the entries each element takes with brace
   elision: {1, 2, 3, 4} is two elements of a struct {int a, b}. Whole
   is whole when an entry may be a struct expression that initializes a
   struct element whole (locals), none otherwise. */
complete_array(array(ElemType, none), none, array(ElemType, none),
               _, _, _) :- !.
complete_array(array(ElemType, none), Init, array(ElemType, N), Loc, Env,
               Whole) :- !,
    (   str_elems(Init, ElemType, Values)
    ->  length(Values, N0),
        N is N0 + 1
    ;   Init = list(Entries)
    ->  phrase(slots(array(ElemType, none), 0, 0, Entries, _, 0, N,
                     c(Env, Whole, Loc)),
               _)
    ;   sema_error(Loc, 'array of unknown size', [])
    ).
complete_array(Type, _, Type, _, _, _).

% static_complit(+V, +Type, +C): V is a compound literal of Type in a
% static initializer, which GNU C accepts as its initializer list.
static_complit(complit(TN, _), Type, c(Env, none, _)) :-
    aggregate(Type),
    catch(type_name_type(TN, T, Env, _), _, fail),
    T == Type.

% single_value(+Type, +V, +Env, +Whole): entry value V initializes a
% slot of type Type by itself, so no braces were elided. The final cut
% makes this semidet: the alternatives can overlap.
single_value(Type, V, Env, Whole) :-
    (   V = list(_)
    ;   static_complit(V, Type, c(Env, Whole, unknown))
    ;   \+ aggregate(Type)
    ;   Type = array(CharType, _),
        str_elems(V, CharType, _)
    ;   Whole == whole,
        su(Type),
        catch(expression_type(V, Env, T0), nanofil_error(_), fail),
        value_type(T0, T1), unqualified(T1, Type1),
        Type1 == Type
    ),
    !.

% dispatch(+Cases, +Value, +Type, +LEnd)//: the switch dispatch (C11
% 6.8.4.2p5): a jump to the case whose value, converted to the promoted
% type Type, equals Value, else to the default or LEnd. Up to four cases
% are compared for equality in source order. More are read with Type's
% signedness and sorted; a binary search compares Value with them in
% Type's order, down to a few cases compared one by one.
%
% A long case range is one pair Lo-to(Hi, Label), its bounds converted to
% Type, which must hold them unchanged; it matches when Value - Lo,
% unsigned, is at most Hi - Lo. Cases do not overlap (distinct_cases/3),
% so the search's test against a pivot's Lo still splits them.
dispatch([], _, _, LEnd) --> term(goto(LEnd)).
dispatch(Cases, Value, Type, LEnd) -->
    { findall(Wrapped-Target,
              (   member(case(CaseValue, Target), Cases),
                  convert_int(CaseValue, Type, Wrapped)
              ;   member(range(L, H, Label), Cases),
                  convert_int(L, Type, Wrapped), convert_int(H, Type, WH),
                  Target = to(WH, Label)
              ),
              Pairs0),
      ( memberchk(default(LDefault), Cases) -> true ; LDefault = LEnd ),
      type_class(Type, Class) },
    (   { length(Pairs0, N), N =< 4 }
    ->  dispatch_cases(Pairs0, Value, Class, LDefault)
    ;   { keysort(Pairs0, Pairs),
          int_info(Type, _, Sign) },
        dispatch_search(Pairs, Value, Sign, Class, LDefault)
    ).

% distinct_cases(+Cases, +Type, +Loc): no two case values of a switch
% are equal once converted to the promoted controlling type Type (C11
% 6.8.4.2p3).
distinct_cases(Cases, Type, Loc) :-
    forall(member(range(L, H, _), Cases),
           (   convert_int(L, Type, L), convert_int(H, Type, H) -> true
           ;   sema_error(Loc, 'case range ~w ... ~w does not fit the switch\'s type', [L, H])
           )),
    findall(W-W, ( member(case(V, _), Cases), convert_int(V, Type, W) ), Is0),
    findall(L-H, member(range(L, H, _), Cases), Rs),
    append(Is0, Rs, Is),
    msort(Is, Sorted),
    (   append(_, [_-H0, L1-_|_], Sorted), L1 =< H0
    ->  sema_error(Loc, 'duplicate case value ~w', [L1])
    ;   true
    ).

% dispatch_search(+Pairs, +Value, +Sign, +Class, +LDefault)//: Pairs are
% sorted by value. More than four: branch on Value < the middle value,
% to the search of the lower or the upper half. Otherwise compare Value
% with each in turn, then jump to LDefault.
dispatch_search(Pairs, Value, Sign, Class, LDefault) -->
    { length(Pairs, N), N > 4, !,
      Half is N // 2, length(Lower, Half), append(Lower, Upper, Pairs),
      Upper = [Pivot-_|_],
      less_than(Sign, Less) },
    let(w, cmp(Less, Class), [Value, const(Pivot)], Test),
    label(LLower), label(LUpper),
    term(branch(Test, LLower, LUpper)),
    start(LLower),
    dispatch_search(Lower, Value, Sign, Class, LDefault),
    start(LUpper),
    dispatch_search(Upper, Value, Sign, Class, LDefault).
dispatch_search(Pairs, Value, _, Class, LDefault) -->
    dispatch_cases(Pairs, Value, Class, LDefault).

less_than(signed, slt).
less_than(unsigned, ult).

% dispatch_cases(+Pairs, +Value, +Class, +LDefault)//: compare Value
% with each case value of Pairs in turn, then jump to LDefault.
dispatch_cases([], _, _, LDefault) --> term(goto(LDefault)).
dispatch_cases([Lo-to(Hi, Label)|Pairs], Value, Class, LDefault) --> !,
    { Span is Hi - Lo },
    let(Class, sub, [Value, const(Lo)], D),
    let(w, cmp(ule, Class), [D, const(Span)], Test),
    label(Next),
    term(branch(Test, Label, Next)),
    start(Next),
    dispatch_cases(Pairs, Value, Class, LDefault).
dispatch_cases([Wrapped-Label|Pairs], Value, Class, LDefault) -->
    let(w, cmp(eq, Class), [Value, const(Wrapped)], Test),
    label(Next),
    term(branch(Test, Label, Next)),
    start(Next),
    dispatch_cases(Pairs, Value, Class, LDefault).

% judged(+Expr, +Ctx)//: full expression Expr is typed, or c_types says
% why not; where it cannot say, lowering reports the fault.
judged(Expr, Ctx) -->
    expression_scope(Expr),
    env(Env),
    { ctx_loc(Ctx, Loc), ( elaborate(Expr, Env, Loc, _) -> true ; true ) }.

% expression_scope(+Expr)//: the scope gets the structs and unions full
% expression Expr's type names define (c_types expression_tags/3).
expression_scope(Expr) -->
    env(Env0), { expression_tags(Expr, Env0, Env) }, set_env(Env).

% judged_rval(+Expr, +Ctx, -R)//: judged//2, then rval//3, from one
% elaboration of Expr: elaborating each full expression twice was a
% seventh of lowering.
judged_rval(Expr, Ctx, R) -->
    expression_scope(Expr),
    env(Env),
    (   { ctx_loc(Ctx, Loc), elaborate(Expr, Env, Loc, X) }
    ->  { value(X, XV) }, lower(XV, Ctx, R)
    ;   { ctx_loc(Ctx, Loc), sema_error(Loc, 'cannot type ~w', [Expr]) }
    ).

% cond_jump(+Expr, +Ctx, +LTrue, +LFalse)//: branch on the truth of
% scalar Expr.
cond_jump(Expr, Ctx, LTrue, LFalse) -->
    rval(Expr, Ctx, Value),
    truth(Value, Ctx, Test),
    term(branch(Test, LTrue, LFalse)).

% truth(+Value, +Ctx, -W)//: W is a w value that is nonzero exactly when
% scalar Value is.
truth(v(V, Type), Ctx, W) -->
    (   { type_class(Type, w) } -> { W = V }
    ;   { type_class(Type, l) } -> let(w, cmp(ne, l), [V, const(0)], W)
    ;   { float_type(Type), type_class(Type, K) }
    ->  let(w, cmp(ne, K), [V, const(0)], W)
    ;   { Type = ptr(_) }
    ->  let(l, ptoi, [V], Int),
        let(w, cmp(ne, l), [Int, const(0)], W)
    ;   { ctx_loc(Ctx, Loc),
          sema_error(Loc, 'a ~w value is not a scalar', [Type]) }
    ).

%% Initializers

/* An initializer means its leaves: the assignments it makes to parts of
   an object, in the order C performs them, a later one overriding what
   an earlier one wrote.
     zero(Off, Type)        clear the object of Type at Off; a braced
                            list or a string literal first clears what
                            it initializes
     val(Off, Type, N)      the integer N, an element of a string literal
     vals(Off, Type, Ns)    the integers Ns, consecutive elements of
                            integer Type from Off (a string literal, or
                            a braced list of integer constants): one
                            leaf for GLib's megabyte resource blobs and
                            other large tables
     expr(Off, Type, Expr)  the value of the expression Expr, converted
                            to Type: a scalar, or (locals) a whole struct
   Offsets are from the start of the object. A local object stores its
   leaves; a static one turns them into data chunks. The walk over the
   entries also gives an array of unknown size its length
   (complete_array/6). */

% init_leaves(+Type, +Init, +C, -Leaves): Leaves are what Init assigns
% to an object of Type. C = c(Env, Whole, Loc), with Whole as for
% complete_array/6. The walk is deterministic; once/1 drops the
% choicepoints its clauses leave per slot, which would keep every
% slot's frames alive while a large table's leaves are used.
init_leaves(Type, Init, C, Leaves) :-
    once(phrase(object_init(Type, 0, Init, C), Leaves)).

% object_init(+Type, +Off, +Init, +C)//: the leaves of Init for the
% object of Type at Off. A scalar may be braced.
object_init(Type, Off, complit(TN, Init), C) -->
    { static_complit(complit(TN, Init), Type, C) }, !,
    object_init(Type, Off, Init, C).
object_init(bits(T, Pos, W), Off, list([entry(_, V)|Rest]), C) --> !,
    { Rest == [] -> true ; init_error(C, 'excess initializers', []) },
    object_init(bits(T, Pos, W), Off, V, C).
object_init(bits(T, Pos, W), Off, Expr, _) --> !, [bits(Off, T, Pos, W, Expr)].
object_init(array(T, N), Off, list([entry([], Str)]), C) -->
    { str_elems(Str, T, _) }, !,
    object_init(array(T, N), Off, Str, C).
object_init(atomic(S, P), Off, Init, C) --> !,        % c_types atomic_su_type/3
    { Init = list(_) -> init_error(C, 'an _Atomic struct or union cannot be initialized by a braced list', []) ; true },
    [zero(Off, atomic(S, P))],
    object_init(S, Off, Init, C).
object_init(vec(E, N, _), Off, Init, C) -->           % GNU vectors
    { Init = list(_) }, !,
    object_init(array(E, N), Off, Init, C).
object_init(array(T, N), Off, list(Entries), _) -->
    { integer(N), table_type(T), int_entries(Entries, T, Vs),
      length(Vs, K), K =< N }, !,
    % A braced list of integer constants, nothing else, for an integer
    % array: one leaf, as a string literal is (GLib's resource blobs
    % for a compiler it does not know by name, gtk3's 1.5 MB of them).
    [zero(Off, array(T, N)), vals(Off, T, Vs)].
object_init(Type, Off, list(Entries), C) --> !,
    [zero(Off, Type)],
    (   { aggregate(Type) }
    ->  slots(Type, 0, Off, Entries, Rest, 0, _, C)
    ;   { Entries = [entry(_, V)|Rest] }
    ->  object_init(Type, Off, V, C)
    ;   { Rest = [] }
    ),
    { Rest == [] -> true ; init_error(C, 'excess initializers', []) }.
object_init(array(ElemType, N), Off, Init, C) -->
    { str_elems(Init, ElemType, Values) }, !,
    { length(Values, NValues),
      (   integer(N), NValues > N
      ->  init_error(C, 'string initializer is too long', [])
      ;   true
      ),
      C = c(Env, _, _),
      type_size_align(ElemType, Env, Size, _) },
    [zero(Off, array(ElemType, N))],
    (   { table_type(ElemType) } -> [vals(Off, ElemType, Values)]
    ;   elem_leaves(Values, ElemType, Off, Size)
    ).
object_init(array(_, _), _, _, C) --> !,
    { init_error(C, 'array initializer must be a list', []) }.
object_init(Type, Off, Expr, _) --> [expr(Off, Type, Expr)].

% table_type(+Type): Type is an integer type whose elements a vals leaf
% holds (not _Bool, whose conversion is not modular).
table_type(Type) :- Type \== bool, int_info(Type, _, _).

% int_entries(+Entries, +Type, -Values): Entries are undesignated
% integer or character constants, whose values converted to Type are
% Values.
int_entries([], _, []).
int_entries([entry([], X)|Es], T, [V|Vs]) :-
    ( X = num(V0, _) ; X = chr(V0) ), integer(V0), !,
    convert_int(V0, T, V),
    int_entries(Es, T, Vs).

% elem_leaves(+Values, +Type, +Off, +Size)//: a val leaf for each of
% Values, consecutive elements of Type and Size from Off.
elem_leaves([], _, _, _) --> [].
elem_leaves([V|Vs], Type, Off, Size) -->
    [val(Off, Type, V)],
    { Off1 is Off + Size },
    elem_leaves(Vs, Type, Off1, Size).

/* slots(+Type, +I, +Off, +Entries0, -Entries, +Max0, -Max, +C)//: the
   leaves of aggregate Type at Off from Entries0, the next undesignated
   entry going to slot I; a designator moves to its slot. Entries is
   what is left when the slots run out. Max is the larger of Max0 and
   one past the last slot initialized. */
slots(_, _, _, [], [], Max, Max, _) --> !.
slots(Type, _, Off, [entry([range(E1, E2)|Ds], V)|Entries0], Entries, Max0, Max, C) --> !,
    { range_indexes(E1, E2, V, C, Is),
      findall(entry([index(num(I, none-dec))|Ds], V), member(I, Is), Expanded),
      append(Expanded, Entries0, Entries1) },
    slots(Type, 0, Off, Entries1, Entries, Max0, Max, C).
slots(Type, I, Off, [entry([field(F)|Ds], V)|Entries0], Entries, Max0, Max, C) -->
    { anonymous_member(Type, F, C, K) }, !,           % C11 6.7.2.1p13
    slots(Type, I, Off, [entry([anon(K), field(F)|Ds], V)|Entries0], Entries, Max0, Max, C).
slots(Type, _, Off, [entry([D|Ds], V)|Entries0], Entries, Max0, Max, C) --> !,
    { designated_slot(D, Type, C, I, SlotOff, SlotType),
      Off1 is Off + SlotOff },
    (   { Ds == [] }
    ->  slot_init(SlotType, Off1, V, Entries0, Entries1, C)
    ;   slots(SlotType, 0, Off1, [entry(Ds, V)], _, 0, _, C),
        { Entries1 = Entries0 }
    ),
    { I1 is I + 1,
      Max1 is max(Max0, I1) },
    slots(Type, I1, Off, Entries1, Entries, Max1, Max, C).
slots(Type, I, Off, Entries0, Entries, Max0, Max, C) -->
    (   { slot(Type, C, I, SlotOff, SlotType) }
    ->  { Entries0 = [entry([], V)|Entries1],
          Off1 is Off + SlotOff },
        slot_init(SlotType, Off1, V, Entries1, Entries2, C),
        { I1 is I + 1,
          Max1 is max(Max0, I1) },
        slots(Type, I1, Off, Entries2, Entries, Max1, Max, C)
    ;   { Entries = Entries0,
          Max = Max0 }
    ).

% slot_init(+Type, +Off, +V, +Entries0, -Entries, +C)//: the leaves of
% entry value V for the slot of Type at Off. Either V initializes the
% slot by itself, or the slot's braces were elided and it takes the
% entries it needs from [V|Entries0], up to the next designator, which
% belongs to the enclosing list.
slot_init(Type, Off, V, Entries, Entries, C) -->
    { C = c(Env, Whole, _),
      single_value(Type, V, Env, Whole) },
    !,
    object_init(Type, Off, V, C).
slot_init(Type, Off, V, Entries0, Entries, C) -->
    { undesignated(Entries0, Pre, Post) },
    slots(Type, 0, Off, [entry([], V)|Pre], Rest, 0, _, C),
    { append(Rest, Post, Entries) }.

% slot(+Type, +C, +I, -Off, -SlotType): the undesignated entry for slot
% I of aggregate Type initializes the SlotType at Off. An array of
% unknown size has every slot; a union has only its first member.
slot(array(ElemType, N), c(Env, _, _), I, Off, ElemType) :-
    ( N == none -> true ; I < N ),
    type_size_align(ElemType, Env, Size, _),
    Off is I * Size.
slot(struct(Id), c(Env, _, _), I, Off, Type) :-
    su_members(struct(Id), Env, Members),
    nth0(I, Members, M),
    member_slot(M, _, Off, Type).
slot(union(Id), c(Env, _, _), 0, Off, Type) :-
    su_members(union(Id), Env, [M|_]),
    member_slot(M, _, Off, Type).

% member_slot(+M, -Name, -Off, -SlotType): member M, named Name, is the
% slot of SlotType at Off; a bit-field's is bits(Type, Pos, Width), of
% the Type at Off.
member_slot(m(Name, Type, Off), Name, Off, Type).
member_slot(m(Name, Type, Off, bits(Pos, W)), Name, Off, bits(Type, Pos, W)).

% designated_slot(+Desig, +Type, +C, -I, -Off, -SlotType): designator
% Desig of aggregate Type names its slot I, the SlotType at Off; any
% member of a union.
designated_slot(index(Expr), array(ElemType, N), C, I, Off, ElemType) :- !,
    C = c(Env, _, _),
    (   catch(const_value(Expr, Env, I, _), not_constant, fail),
        I >= 0,
        slot(array(ElemType, N), C, I, Off, _)
    ->  true
    ;   init_error(C, 'bad array designator', [])
    ).
designated_slot(field(Field), SU, C, I, Off, Type) :-
    su(SU),
    !,
    C = c(Env, _, _),
    (   su_members(SU, Env, Members),
        nth0(I, Members, M), member_slot(M, some(Field), Off, Type)
    ->  true
    ;   init_error(C, 'no member ~w', [Field])
    ).
designated_slot(anon(I), SU, c(Env, _, _), I, Off, Type) :- !,
    su_members(SU, Env, Members),
    nth0(I, Members, M), member_slot(M, none, Off, Type).
designated_slot(_, Type, C, _, _, _) :-
    init_error(C, 'bad designator for a ~w', [Type]).

% anonymous_member(+SU, +F, +C, -I): F is not a member of struct or
% union SU itself but of its anonymous member I, so a designator .F
% designates that member's F.
anonymous_member(SU, F, c(Env, _, _), I) :-
    su(SU),
    su_members(SU, Env, Members),
    \+ ( member(M, Members), member_slot(M, some(F), _, _) ),
    nth0(I, Members, M),
    member_slot(M, none, _, AT),
    catch(member_layout(AT, F, Env, _, _, _), _, fail), !.

% range_indexes(+E1, +E2, +V, +C, -Is): the GNU range designator
% [E1 ... E2] designates the elements Is, each initialized by V as if it
% had a designator of its own. GCC evaluates V once; nanofil lowers it
% for each element, so V may not have side effects.
range_indexes(E1, E2, V, C, Is) :-
    C = c(Env, _, _),
    (   catch(( const_value(E1, Env, Lo, _), const_value(E2, Env, Hi, _) ),
              not_constant, fail),
        0 =< Lo, Lo =< Hi
    ->  numlist(Lo, Hi, Is)
    ;   init_error(C, 'bad range designator', [])
    ),
    (   Lo < Hi, effectful(V)
    ->  init_error(C, 'a range designator\'s initializer has side effects', [])
    ;   true
    ).

% effectful(+E): the expression or initializer E may have side effects:
% it contains an assignment, increment, call or statement expression.
effectful(E) :-
    compound(E),
    (   ( E = assign(_, _, _) ; E = call(_, _) ; E = stmtexpr(_)
        ; E = un(Op, _), memberchk(Op, [preinc, predec, postinc, postdec]) )
    ->  true
    ;   E =.. [_|Args], member(A, Args), effectful(A)
    ->  true
    ).

% su_members(+SU, +Env, -Members): Members are the m(Name, Type, Offset)
% of the complete struct or union SU.
su_members(SU, Env, Members) :-
    SU =.. [Kind, Id],
    env_defs(Env, Defs),
    get_assoc(Id, Defs, def(Kind, Members, _, _)).

init_error(c(_, _, Loc), Format, Args) :-
    sema_error(Loc, Format, Args).

aggregate(array(_, _)).
aggregate(struct(K)) :- \+ complex_type(struct(K), _).   % a scalar's initializer (6.7.9p11)
aggregate(union(_)).

% undesignated(+Entries, -Pre, -Post): Pre is the longest prefix of
% Entries without a designator, Post the rest. The final cut commits to
% the first split found, which ends Pre just before the first designator
% (or at the end).
undesignated(Entries, Pre, Post) :-
    append(Pre, Post, Entries),
    \+ member(entry([_|_], _), Pre),
    ( Post = [] ; Post = [entry([_|_], _)|_] ),
    !.

is_char_type(Type) :- memberchk(Type, [char, schar, uchar]).

% init(+Addr, +Type, +Init, +Ctx)//: initialize the local object of
% Type at Addr from Init, storing its leaves.
init(Addr, Type, Init, Ctx) -->
    env(Env),
    { ctx_loc(Ctx, Loc),
      init_leaves(Type, Init, c(Env, whole, Loc), Leaves) },
    store_leaves(Leaves, Addr, Ctx).

store_leaves([], _, _) --> [].
store_leaves([Leaf|Leaves], Addr, Ctx) -->
    store_leaf(Leaf, Addr, Ctx),
    store_leaves(Leaves, Addr, Ctx).

store_leaf(zero(Off, Type), Addr, _) -->
    offset(Addr, Off, P),
    zero_object(P, Type).
store_leaf(vals(Off, Type, Ns), Addr, Ctx) -->
    { int_info(Type, Size, _), phrase(elem_leaves(Ns, Type, Off, Size), Leaves) },
    store_leaves(Leaves, Addr, Ctx).
store_leaf(val(Off, Type, N), Addr, _) -->
    offset(Addr, Off, P),
    { store_width(Type, Width) },
    emit(store(Width, const(N), P)).
store_leaf(expr(Off, Type, Expr), Addr, Ctx) -->
    offset(Addr, Off, P),
    judged_rval(Expr, Ctx, Value0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(Expr, Value0, Type, Loc, v(Value, _)),
    (   { Value == const(0), Off mod 8 =\= 0, unqualified(Type, ptr(_)) }
    ->  % A null pointer in a packed member: clang copies it from a
        % constant, so it is bytes, not a pointer store that would trap.
        emit(store(l, const(0), P))
    ;   store_typed(Type, Value, P)
    ).
store_leaf(bits(Off, Type, Pos, W, Expr), Addr, Ctx) -->
    offset(Addr, Off, P),
    judged_rval(Expr, Ctx, Value0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(Expr, Value0, Type, Loc, Value),
    place_write(bits(P, Type, Pos, W), Value, Ctx, _).

% zero_object(+Addr, +Type)//: clear the whole object, since allocs are
% hoisted and a local inside a loop must be reinitialized on every pass.
zero_object(Addr, Type) -->
    env(Env),
    { type_size_align(Type, Env, Size, Align) },
    zero_bytes(Addr, 0, Size, Align).

% zero_bytes(+Addr, +Off, +Size, +Align)//: zero Off..Size with the
% widest stores the alignment allows; bytes below Off are done. The cut
% in the second clause commits to the widest store that fits.
zero_bytes(_, Off, Size, _) --> { Off >= Size }, !.
zero_bytes(Addr, Off, Size, Align) -->
    { Left is Size - Off,
      member(Width-N, [l-8, w-4, h-2, b-1]),
      N =< Left, N =< Align, Off mod N =:= 0 },
    !,
    offset(Addr, Off, P),
    emit(store(Width, const(0), P)),
    { Off1 is Off + N },
    zero_bytes(Addr, Off1, Size, Align).

%% Expressions

% GNU statement expressions load/decay their last expression before the
% block scope closes. A label on that statement does not hide its value.
statement_expression_items([], _, v(const(0), void)) --> [].
statement_expression_items([Item], Ctx, R) --> !,
    statement_expression_last(Item, Ctx, R).
statement_expression_items([Item|Items], Ctx, R) -->
    item(Item, Ctx), statement_expression_items(Items, Ctx, R).

statement_expression_last(at(Loc, expr(Expr)), Ctx0, R) --> !,
    { ctx_at(Ctx0, Loc, Ctx) }, judged_rval(Expr, Ctx, R).
statement_expression_last(at(_, label(Name, Body)), Ctx, R) --> !,
    vm_label(label(Name)),
    goto_label(Name, Label),
    label_cleanups(Name, Label),
    start(Label),
    statement_expression_last(Body, Ctx, R).
statement_expression_last(Item, Ctx, v(const(0), void)) --> item(Item, Ctx).

% binding_obj(+Binding, -R)//: R is the object or function an
% identifier bound to Binding designates. A global's address is copied
% into a temporary.
binding_obj(var(Addr, Type), lv(Addr, Type)) --> [].
binding_obj(fn(Type, Sym, _), fd(global(Sym), Type)) --> [].
binding_obj(gvar(Type, Sym, _, _), lv(Addr, Type)) -->
    let(p, copy, [global(Sym)], Addr).

% callee_temp(+V, -Callee)//: Callee is V in a temporary, as a callee
% must be.
callee_temp(tmp(T), tmp(T)) --> !.
callee_temp(V, Callee) --> let(p, copy, [V], Callee).

% member_lv(+Addr, +SUType, +Field, +Ctx, -P, -Type)//: P points at
% member Field, of Type, of the struct or union at Addr.
member_lv(Addr, SUType, Field, Ctx, P, Type) -->
    env(Env),
    { ctx_loc(Ctx, Loc) },
    (   { ( SUType = struct(_) ; SUType = union(_) ),
          member_type_offset(SUType, Field, Env, Type, Off) }
    ->  offset(Addr, Off, P)
    ;   { SUType =.. [_, Id], env_defs(Env, Defs),
          get_assoc(Id, Defs, Def), ( Def = bad(Why) ; Def = partial(Why, _) ) }
    ->  { sema_error(Loc, 'member ~w of a type nanofil does not support (~w)', [Field, Why]) }
    ;   { sema_error(Loc, 'no member named ~w', [Field]) }
    ).

% rval(+Expr, +Ctx, -R)//: R is v(V, Type), the value of Expr, arrays
% decayed, lvalues loaded, lowered from its typed tree (c_types'
% elaborate/3). Full expressions are judged first (judged//2), which
% diagnoses one that cannot be typed.
rval(Expr, Ctx, R) -->
    env(Env),
    (   { elaborate(Expr, Env, X) } -> { value(X, XV) }, lower(XV, Ctx, R)
    ;   { ctx_loc(Ctx, Loc), sema_error(Loc, 'cannot type ~w', [Expr]) }
    ).

%! lower(+XV, +Ctx, -R)// is det.
%
%  R is v(V, Type), the IR value of the typed tree XV (elaborate/3),
%  with the instructions that compute it emitted into the state. Types
%  are unqualified, as code generation has them; a type name the source
%  writes (a cast's, va_arg's, sizeof's) is read again by type_name/4,
%  which refuses one nanofil does not support. lower_node//3 has a
%  clause per tree form; this wrapper records its origin for the
%  context records.
lower(X, Ctx, R) -->
    typed_origin(X, Ctx, Parent), lower_node(X, Ctx, R),
    result_name(X, R), restore_origin(Parent).

lower_node(val(T, int(V)), _, v(const(V), U)) --> !, { unqualified(T, U) }.
lower_node(val(_, float(Cs)), _, v(const(V), Type)) --> !,
    { float_literal(Cs, V, Type) }.
lower_node(val(T, imag(XF)), Ctx, R) --> !,                 % GNU 1.0i
    lower_node(XF, Ctx, V),
    cx_made(T, v(const(0), int), V, R).
lower_node(val(T, load(X)), Ctx, R) --> !,                 % 6.3.2.1p2
    place(X, Ctx, P),
    { unqualified(T, U) },
    (   { tree_type(X, TX), atomic_or_volatile(TX), P = lv(Addr, ptr(_)) }
    ->  let(p, atomic_load(p), [Addr], D),                 % 6.2.6.1p9
        { R = v(D, U) }
    ;   { P = lv(Addr, atomic(S, Size)) }
    ->  atomic_su_loaded(S, Size, Addr, Ctx, R)
    ;   place_loaded(P, U, Ctx, R)
    ).
lower_node(val(T0, decay(X)), Ctx, R) --> !,               % 6.3.2.1p3-4
    place(X, Ctx, P),
    { ( P = lv(_, array(E, _)) -> PT = ptr(E) ; PT = T0 ), vm_typed(T0, PT, T) },
    decayed(P, T, Ctx, R).
lower_node(val(T0, addr(X)), Ctx, R) --> !,                % 6.5.3.2p3
    place(X, Ctx, P),
    { ( P = lv(_, PT0) -> PT = ptr(PT0) ; PT = T0 ), vm_typed(T0, PT, T) },
    decayed(P, T, Ctx, R).
lower_node(val(_, member(XS, F)), Ctx, R) --> !,           % 6.5.2.3p3
    lower(XS, Ctx, v(Addr, SU)),
    member_lv(Addr, SU, F, Ctx, P, Type),
    (   { Type = array(E, _) } -> { R = v(P, ptr(E)) }
    ;   loaded(Type, P, Ctx, R)
    ).
lower_node(val(T, vlane(XV, XI)), Ctx, R) --> !,          % GNU vectors
    lower(XV, Ctx, v(Addr, _)),
    { unqualified(T, U) },
    lower(XI, Ctx, VI),
    ptr_offset(add, v(Addr, ptr(U)), U, VI, Ctx, v(P, _)),
    loaded(U, P, Ctx, R).
lower_node(val(_, comma(XA, XB)), Ctx, R) --> !,           % 6.5.17
    lower(XA, Ctx, _),
    lower(XB, Ctx, R).
lower_node(val(_, un(Op, XV)), Ctx, R) --> !,
    lower(XV, Ctx, V),
    unary(Op, V, Ctx, R).
lower_node(val(_, bin(Op, XA, XB)), Ctx, R) -->            % 6.5.13-14
    { memberchk(Op, [land, lor]) }, !,
    logical(Op, XA, XB, Ctx, R).
lower_node(val(_, bin(Op, XA, XB)), Ctx, R) --> !,
    lower(XA, Ctx, VA),
    lower(XB, Ctx, VB),
    binary(Op, VA, VB, Ctx, R).
lower_node(val(T, cond(XC, XA, XB)), Ctx, R) --> !,        % 6.5.15
    { unqualified(T, U) },
    label(LA), label(LB), label(LJoin),
    lower(XC, Ctx, VC), truth(VC, Ctx, W), term(branch(W, LA, LB)),
    start(LA), lower(XA, Ctx, VA), converted(VA, U, v(VA0, _)),
    arm_value(U, VA0, VA1), here(LA1),
    term(goto(LJoin)),
    start(LB), lower(XB, Ctx, VB), converted(VB, U, v(VB0, _)),
    arm_value(U, VB0, VB1), here(LB1),
    term(goto(LJoin)),
    join_arms(U, LJoin, LA1-VA1, LB1-VB1, R).
lower_node(val(T, gcond(XC, XB)), Ctx, R) --> !,           % GNU c ?: b
    { unqualified(T, U) },
    lower(XC, Ctx, VC), truth(VC, Ctx, W),
    label(LA), label(LB), label(LJoin),
    term(branch(W, LA, LB)),
    start(LA), converted(VC, U, v(VA0, _)), arm_value(U, VA0, VA1), here(LA1),
    term(goto(LJoin)),
    start(LB), lower(XB, Ctx, VB), converted(VB, U, v(VB0, _)),
    arm_value(U, VB0, VB1), here(LB1),
    term(goto(LJoin)),
    join_arms(U, LJoin, LA1-VA1, LB1-VB1, R).
% Fil-C accesses a volatile pointer as it does an _Atomic one, so its
% address and capability never tear (FilPizlonator's loadPtr and
% storePtr; invisicaps_by_example.md, Pointer Races): ptrchaos2 pushes
% onto a list through a racing `foo *volatile head`.
lower_node(val(_, assign(=, X, XB)), Ctx, R) -->
    { tree_type(X, TX), \+ atomic_qualified(TX), qualified_with(TX, volatile),
      unqualified(TX, ptr(_)) }, !,
    place(X, Ctx, lv(Addr, U)),
    lower(XB, Ctx, Value0),
    converted(Value0, U, R),
    { R = v(V, _) },
    atomic_stored(U, V, Addr, 5).
lower_node(val(_, assign(=, X, XB)), Ctx, R) -->           % 6.2.6.1p9
    { tree_type(X, TX), atomic_qualified(TX) }, !,
    place(X, Ctx, lv(Addr, U)),
    lower(XB, Ctx, Value0),
    (   { U = atomic(S, Size) }
    ->  converted(Value0, S, R),
        atomic_su_word(S, Size, R, Ctx, W), { atomic_word(Size, WT) },
        atomic_stored(WT, W, Addr, 5)
    ;   converted(Value0, U, R),
        { R = v(V, _) },
        atomic_stored(U, V, Addr, 5)
    ).
% A compound assignment or increment of an _Atomic object is one atomic
% read-modify-write (6.5.16.2p3, 6.5.2.4p2): a cas loop, the operand
% evaluated once before it; a pointer keeps its capability.
lower_node(val(_, assign(Op, X, XB)), Ctx, R) -->
    { tree_type(X, TX), atomic_qualified(TX) }, !,
    rmw_aligned(X, Ctx),
    place(X, Ctx, lv(Addr, U0)),
    lower(XB, Ctx, VB),
    { unqualified(U0, U), compound_assignment(Op, BinOp) },
    rmw(U, Addr, BinOp, VB, Ctx, _, R).
lower_node(val(_, incdec(Op, X)), Ctx, R) -->
    { tree_type(X, TX), atomic_qualified(TX) }, !,
    rmw_aligned(X, Ctx),
    place(X, Ctx, lv(Addr, U0)),
    { unqualified(U0, U),
      ( memberchk(Op, [preinc, postinc]) -> BinOp = add ; BinOp = sub ) },
    rmw(U, Addr, BinOp, v(const(1), int), Ctx, Old, New),
    { memberchk(Op, [preinc, predec]) -> R = New ; R = Old }.
lower_node(val(_, assign(Op, X, XB)), Ctx, R) --> !,       % 6.5.16
    place(X, Ctx, P),
    (   { Op == (=) } -> lower(XB, Ctx, Value0)
    ;   { compound_assignment(Op, BinOp) },
        place_read(P, Ctx, Cur),
        lower(XB, Ctx, VB),
        binary(BinOp, Cur, VB, Ctx, Value0)
    ),
    place_write(P, Value0, Ctx, R).
lower_node(val(_, incdec(Op, X)), Ctx, R) --> !,           % 6.5.2.4, 6.5.3.1
    place(X, Ctx, P),
    place_read(P, Ctx, Cur),
    { memberchk(Op, [preinc, postinc]) -> BinOp = add ; BinOp = sub },
    binary(BinOp, Cur, v(const(1), int), Ctx, Value0),
    place_write(P, Value0, Ctx, New),
    { memberchk(Op, [preinc, predec]) -> R = New ; R = Cur }.
/* immintrin.h declares a few intrinsics without a body, which clang
   compiles as builtins (sse2_lfence and the like), not calls. filcc runs
   _mm_pause and _mm_sfence, and compiles _mm_lfence and _mm_mfence to
   its run-time "Unhandled intrinsic" error, which nanofil calls
   zsafety_error with; _mm_clflush, whose error text depends on clang's
   optimization, and _mm_getcsr and _mm_setcsr, which nanofil cannot
   express, are refused. */
lower_node(val(_, call(val(_, decay(fun(_, id(Name)))), XArgs)), Ctx, v(const(0), void)) -->
    { memberchk(Name, ['_mm_pause', '_mm_sfence', '_mm_lfence', '_mm_mfence',
                       '_mm_clflush', '_mm_getcsr', '_mm_setcsr']) },
    env(Env0),
    { lookup_ordinary(Env0, Name, fn(_, _, export)) }, !,
    { ctx_loc(Ctx, Loc) },
    (   { memberchk(Name-M, ['_mm_pause'-pause, '_mm_sfence'-sfence]), XArgs == [] }
    ->  emit(asm_fixed(M, [], []))
    ;   { memberchk(Name-M, ['_mm_lfence'-lfence, '_mm_mfence'-mfence]), XArgs == [] }
    ->  { format(codes(Msg), 'Unhandled intrinsic:   call void @llvm.x86.sse2.~w()', [M]) },
        safety_error(Msg)
    ;   { sema_error(Loc, '~w is not supported', [Name]) }
    ).
lower_node(val(T, call(val(_, decay(fun(_, id(zargs)))), [])), _, v(V, T)) -->
    env(Env), { lookup_ordinary(Env, zargs, fn(_, zargs, _)) }, !,
    let(p, va_args, [const(0)], V).
lower_node(val(_, call(val(_, decay(fun(_, id(zreturn)))), [X])), Ctx, v(const(0), void)) -->
    env(Env), { lookup_ordinary(Env, zreturn, fn(_, zreturn, _)) }, !,
    lower(X, Ctx, V0),
    convert(V0, ptr(void), v(V, _)),
    term(ret(V)).
% libpizlo's allocator, as FilPizlonator's one-argument void* intrinsic.
% Do not redirect zgc_free to free: glibc's free itself calls zgc_free.
lower_node(val(ptr(void), call(val(_, decay(fun(_, id(zgc_alloc)))), [Size])), Ctx, v(Addr, ptr(void))) -->
    env(Env), { lookup_ordinary(Env, zgc_alloc, fn(_, zgc_alloc, _)) }, !,
    lower(Size, Ctx, V0),
    % Size is already elaborated and checked, unlike __builtin_alloca's
    % syntax operand (which needs assign_convert's assignment check).
    converted(V0, ulong, v(N, _)),
    let(p, alloc(16), [N], Addr).
lower_node(val(_, call(XF, XArgs)), Ctx, R) --> !,         % 6.5.2.2
    callee(XF, Ctx, Callee0, func(RetType, Ps, _)),
    {   Ps == unspecified
    ->  ParamTypes = [],
        (   Callee0 = global(S), \+ op_kind(setjmp(S), setjmp) -> Callee = unproto(S)
        ;   Callee = Callee0
        )
    ;   ParamTypes = Ps, Callee = Callee0
    },
    call_args(XArgs, ParamTypes, Ctx, IRArgs0),
    env(Env),
    { memtype(RetType), ret_shape(RetType, Env, unknown, sret) -> NSret = 1 ; NSret = 0 },
    pad_args(IRArgs0, NSret, IRArgs),
    call_result(Callee, RetType, IRArgs, Ctx, R).
lower_node(val(_, builtin(Name, Args)), Ctx, R) --> !,
    builtin(Name, Args, Ctx, R).
lower_node(val(T, bit_cast(XA)), Ctx, R) --> !,
    % The operand's bytes stored, then loaded as T (c_types bit_castable/3).
    lower(XA, Ctx, v(V, A)),
    local_slot(T, Tmp),
    store_typed(A, V, Tmp),
    loaded(T, Tmp, Ctx, R).
lower_node(val(_, cast(TN, XV)), Ctx, R) --> !,            % 6.5.4
    evaluated_type(TN, Ctx, Type),
    lower(XV, Ctx, Value0),
    converted(Value0, Type, R).
lower_node(val(_, lowered(V)), _, V) --> !.
lower_node(val(_, va_arg(TN, XA)), Ctx, v(Tmp, Type)) -->  % 7.16.1.1
    evaluated_type(TN, Ctx, Type),
    { su(Type) }, !,
    % A struct or union is in consecutive 8-byte cells of the packet,
    % as the caller passed it: one va_arg per eightbyte, a pointer one
    % with its capability.
    % A long double member is one 16-aligned x cell (va_cells/5).
    env(Env),
    { ctx_loc(Ctx, Loc), eightbytes(Type, Env, Loc, Ebs0),
      leaves(Type, Env, 0, Leaves, []),
      va_cells(Ebs0, Leaves, Type, Loc, Ebs) },
    lower(XA, Ctx, v(P, _)),
    va_words(Ebs, P, Words),
    local_slot(Type, Tmp),
    store_words(Ebs, Words, Tmp).
lower_node(val(_, va_arg(TN, XA)), Ctx, v(V, Type)) --> !, % 7.16.1.1
    evaluated_type(TN, Ctx, Type),
    { ctx_loc(Ctx, Loc),
      ( type_class(Type, K), memberchk(Type, [int, uint, long, ulong, llong, ullong, double, ldouble, ptr(_)])
      -> true
      ; sema_error(Loc, 'unsupported va_arg type ~w', [Type]) ) },
    lower(XA, Ctx, v(P, _)),
    let(K, va_arg, [P], V).
% The operand of sizeof is evaluated only when it has a variable length
% array type, whose size is then known only at run time (6.5.3.4p2).
lower_node(val(_, sizeof(TN)), Ctx, v(Size, ulong)) --> % 6.5.3.4
    { TN = type(_, _) }, !,
    env(Env),
    { ctx_loc(Ctx, Loc), type_name_type(TN, Type0, Env, _) },
    (   { vla_type(Type0) }
    ->  evaluated_type(TN, Ctx, Type),
        extent(Type, Ctx, Size)
    ;   { type_size(TN, Env, Loc, Size0), Size = const(Size0) }
    ).
% sizeof (T[]){...}: the compound literal's array type is completed by
% its initializer (6.5.2.5p3, 6.7.9p22); the operand is not evaluated.
lower_node(val(_, sizeof(obj(array(_, none), complit(TN, Init)))), Ctx,
           v(const(Size), ulong)) --> !,
    env(Env),
    { ctx_loc(Ctx, Loc), type_name_type(TN, T0, Env, Env1),
      complete_array(T0, Init, T, Loc, Env1, whole),
      type_size_align(T, Env1, Size, _) }.
lower_node(val(_, sizeof(X)), Ctx, v(Size, ulong)) --> !,
    (   { tree_type(X, T), vla_type(T) }
    ->  place(X, Ctx, lv(_, Type)),
        extent(Type, Ctx, Size)
    ;   env(Env),
        { tree_type(X, Type), ctx_loc(Ctx, Loc),
          catch(sizeof_size(Type, Env, Size0), bad(Why),
                sema_error(Loc, 'sizeof: ~w', [Why])),
          Size = const(Size0) }
    ).
lower_node(val(_, alignof(TN)), Ctx, v(const(Align), ulong)) --> !,
    env(Env),
    { ctx_loc(Ctx, Loc),
      type_name_type(TN, Type0, Env, Env1), supported(Type0, Loc),
      element_type(Type0, Type),
      catch(type_size_align(Type, Env1, _, Align0), bad(Why),
            sema_error(Loc, 'alignof: ~w', [Why])),
      (   TN = type(Specs, Syntax),
          inherited_alignment(Specs, Syntax, Env, [align(A)])
      ->  Align = A
      ;   Align = Align0
      ) }.
lower_node(val(_, alignof_expr(X)), Ctx, v(const(A), ulong)) --> !,
    env(Env),
    { ctx_loc(Ctx, Loc),
      catch(expr_alignment(X, Env, A), bad(Why),
            sema_error(Loc, 'alignof: ~w', [Why])) }.
% offsetof with a variable array index (GCC and clang accept
% offsetof(struct seccomp_data, args[x])) is computed at run time.
lower_node(val(_, offsetof(TN, Path)), Ctx, v(V, ulong)) --> !,
    env(Env),
    (   { catch(const_value(offsetof(TN, Path), Env, V0, _), not_constant, fail) }
    ->  { V = const(V0) }
    ;   { ctx_loc(Ctx, Loc), type_name_type(TN, T, Env, Env1),
          ( memberchk(index(_), Path) -> true ; sema_error(Loc, 'bad offsetof', []) ) },
        runtime_offset(Path, T, Env1, Ctx, const(0), V)
    ).
lower_node(val(_, stmtexpr(at(_, block(Items)))), Ctx, R) --> % GNU ({ ... })
    save_scope(Scope), env(Env), { cleanup_keys(Env, Outer) },
    statement_expression_items(Items, Ctx, R0),
    leaving(Outer, Ks),
    (   { Ks \== [], R0 = v(A, T), memtype(T) }  % the value, before them
    ->  local_slot(T, A1), copy_object(T, A, A1), { R = v(A1, T) }
    ;   { R = R0 }
    ),
    run_cleanups(Ks),
    restore_scope(Scope).

% converted(+Value0, +Type, -R)//: R is Value0 converted to Type, as
% assignment and casts convert, the elaborator having judged that they
% may: to void it is nothing, a struct or union stays its address.
converted(_, void, v(const(0), void)) --> !.
converted(Value0, Type, R) -->                  % _Complex is a struct here
    { complex_type(Type, _) ; Value0 = v(_, From), complex_type(From, _) }, !,
    convert(Value0, Type, R).
converted(v(Addr, _), Type, v(Addr, Type)) --> { su(Type) }, !.

converted(Value0, Type, R) --> convert(Value0, Type, R).

% loaded(+U, +Addr, +Ctx, -R)//: R is the value of type U stored at
% Addr: a struct or union stands for its address.
loaded(U, Addr, _, v(Copy, U)) --> { U = vec(_, _, _) }, !,
    local_slot(U, Copy),
    vector_access(read, U, Addr),
    copy_object(U, Addr, Copy).
loaded(U, Addr, _, v(Addr, U)) --> { su(U) }, !.
loaded(U, Addr, Ctx, v(V, U)) --> load_typed(U, Addr, Ctx, V).

% decayed(+P, +T, +Ctx, -R)//: R, of pointer type T, points at the
% object or function P. A function's address is copied into a temp;
% setjmp's has none, since it is an intrinsic.
decayed(lv(Addr, _), T, _, v(Addr, U)) --> { unqualified(T, U) }.
decayed(fd(global(Sym), _), _, Ctx, _) -->
    { op_kind(setjmp(Sym), setjmp) }, !,
    { ctx_loc(Ctx, Loc),
      sema_error(Loc, 'setjmp requires a direct call, not a function pointer', []) }.
decayed(fd(global(Sym), Type), _, _, v(Addr, ptr(Type))) --> !,
    let(p, copy, [global(Sym)], Addr).
decayed(fd(Callee, Type), _, _, v(Callee, ptr(Type))) --> [].

%! place(+X, +Ctx, -P)// is det.
%
%  P is lv(Addr, Type), the object that the typed tree X designates, or
%  fd(Callee, Type) for a function: lower//3's counterpart for lvalues.
place(X, Ctx, P) -->
    typed_origin(X, Ctx, Parent), place_node(X, Ctx, P), restore_origin(Parent).

place_node(obj(_, id(Name)), _, P) --> !,
    id_place(Name, P).
place_node(fun(_, id(Name)), _, P) --> !, env(Env),
    { lookup_ordinary(Env, Name, Binding) },
    binding_obj(Binding, P).
place_node(obj(_, predefined(_)), Ctx, lv(Addr, array(char, N))) --> !,  % 6.4.2.2
    env(Env0),
    { Ctx = ctx(Func, _, _, _, _), atom_length(Func, N0), N is N0 + 1,
      func_literal(Func, Sym, Env0, Env) },
    set_env(Env),
    let(p, copy, [global(Sym)], Addr).
place_node(obj(_, str(Bytes)), _, lv(Addr, array(char, N))) --> !,
    env(Env0),
    { new_literal(Bytes, Sym, Env0, Env),
      length(Bytes, N0),
      N is N0 + 1 },
    set_env(Env),
    let(p, copy, [global(Sym)], Addr).
place_node(obj(_, wstr(WideType, Values)), _, lv(Addr, array(WideType, N))) --> !,
    env(Env0),
    { new_literal(w(WideType, Values), Sym, Env0, Env),
      length(Values, N0),
      N is N0 + 1 },
    set_env(Env),
    let(p, copy, [global(Sym)], Addr).
% A compound literal is an unnamed local, initialized where it appears.
place_node(obj(_, complit(TN, Init)), Ctx, lv(Addr, Type)) --> !, % 6.5.2.5
    env(Env),
    { ctx_loc(Ctx, Loc),
      type_name_type(TN, Type00, Env, _),
      ( vla_type(Type00)                                    % 6.5.2.5p1
      -> sema_error(Loc, 'a compound literal cannot have a variable length array type', [])
      ; true ) },
    evaluated_type(TN, Ctx, Type0),
    { complete_array(Type0, Init, Type, Loc, Env, whole),
      check_local_type(Type, Env, Loc, 'compound literal') },
    local_slot(Type, Addr),
    init(Addr, Type, Init, Ctx).
place_node(obj(T, deref(XV)), Ctx, lv(V, U)) --> !,        % 6.5.3.2p4
    lower(XV, Ctx, v(V, PT)),
    { ( PT = ptr(L) -> true ; L = T ), vm_typed(T, L, U) }.
place_node(fun(T, deref(XV)), Ctx, fd(Callee, U)) --> !,
    lower(XV, Ctx, v(V, _)),
    callee_temp(V, Callee),
    { unqualified(T, U) }.
place_node(obj(T, member(XS, F)), Ctx, lv(P, U)) -->       % 6.5.2.3p3
    place(XS, Ctx, lv(Addr, SU)),
    member_lv(Addr, SU, F, Ctx, P, _),
    env(Env),
    {   unqualified(T, U0),
        (   U0 = vec(E, N, A0), member_alignment(obj(T, member(XS, F)), Env, A1)
        ->  A is min(A0, A1), U = vec(E, N, A)      % its accesses' alignment
        ;   U = U0
        )
    }.
place_node(obj(T, vlane(XS, XI)), Ctx, lv(P, U)) -->     % GNU vectors
    place(XS, Ctx, lv(Addr, _)),
    { unqualified(T, U) },
    lower(XI, Ctx, VI),
    ptr_offset(add, v(Addr, ptr(U)), U, VI, Ctx, v(P, _)).
place_node(obj(_, bitfield(member(XS, F), W)), Ctx, bits(P, T, Pos, W)) --> % 6.7.2.1p10
    place(XS, Ctx, lv(Addr, SU)),
    env(Env),
    { member_layout(SU, F, Env, T, Off, bits(Pos, W)) },
    offset(Addr, Off, P).

id_place(Name, P) -->
    env(Env),
    { lookup_ordinary(Env, Name, Binding) },
    binding_obj(Binding, P),
    ( { Binding = gvar(_, Sym, _, _), P = lv(tmp(T), _) }
    -> binding_context(Name, Binding), record(hint(T, named(global(Sym), address)))
    ; [] ).

/* An object is read and written through its place: lv(Addr, Type), or
   bits(Addr, Type, Pos, W), a bit-field of W bits from bit Pos of the
   Type at Addr. A bit-field is read by shifting it to the bottom of its
   unit, extended by its type's sign, and written by merging it into the
   unit; its value has its promoted type (bitfield_promotion/3). */

% place_loaded(+P, +U, +Ctx, -R)//: R is the value, of type U, of the
% object at place P.
place_loaded(lv(Addr, PU), U, Ctx, v(V, U)) -->         % its access's alignment
    { PU = vec(_, _, _) }, !, loaded(PU, Addr, Ctx, v(V, _)).
place_loaded(lv(Addr, _), U, Ctx, R) --> loaded(U, Addr, Ctx, R).
place_loaded(bits(Addr, T, Pos, W), _, Ctx, R) -->
    place_read(bits(Addr, T, Pos, W), Ctx, R).

% place_read(+P, +Ctx, -R)//: R is the scalar value at place P.
place_read(lv(P, U), Ctx, R) --> { U = vec(_, _, _) }, !, loaded(U, P, Ctx, R).
place_read(lv(P, U), _, v(P, U)) --> { complex_type(U, _) }, !.   % as a struct's
place_read(lv(P, U), Ctx, v(Cur, U)) --> load_typed(U, P, Ctx, Cur).
place_read(bits(Addr, T, Pos, W), Ctx, R) -->
    load_typed(T, Addr, Ctx, Unit),
    { type_class(T, K), class_bits(K, KB), Up is KB - Pos - W },
    shifted(K, shl, Unit, Up, V1),
    bits_extended(T, W, V1, R).

% place_write(+P, +Value0, +Ctx, -R)//: store Value0, converted, at place
% P; R is the value stored.
place_write(lv(P, U), Value0, _, R) -->
    converted(Value0, U, R),
    { R = v(V, _) },
    store_typed(U, V, P).
place_write(bits(Addr, T, Pos, W), Value0, Ctx, R) -->
    convert(Value0, T, v(V, _)),
    load_typed(T, Addr, Ctx, Unit),
    { type_class(T, K), class_bits(K, KB),
      Mask is ((1 << W) - 1) << Pos,
      Keep is \Mask /\ ((1 << KB) - 1) },
    let(K, and, [Unit, const(Keep)], Kept),
    shifted(K, shl, V, Pos, V1),
    let(K, and, [V1, const(Mask)], Field),
    let(K, or, [Kept, Field], New),
    store_typed(T, New, Addr),
    { Up is KB - W },
    shifted(K, shl, V, Up, V2),
    bits_extended(T, W, V2, R).

% bits_extended(+T, +W, +V, -R)//: R is the W-bit field at the top of V,
% of T's class, moved down and extended as T's sign says, of the
% bit-field's promoted type.
bits_extended(T, W, V, R) -->
    { type_class(T, K), class_bits(K, KB), Down is KB - W,
      int_info(T, _, Sign), ( Sign == signed -> Op = sar ; Op = shr ),
      bitfield_promotion(T, W, P) },
    shifted(K, Op, V, Down, V1),
    convert(v(V1, T), P, R).

% shifted(+K, +Op, +V, +N, -R)//: R is V shifted by N bits.
shifted(_, _, V, 0, V) --> !.
shifted(K, Op, V, N, R) --> let(K, Op, [V, const(N)], R).

class_bits(w, 32).
class_bits(l, 64).

% load_typed(+Type, +Addr, +Ctx, -V)//: V is the scalar of Type loaded
% from Addr.
load_typed(Type, Addr, Ctx, V) -->
    (   { load_op(Type, Class, Op) } -> let(Class, load(Op), [Addr], V)
    ;   { ctx_loc(Ctx, Loc),
          sema_error(Loc, 'loading a ~w value is not supported yet', [Type]) }
    ).

% load_op(+Type, -Class, -Op): Class and load Op hold a scalar of Type:
% an integer narrower than 8 bytes is loaded extended into a w.
load_op(Type, Class, Op) :-
    int_info(Type, Size, Sign), !,
    type_class(Type, Class),
    ( Size =:= 8 -> Op = l ; narrow_type(Op, Size, Sign) ).
load_op(Type, Class, Class) :- type_class(Type, Class).

% store_typed(+Type, +V, +Addr)//: store value V of Type at Addr; a
% struct or union V is the address of the value, copied.
store_typed(Type, V, Addr) -->
    { Type = vec(_, _, _) }, !, env(Env),
    { eightbytes(Type, Env, unknown, Ebs) },
    (   { forall(member(eb(_, N, _), Ebs), N =:= 8) }
    ->  vector_chunks_loaded(Ebs, V, Xs),
        vector_access(write, Type, Addr),
        vector_chunks_stored(Ebs, Xs, Addr)
    ;   vector_access(write, Type, Addr), copy_object(Type, V, Addr)
    ).
store_typed(Type, V, Addr) --> { memtype(Type) }, !, copy_object(Type, V, Addr).
store_typed(Type, V, Addr) -->
    { store_width(Type, Width) },
    emit(store(Width, V, Addr)).

% store_width(+Type, -Width): Width is the store of a scalar of Type.
store_width(ptr(_), p) :- !.
store_width(float, s) :- !.
store_width(double, d) :- !.
store_width(ldouble, x) :- !.
store_width(Type, Width) :-
    int_info(Type, Size, _),
    width_bytes(Width, Size), memberchk(Width, [b, h, w, l]), !.

% offset(+Addr, +Off, -P)//: P is the pointer Addr + Off (Addr itself
% for 0, with no instruction).
offset(Addr, 0, Addr) --> !.
offset(Addr, Off, P) --> let(p, add, [Addr, const(Off)], P).

%! builtin(+Name, +Args, +Ctx, -R)// is det.
%
%  R is the value of a call of builtin Name, which no declaration
%  shadows, on source arguments Args. Elaboration (c_types.pl, with
%  builtin_type/2 and the *_builtin tables) types the call and marks it
%  val(T, builtin(Name, Args)); the clauses here say what code it
%  lowers to. Arguments no clause accepts are an error.
builtin('__builtin_va_start', [A, _], Ctx, v(const(0), void)) --> !,
    env(Env),
    { ctx_loc(Ctx, Loc),
      ( lookup_ordinary(Env, builtin(va_args), Cursor) -> true
      ; sema_error(Loc, 'va_start outside a variadic function', []) ) },
    rval(A, Ctx, v(P, _)),
    emit(store(p, Cursor, P)).
builtin('__builtin_va_copy', [A, B], Ctx, v(const(0), void)) --> !,
    rval(A, Ctx, v(P, _)), rval(B, Ctx, v(Q, _)),
    let(p, load(p), [Q], V), emit(store(p, V, P)).
builtin('__builtin_va_end', [A], Ctx, v(const(0), void)) --> !,
    rval(A, Ctx, _).
builtin(Name, [], _, v(const(V), Type)) -->
    { float_builtin(Name, Type, V) }, !.
builtin('__builtin_constant_p', [Expr], _, v(const(V), int)) --> !,
    env(Env),
    { builtin_constant_p(Expr, Env, V) }.
builtin(Name, Args, _, v(const(V), ulong)) -->
    env(Env), { object_size(Name, Args, Env, V) }, !.
builtin('__builtin_unreachable', [], _, v(const(0), void)) --> !,
    term(unreachable).
% __builtin_trap() stops the program, as clang's llvm.trap does; the
% IR's unreachable is a trap instruction.
builtin('__builtin_trap', [], _, v(const(0), void)) --> !,
    term(unreachable).
% filcc's __builtin_frame_address(0) is the frame's address as an
% integer, without a capability; at a nonzero level it is a run-time
% error with the reason below, which nanofil calls zsafety_error with.
% nanofil cannot express the frame's address (no IR term), so level 0
% is refused.
builtin('__builtin_frame_address', [A], Ctx, R) --> !,
    env(Env0),
    { ctx_loc(Ctx, Loc),
      (   catch(const_value(A, Env0, Level, _), not_constant, fail) -> true
      ;   sema_error(Loc, '__builtin_frame_address needs a constant level', [])
      ),
      (   Level =:= 0
      ->  sema_error(Loc, '__builtin_frame_address(0) is not supported: nanofil cannot express the frame address', [])
      ;   true
      ),
      new_literal(`cannot use __builtin_frame_address with nonzero argument.`, Sym, Env0, Env) },
    set_env(Env),
    let(p, copy, [global(Sym)], Addr),
    emit(call(void, global(zsafety_error), [arg(p, Addr)])),
    convert(v(const(0), int), ptr(void), R).
builtin('__builtin_alloca', [Size], Ctx, v(Addr, ptr(void))) --> !,
    rval(Size, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(Size, V0, ulong, Loc, v(N, _)),
    let(p, alloc(16), [N], Addr).
% The sign builtins (c_types' sign_builtin/3) clear or copy the sign
% bit: of a float or double through its bits, of a long double through
% bit 15 of the 16-bit sign and exponent at byte 8 of its 80, in memory.
builtin(Name, Args, Ctx, v(R, T)) -->
    { sign_builtin(Name, Op, T) }, !,
    { ctx_loc(Ctx, Loc),
      (   ( Op == abs -> length(Args, 1) ; length(Args, 2) ) -> true
      ;   sema_error(Loc, 'wrong number of arguments to ~w', [Name])
      ) },
    sign_args(Args, T, Ctx, Xs),
    sign_result(T, Op, Xs, Ctx, R).
% A square root builtin (c_types' root_builtin/3) is the IR's sqrt
% under -fno-math-errno, else a call of libm's F, which sets errno.
builtin(Name, [A], Ctx, v(D, T)) -->
    { root_builtin(Name, F, T) }, !,
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, T, Loc, v(X, _)),
    { type_class(T, K) },
    (   { getenv('NANOFIL_MATH_ERRNO', '0') }
    ->  let(K, sqrt, [X], D)
    ;   { T == ldouble }
    ->  { sema_error(Loc, '~w under -fmath-errno is not supported', [Name]) }
    ;   fresh(D),
        emit(call(result(D, K), global(F), [arg(K, X)]))
    ).
% A trunc builtin (c_types' trunc_builtin/2): a magnitude below Big, the
% first with no fraction bits, goes through the integer it truncates to
% and takes back x's sign; anything else is integral, infinite or a NaN.
builtin(Name, [A], Ctx, R) -->
    { trunc_builtin(Name, T) }, !,
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, T, Loc, v(X, _)),
    { trunc_format(T, K, IK, ToInt, FromInt, Big) },
    sign_result(T, abs, [X], Ctx, Ax),
    let(w, cmp(lt, K), [Ax, const(Big)], Small),
    label(LA), label(LB), label(LJoin),
    term(branch(Small, LA, LB)),
    start(LA), let(IK, ToInt, [X], I), let(K, FromInt, [I], F0),
    sign_result(T, copysign, [F0, X], Ctx, RA), here(LA1),
    term(goto(LJoin)),
    start(LB), let(K, add, [X, const(0)], RB), here(LB1),
    term(goto(LJoin)),
    join_arms(T, LJoin, LA1-RA, LB1-RB, R).
builtin(Name, [A], Ctx, v(D, double)) -->
    { libm_builtin(Name, F) }, !,
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, double, Loc, v(X, _)),
    fresh(D),
    emit(call(result(D, d), global(F), [arg(d, X)])).
% __builtin_isnan(x): x is unordered with itself. A float compares as
% itself; anything else (double, long double, an integer) as a double,
% which keeps a NaN a NaN and makes no other value one.
builtin('__builtin_isnan', [A], Ctx, v(N, int)) --> !,
    rval(A, Ctx, V0),
    (   { V0 = v(X, float) } -> { K = s }
    ;   { ctx_loc(Ctx, Loc) },
        assign_convert(A, V0, double, Loc, v(X, _)), { K = d }
    ),
    let(w, cmp(uo, K), [X, X], N).
% The classification builtins (c_types' classify_builtin/1) read the
% float's bits: Abs is them without the sign; Inf and MinNormal are
% the format's infinity and smallest normal magnitude.
builtin('__builtin_fpclassify', [Nan, Inf, Normal, Sub, Zero, A], Ctx, v(N, int)) -->
    rval(A, Ctx, v(X, ldouble)), !,
    ld_classes(X, Ctx, c(IsNan, IsInf, IsNormal, IsSub, IsZero, _, _)),
    class_sum([IsNan-Nan, IsInf-Inf, IsNormal-Normal, IsSub-Sub, IsZero-Zero],
              Ctx, const(0), N).
builtin('__builtin_fpclassify', [Nan, Inf, Normal, Sub, Zero, A], Ctx, v(N, int)) --> !,
    float_bits(A, Ctx, f(K, _, Abs, InfBits, MinNormal)),
    let(w, cmp(ugt, K), [Abs, InfBits], IsNan),
    let(w, cmp(eq, K), [Abs, InfBits], IsInf),
    normal_flag(K, Abs, InfBits, MinNormal, IsNormal),
    let(w, cmp(eq, K), [Abs, const(0)], IsZero),
    let(w, cmp(ult, K), [Abs, MinNormal], Small),
    let(w, sub, [Small, IsZero], IsSub),
    class_sum([IsNan-Nan, IsInf-Inf, IsNormal-Normal, IsSub-Sub, IsZero-Zero],
              Ctx, const(0), N).
builtin('__builtin_signbitf', [A], Ctx, R) --> !,
    builtin('__builtin_signbit', [cast(type([tspec(float)], base), A)], Ctx, R).
% A long double's sign is the top bit of its 80, stored to memory: bit
% 15 of the 16-bit sign and exponent at byte 8.
builtin(Name, [A], Ctx, v(N, int)) -->
    { memberchk(Name, ['__builtin_signbit', '__builtin_signbitl']) },
    rval(A, Ctx, V0),
    { Name == '__builtin_signbitl' ; V0 = v(_, ldouble) }, !,
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, ldouble, Loc, v(X, _)),
    local_slot(ldouble, Slot),
    store_typed(ldouble, X, Slot),
    let(p, add, [Slot, const(8)], Top),
    load_typed(ushort, Top, Ctx, Exp),
    let(w, shr, [Exp, const(15)], N).
builtin(Name, [A], Ctx, v(N, int)) -->
    { classify_builtin(Name) },
    rval(A, Ctx, v(X, ldouble)), !,
    ld_classes(X, Ctx, C),
    ld_classified(Name, C, N).
builtin(Name, [A], Ctx, v(N, int)) -->
    { classify_builtin(Name) }, !,
    float_bits(A, Ctx, f(K, Bits, Abs, InfBits, MinNormal)),
    classified(Name, K, Bits, Abs, InfBits, MinNormal, N).
% __builtin_flt_rounds(): libc's fegetround() reads the x87 control
% word, as clang's lowering does, and its FE_* value R (0, 0x400, 0x800,
% 0xc00) maps to FLT_ROUNDS by (0x2D >> (R >> 9)) & 3, clang's formula.
builtin('__builtin_flt_rounds', [], _, v(N, int)) --> !,
    fresh(R),
    emit(call(result(R, w), global(fegetround), [])),
    let(w, shr, [R, const(9)], S),
    let(w, shr, [const(0x2D), S], M),
    let(w, and, [M, const(3)], N).
% The atomics c_types leaves as builtins (atomic_builtin/4): pointer
% loads and stores at any order, which Fil-C's helpers make single-copy
% atomic, a sequentially consistent integer store, the store and a
% fence, any store to an _Atomic object, and __c11_atomic_init's plain
% store. The order is a constant without side effects.
builtin(Name, [P, _], Ctx, v(D, T)) -->
    { memberchk(Name, ['__atomic_load_n', '__c11_atomic_load']) }, !,
    rval(P, Ctx, v(Addr, ptr(T0))),
    { unqualified(T0, T) },
    let(p, atomic_load(p), [Addr], D).
builtin(Name, [P, V|O], Ctx, v(const(0), void)) -->
    { memberchk(Name-O, ['__atomic_store_n'-[_], '__c11_atomic_store'-[_],
                         '__c11_atomic_init'-[]]) }, !,
    rval(P, Ctx, v(Addr, ptr(T0))),
    rval(V, Ctx, V0),
    { unqualified(T0, T), ctx_loc(Ctx, Loc) },
    assign_convert(V, V0, T, Loc, v(X, _)),
    (   { O = [OE] } -> env(Env), { const_value(OE, Env, Order, _) },
        atomic_stored(T, X, Addr, Order)
    ;   store_typed(T, X, Addr)
    ).
% A seq_cst thread fence is mfence; x86-64 already orders loads and
% stores for the others, and a signal fence orders nothing a thread sees.
builtin(Name, [OE], _, v(const(0), void)) -->
    { memberchk(Name, ['__c11_atomic_thread_fence', '__c11_atomic_signal_fence',
                       '__atomic_thread_fence', '__atomic_signal_fence']) }, !,
    env(Env),
    (   { const_value(OE, Env, 5, _), atom_concat(_, '_thread_fence', Name) }
    ->  emit(fence)
    ;   []
    ).

% The read-modify-writes (c_types atomic_builtin/4): a cas loop, or one
% cas to compare and exchange. A __c11 fetch-and-op of a pointer returns
% the old address without a capability, as filcc's does.
builtin(Name, [P, V|_], Ctx, R) -->
    { rmw_builtin(Name, Family, Op, Which) }, !,
    rmw_arg_aligned(P, Ctx),
    rval(P, Ctx, v(Addr, ptr(T0))),
    rval(V, Ctx, V0),
    { unqualified(T0, T), ctx_loc(Ctx, Loc) },
    (   { T = atomic(S, Size) }                   % exchange (c_types)
    ->  assign_convert(V, V0, S, Loc, V1),
        atomic_su_word(S, Size, V1, Ctx, W), { atomic_word(Size, WT) },
        rmw(WT, Addr, xchg, v(W, WT), Ctx, v(Old, _), _),
        local_slot(T, Slot), store_typed(WT, Old, Slot), { R = v(Slot, S) }
    ;   atomic_rmw_value(Family, Op, Which, T, Addr, V, V0, Loc, Ctx, R)
    ).
builtin(Name, [P, E, D|_], Ctx, v(Eq, bool)) -->
    { memberchk(Name, ['__c11_atomic_compare_exchange_strong',
                       '__c11_atomic_compare_exchange_weak',
                       '__atomic_compare_exchange_n']) }, !,
    rmw_arg_aligned(P, Ctx),
    rval(P, Ctx, v(Addr, ptr(T0))),
    rval(E, Ctx, v(EAddr, _)),
    rval(D, Ctx, D0),
    { unqualified(T0, T), ctx_loc(Ctx, Loc) },
    (   { T = atomic(S, Size) }                   % c_types atomic_su_type/3
    ->  assign_convert(D, D0, S, Loc, D1), { atomic_word(Size, WT) },
        atomic_su_word(S, Size, v(EAddr, S), Ctx, Expected),
        atomic_su_word(S, Size, D1, Ctx, New),
        local_slot(T, Slot)
    ;   assign_convert(D, D0, T, Loc, v(New, _)), { WT = T },
        load_typed(T, EAddr, Ctx, Expected)
    ),
    cas_once(WT, Addr, Expected, New, Got, Eq),
    % *Expected gets *P only on failure (7.17.7.4p2).
    label(LF), label(LJ),
    term(branch(Eq, LJ, LF)),
    start(LF),
    (   { T = atomic(S, _) }
    ->  store_typed(WT, Got, Slot), copy_object(S, Slot, EAddr)
    ;   store_typed(T, Got, EAddr)
    ),
    term(goto(LJ)),
    start(LJ).
builtin(Name, [P, O, N|_], Ctx, R) -->
    { memberchk(Name-Which, ['__sync_val_compare_and_swap'-val,
                             '__sync_bool_compare_and_swap'-bool]) }, !,
    rmw_arg_aligned(P, Ctx),
    rval(P, Ctx, v(Addr, ptr(T0))),
    rval(O, Ctx, O0), rval(N, Ctx, N0),
    { unqualified(T0, T), ctx_loc(Ctx, Loc) },
    assign_convert(O, O0, T, Loc, v(Expected, _)),
    assign_convert(N, N0, T, Loc, v(New, _)),
    cas_once(T, Addr, Expected, New, Got, Eq),
    { Which == val -> R = v(Got, T) ; R = v(Eq, bool) }.
builtin('__sync_lock_release', [P|_], Ctx, v(const(0), void)) --> !,
    rval(P, Ctx, v(Addr, ptr(T0))),
    { unqualified(T0, T) },
    atomic_stored(T, const(0), Addr, 3).
builtin('__sync_synchronize', [], _, v(const(0), void)) --> !, emit(fence).
builtin('__atomic_test_and_set', [P, _], Ctx, v(Set, bool)) --> !,
    rval(P, Ctx, v(Addr, _)),
    rmw(uchar, Addr, xchg, v(const(1), uchar), Ctx, v(Old, _), _),
    let(w, cmp(ne, w), [Old, const(0)], Set).
builtin('__atomic_clear', [P, OE], Ctx, v(const(0), void)) --> !,
    rval(P, Ctx, v(Addr, _)),
    env(Env), { const_value(OE, Env, Order, _) },
    atomic_stored(uchar, const(0), Addr, Order).

builtin(zhas_union, [P], Ctx, v(const(0), void)) --> !, rval(P, Ctx, _).
builtin('__builtin_assume_aligned', [P|Rest], Ctx, R) --> !,
    rval(P, Ctx, VP),
    rvals_discarded(Rest, Ctx),
    { ctx_loc(Ctx, Loc) },
    assign_convert(P, VP, ptr(void), Loc, R).
% x86 CPU dispatch, as clang lowers it: __builtin_cpu_init calls the
% runtime's __cpu_indicator_init, and __builtin_cpu_supports and
% __builtin_cpu_is read a 32-bit word of __cpu_model or __cpu_features2
% (c_types cpu_feature/4, cpu_model_value/3). The argument is a string
% literal; an unknown feature string is 0, an unknown cpu_is name refused.
builtin('__builtin_cpu_init', [], _, v(const(0), void)) --> !,
    fresh(T), emit(call(result(T, w), global('__cpu_indicator_init'), [])).
builtin(Name, Args, Ctx, v(N, int)) -->
    { memberchk(Name, ['__builtin_cpu_supports', '__builtin_cpu_is']) }, !,
    { ctx_loc(Ctx, Loc),
      (   Args = [str(Bytes)] -> atom_codes(F, Bytes)
      ;   sema_error(Loc, '~w needs a string literal', [Name])
      ) },
    (   { Name == '__builtin_cpu_supports' }
    ->  (   { cpu_feature(F, Sym, Off, Mask) }
        ->  cpu_word(Sym, Off, Ctx, W), let(w, and, [W, const(Mask)], M),
            let(w, cmp(eq, w), [M, const(Mask)], N)
        ;   { N = const(0) }
        )
    ;   { cpu_model_value(F, Off, V) -> true
        ; sema_error(Loc, 'invalid cpu name ~w for __builtin_cpu_is', [F]) },
        cpu_word('__cpu_model', Off, Ctx, W),
        let(w, cmp(eq, w), [W, const(V)], N)
    ).
builtin('__builtin_expect', [A, B], Ctx, R) --> !,
    rval(A, Ctx, VA),
    rval(B, Ctx, _),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, VA, long, Loc, R).
builtin(Name, Args, Ctx, R) -->
    { overflow_builtin(Name, Op, Fixed) }, !,
    checked_arithmetic(Args, Op, Fixed, Ctx, R).
% __builtin_ia32_rdtsc, _rdtsc's builtin, is the rdtsc instruction
% (asm_fixed, as its inline asm is): edx:eax as one unsigned long long.
builtin('__builtin_ia32_rdtsc', [], Ctx, R) --> !,
    asm_fixed_temps([a, d], Outs), { Outs = [a-A, d-D] },
    emit(asm_fixed(rdtsc, [], Outs)),
    convert(v(A, uint), ullong, Lo), convert(v(D, uint), ullong, Hi0),
    binary(shl, Hi0, v(const(32), int), Ctx, Hi),
    binary(or, Hi, Lo, Ctx, R).
% GNU vector builtins (c_types vector_builtin/3, generic_vector_builtin/1),
% computed element by element: each operand is converted to its
% parameter's type, its elements loaded from the copy it is, and the
% result's elements stored to a new local (vector_op//6).
builtin(Name, Args, Ctx, R) -->
    { vector_builtin(Name, Ps, Ret) }, !,
    { ctx_loc(Ctx, Loc), length(Args, NA), length(Ps, NP),
      ( NA =:= NP -> true ; sema_error(Loc, 'wrong arguments to ~w', [Name]) ),
      atom_concat('__builtin_ia32_', Short, Name) },
    vector_args(Args, Ps, Ctx, Vs),
    vector_op(Short, Args, Vs, Ret, Ctx, R).
builtin(Name, Args, Ctx, R) -->
    { generic_vector_builtin(Name) }, !,
    env(Env),
    { ctx_loc(Ctx, Loc),
      (   vector_builtin_type(Name, Args, Env, T) -> true
      ;   sema_error(Loc, 'wrong arguments to ~w', [Name])
      ) },
    generic_vector_op(Name, Args, T, Ctx, R).
builtin(Name, [A], Ctx, R) -->
    { bit_builtin(Name, Op, Type) }, !,
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, Type, Loc, V1),
    convert(V1, ulong, v(X, _)),
    { int_info(Type, Bytes, _), Bits is 8 * Bytes },
    bit_count(Op, Bits, X, N),
    convert(v(N, long), int, R).
builtin(Name, [A], Ctx, R) -->
    { builtin_type(Name, Type), atom_concat('__builtin_bswap', _, Name) }, !,
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, Type, Loc, V1),
    convert(V1, ulong, v(X, _)),
    { int_info(Type, Bytes, _), Last is Bytes - 1,
      numlist(1, Last, Is) },
    swapped_bytes([0|Is], X, Last, none, Y),
    convert(v(Y, ulong), Type, R).

% A rotate by N of a W-bit X is (X << (N & W-1)) | (X >> (-N & W-1)),
% shifted the other way for a right rotate, so N = 0 shifts by nothing.
builtin(Name, [A, B], Ctx, R) -->
    { rotate_builtin(Name, Dir, Type) }, !,
    rval(A, Ctx, VA0), rval(B, Ctx, VB0),
    { ctx_loc(Ctx, Loc), int_info(Type, Bytes, _), Mask is 8 * Bytes - 1 },
    assign_convert(A, VA0, Type, Loc, VA), assign_convert(B, VB0, Type, Loc, VB),
    convert(VA, ulong, v(X, _)), convert(VB, ulong, v(N, _)),
    let(l, and, [N, const(Mask)], S),
    let(l, neg, [N], M), let(l, and, [M, const(Mask)], T),
    { Dir == left -> First = shl, Second = shr ; First = shr, Second = shl },
    let(l, First, [X, S], Y1), let(l, Second, [X, T], Y2),
    let(l, or, [Y1, Y2], Y),
    convert(v(Y, ulong), Type, R).
builtin(Name, _, Ctx, _) -->
    { ctx_loc(Ctx, Loc), sema_error(Loc, 'wrong arguments to ~w', [Name]) }.

% rmw(+U, +Addr, +Op, +V, +Ctx, -Old, -New)//: the atomic
% read-modify-write of the U at Addr, New being Old combined with the
% value V by Op (a binary operator, or xchg, nand, max or min): read the
% U, then repeat a cas of the read value for its combination until the
% cas finds it unchanged (ir.pl). The first read of a pointer is atomic,
% so the pair it combines is one; a float or double goes through its
% bits, compared as an integer. Old and New are those of the cas that
% succeeded.
rmw(U, Addr, Op, V, Ctx, v(Old, U), v(New, U)) -->
    { cas_repr(U, T, K, Bits), type_class(U, KU) },
    (   { T == p } -> let(p, atomic_load(p), [Addr], Old0)
    ;   let(K, load(T), [Addr], B0), from_bits(Bits, B0, Old0)
    ),
    here(LE), label(LL), label(LD), fresh(Old),
    term(goto(LL)),
    start_phi(LL, [phi(Old, KU, [LE-Old0, LB-Got])]),
    rmw_new(Op, v(Old, U), V, U, Ctx, v(New, _)),
    to_bits(Bits, Old, OB), to_bits(Bits, New, NB),
    let(K, cas(T), [OB, NB, Addr], GB),
    cas_equal(K, GB, OB, Eq),
    from_bits(Bits, GB, Got),
    here(LB), term(branch(Eq, LD, LL)),
    start(LD).

% rmw_aligned(+X, +Ctx)//: X, the object tree of an atomic
% read-modify-write, is not an underaligned member (c_types
% underaligned_member/4); rmw_arg_aligned(+P, +Ctx)// is that for the
% object a builtin's pointer argument P takes the address &X of.
rmw_arg_aligned(P, Ctx) -->
    env(Env),
    (   { elaborate(P, Env, val(_, addr(X))) } -> rmw_aligned(X, Ctx)
    ;   []
    ).
rmw_aligned(X, Ctx) -->
    env(Env),
    {   tree_type(X, T0), unqualified(T0, T),
        catch(type_size_align(T, Env, W, _), bad(_), fail),
        underaligned_member(X, Env, W, Name)
    ->  ctx_loc(Ctx, Loc),
        sema_error(Loc, 'an atomic read-modify-write of ~w, a member of a packed struct or union, may be misaligned; clang calls libatomic for it, which nanofil does not have', [Name])
    ;   true
    }.

% cas_once(+T, +Addr, +E, +N, -Got, -Eq)//: one cas of the T at Addr from
% E to N; Got is the old value and Eq whether it was E.
cas_once(T, Addr, E, N, Got, Eq) -->
    { cas_repr(T, CT, K, Bits) },
    to_bits(Bits, E, EB), to_bits(Bits, N, NB),
    let(K, cas(CT), [EB, NB, Addr], GB),
    cas_equal(K, GB, EB, Eq),
    from_bits(Bits, GB, Got).

% cas_repr(+U, -T, -K, -Bits): an atomic U is cas(T) of class K; a float
% or double is the cas of its bits (Bits s or d), else Bits is none.
cas_repr(float, uw, w, s) :- !.
cas_repr(double, l, l, d) :- !.
cas_repr(U, T, K, none) :- load_op(U, K, T).

cas_equal(p, A, B, Eq) --> !,
    let(l, ptoi, [A], IA), let(l, ptoi, [B], IB),
    let(w, cmp(eq, l), [IA, IB], Eq).
cas_equal(K, A, B, Eq) --> let(w, cmp(eq, K), [A, B], Eq).

to_bits(none, V, V) --> [].
to_bits(s, V, B) --> let(w, cast, [V], B).
to_bits(d, V, B) --> let(l, cast, [V], B).
from_bits(none, B, B) --> [].
from_bits(s, B, V) --> let(s, cast, [B], V).
from_bits(d, B, V) --> let(d, cast, [B], V).

% rmw_new(+Op, +Old, +V, +U, +Ctx, -New)//: New, of U, is Old combined
% with V by Op.
rmw_new(xchg, _, V, U, _, New) --> !, convert(V, U, New).
rmw_new(nand, Old, V, U, Ctx, New) --> !,
    binary(and, Old, V, Ctx, A), unary(bnot, A, Ctx, B), convert(B, U, New).
rmw_new(Op, Old, V, U, Ctx, New) -->
    { memberchk(Op-Cmp, [max-gt, min-lt]) }, !,
    % Old where Old Cmp V, else V: a mask, so the loop stays one block.
    binary(Cmp, Old, V, Ctx, C), convert(C, U, C1), unary(neg, C1, Ctx, M),
    convert(M, U, M1), binary(and, Old, M1, Ctx, A), unary(bnot, M1, Ctx, NM),
    binary(and, V, NM, Ctx, B), binary(or, A, B, Ctx, O), convert(O, U, New).
rmw_new(Op, Old, V, U, Ctx, New) -->
    binary(Op, Old, V, Ctx, B), convert(B, U, New).

% atomic_stored(+T, +X, +Addr, +Order)//: X, of T, stored atomically at
% Addr with memory order Order: a pointer through Fil-C's helper, which
% is seq_cst at every order, anything else by the store, then a fence
% when seq_cst.
atomic_stored(ptr(_), X, Addr, _) --> !, emit(atomic_store(p, X, Addr)).
atomic_stored(T, X, Addr, Order) -->
    store_typed(T, X, Addr),
    (   { Order =:= 5 } -> emit(fence) ; [] ).

classified('__builtin_isinf_sign', K, Bits, Abs, InfBits, _, N) -->
    let(w, cmp(eq, K), [Abs, InfBits], IsInf),
    let(w, cmp(slt, K), [Bits, const(0)], Neg),
    let(w, and, [IsInf, Neg], T), let(w, add, [T, T], T2),
    let(w, sub, [IsInf, T2], N).
classified('__builtin_isinf', K, _, Abs, InfBits, _, N) -->
    let(w, cmp(eq, K), [Abs, InfBits], N).
classified('__builtin_isfinite', K, _, Abs, InfBits, _, N) -->
    let(w, cmp(ult, K), [Abs, InfBits], N).
classified('__builtin_isnormal', K, _, Abs, InfBits, MinNormal, N) -->
    normal_flag(K, Abs, InfBits, MinNormal, N).
classified('__builtin_signbit', K, Bits, _, _, _, N) -->
    let(w, cmp(slt, K), [Bits, const(0)], N).

% ld_classes(+X, +Ctx, -C)//: C = c(Nan, Inf, Normal, Sub, Zero, IsNormal,
% Neg), 0 or 1 each, for the long double X, read from its stored x87
% bits: E the 15-bit exponent, S the 64-bit significand with its explicit
% integer bit I. As clang's lowering classifies them (measured against
% filcc): a NaN has E = 0x7fff and S other than I alone, or E nonzero
% and no I (an unnormal, pseudo-infinity or pseudo-NaN); an infinity has
% E = 0x7fff and S = I alone; zero and subnormal have E = 0 and no I;
% the rest, a pseudo-denormal (E = 0 with I) included, are fpclassify's
% normal. __builtin_isnormal (IsNormal) wants 0 < E < 0x7fff and I.
ld_classes(X, Ctx, c(NaN, Inf, Normal, Sub, Zero, IsNormal, Neg)) -->
    local_slot(ldouble, Slot), store_typed(ldouble, X, Slot),
    load_typed(ulong, Slot, Ctx, S),
    let(p, add, [Slot, const(8)], Top), load_typed(ushort, Top, Ctx, SE),
    let(w, shr, [SE, const(15)], Neg),
    let(w, and, [SE, const(0x7fff)], E),
    let(w, cmp(eq, w), [E, const(0)], EZ), let(w, xor, [EZ, const(1)], ENZ),
    let(w, cmp(eq, w), [E, const(0x7fff)], EMax), let(w, xor, [EMax, const(1)], ENMax),
    let(w, cmp(slt, l), [S, const(0)], I), let(w, xor, [I, const(1)], NoI),
    let(w, cmp(eq, l), [S, const(0)], SZ),
    let(l, shl, [S, const(1)], F), let(w, cmp(ne, l), [F, const(0)], FNZ),
    let(w, and, [ENZ, NoI], Bad),
    let(w, and, [EMax, FNZ], HiNaN), let(w, or, [Bad, HiNaN], NaN),
    let(w, and, [EMax, I], EI), let(w, xor, [FNZ, const(1)], FZ), let(w, and, [EI, FZ], Inf),
    let(w, and, [EZ, SZ], Zero),
    let(w, xor, [SZ, const(1)], SNZ), let(w, and, [EZ, NoI], EZNoI), let(w, and, [EZNoI, SNZ], Sub),
    let(w, add, [NaN, Inf], C1), let(w, add, [C1, Zero], C2), let(w, add, [C2, Sub], C3),
    let(w, xor, [C3, const(1)], Normal),
    let(w, and, [ENZ, ENMax], Mid), let(w, and, [Mid, I], IsNormal).

ld_classified('__builtin_isinf', c(_, Inf, _, _, _, _, _), Inf) --> [].
ld_classified('__builtin_isinf_sign', c(_, Inf, _, _, _, _, Neg), N) -->
    let(w, and, [Inf, Neg], T), let(w, add, [T, T], T2), let(w, sub, [Inf, T2], N).
ld_classified('__builtin_isfinite', c(NaN, Inf, _, _, _, _, _), N) -->
    let(w, or, [NaN, Inf], T), let(w, xor, [T, const(1)], N).
ld_classified('__builtin_isnormal', c(_, _, _, _, _, IsNormal, _), IsNormal) --> [].

% A normal magnitude is in [MinNormal, Inf): one unsigned compare.
normal_flag(K, Abs, InfBits, MinNormal, N) -->
    let(K, sub, [Abs, MinNormal], D),
    { InfBits = const(I), MinNormal = const(M), R is I - M },
    let(w, cmp(ult, K), [D, const(R)], N).

% class_sum(+Flags, +Ctx, +Acc, -Sum)//: Sum is Acc plus each Flag-E
% pair's flag (0 or 1) times E, E converted to int.
class_sum([], _, Sum, Sum) --> [].
class_sum([Flag-E|Fs], Ctx, Acc, Sum) -->
    rval(E, Ctx, V0), { ctx_loc(Ctx, Loc) },
    assign_convert(E, V0, int, Loc, v(X, _)),
    let(w, mul, [Flag, X], T),
    let(w, add, [Acc, T], Acc1),
    class_sum(Fs, Ctx, Acc1, Sum).

% float_bits(+A, +Ctx, -F)//: F = f(K, Bits, Abs, Inf, MinNormal), the
% bits of A as an integer of class K: a float's at w, anything else's as
% a double at l.
float_bits(A, Ctx, f(K, Bits, Abs, const(Inf), const(MinNormal))) -->
    rval(A, Ctx, V0), { ctx_loc(Ctx, Loc) },
    (   { V0 = v(X, float) }
    ->  { K = w, Inf = 0x7f800000, MinNormal = 0x00800000, Mask = 0x7fffffff },
        let(w, cast, [X], Bits)
    ;   assign_convert(A, V0, double, Loc, v(X, _)),
        { K = l, Inf = 0x7ff0000000000000, MinNormal = 0x0010000000000000,
          Mask = 0x7fffffffffffffff },
        let(l, cast, [X], Bits)
    ),
    let(K, and, [Bits, const(Mask)], Abs).

% sign_args(+Args, +T, +Ctx, -Xs)//: Xs are the values of Args
% converted to T, as to a prototyped parameter.
sign_args([], _, _, []) --> [].
sign_args([A|As], T, Ctx, [X|Xs]) -->
    rval(A, Ctx, V0), { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, T, Loc, v(X, _)),
    sign_args(As, T, Ctx, Xs).

% sign_result(+T, +Op, +Xs, +Ctx, -R)//: R is sign_builtin/3's Op of Xs
% at type T.
sign_result(T, Op, Xs, _, R) -->
    { sign_bits(T, F, K, Sign, Mask) }, !,
    sign_bits_of(Xs, K, Bs),
    (   { Op == abs, Bs = [B] }
    ->  let(K, and, [B, const(Mask)], B1)
    ;   { Bs = [Bx, By] },
        let(K, and, [Bx, const(Mask)], Mx),
        let(K, and, [By, const(Sign)], Sy),
        let(K, or, [Mx, Sy], B1)
    ),
    let(F, cast, [B1], R).
sign_result(ldouble, Op, Xs, Ctx, R) -->
    sign_tops(Xs, Ctx, [Slot-Top|_], [E|Es]),
    (   { Op == abs }
    ->  let(w, and, [E, const(0x7fff)], E1)
    ;   { Es = [Ey] },
        let(w, and, [E, const(0x7fff)], Mx),
        let(w, and, [Ey, const(0x8000)], Sy),
        let(w, or, [Mx, Sy], E1)
    ),
    store_typed(ushort, E1, Top),
    load_typed(ldouble, Slot, Ctx, R).

% trunc_format(Type, K, IK, ToInt, FromInt, Big): Type's class K, the
% integer class IK and conversions a magnitude below Big (2^23 or 2^52,
% as bits) truncates through.
trunc_format(float, s, w, stosi, swtof, 0x4b000000).
trunc_format(double, d, l, dtosi, sltof, 0x4330000000000000).

sign_bits(float, s, w, 0x80000000, 0x7fffffff).
sign_bits(double, d, l, 0x8000000000000000, 0x7fffffffffffffff).

sign_bits_of([], _, []) --> [].
sign_bits_of([X|Xs], K, [B|Bs]) --> let(K, cast, [X], B), sign_bits_of(Xs, K, Bs).

% sign_tops(+Xs, +Ctx, -SlotTops, -Es)//: each long double of Xs stored
% in a local slot, the address of its sign and exponent, and them.
sign_tops([], _, [], []) --> [].
sign_tops([X|Xs], Ctx, [Slot-Top|STs], [E|Es]) -->
    local_slot(ldouble, Slot),
    store_typed(ldouble, X, Slot),
    let(p, add, [Slot, const(8)], Top),
    load_typed(ushort, Top, Ctx, E),
    sign_tops(Xs, Ctx, STs, Es).

% bit_count(+Op, +Bits, +X, -N)//: N is the number of trailing zeros,
% leading zeros or ones of X, a Bits-wide unsigned value zero-extended
% to 64 bits; branch-free, so the operand 0 needs no block. ctz and clz
% of 0 are Bits, as Fil-C defines them since deluge (KillUB): ctz counts
% X with bit Bits set, so it stops there (filc/tests' clz/ctz probe).
bit_count(popcount, _, X, N) --> popcount64(X, N).
bit_count(ctz, Bits, X0, N) -->
    (   { Bits < 64 }
    ->  { Stop is 1 << Bits }, let(l, or, [X0, const(Stop)], X)
    ;   { X = X0 }
    ),
    let(l, neg, [X], M), let(l, and, [X, M], Low),
    let(l, sub, [Low, const(1)], Below), popcount64(Below, N).
% ffs: popcount of the bits up to the lowest set one, times 1 if X is
% nonzero (the top bit of X | -X), so 0 for 0.
bit_count(ffs, _, X, N) -->
    let(l, neg, [X], M), let(l, and, [X, M], Low),
    let(l, add, [Low, Low], Low2), let(l, sub, [Low2, const(1)], Upto),
    popcount64(Upto, P),
    let(l, or, [X, M], Any), let(l, shr, [Any, const(63)], NZ),
    let(l, mul, [P, NZ], N).
bit_count(clz, Bits, X, N) -->
    smear([1, 2, 4, 8, 16, 32], X, S), popcount64(S, P),
    let(l, sub, [P, const(Bits)], NegN), let(l, neg, [NegN], N).

smear([], X, X) --> [].
smear([Sh|Shs], X, Y) -->
    let(l, shr, [X, const(Sh)], T), let(l, or, [X, T], X1), smear(Shs, X1, Y).

popcount64(X, N) -->
    let(l, shr, [X, const(1)], A1), let(l, and, [A1, const(0x5555555555555555)], A2),
    let(l, sub, [X, A2], B),
    let(l, and, [B, const(0x3333333333333333)], C1),
    let(l, shr, [B, const(2)], C2), let(l, and, [C2, const(0x3333333333333333)], C3),
    let(l, add, [C1, C3], C),
    let(l, shr, [C, const(4)], D1), let(l, add, [C, D1], D2),
    let(l, and, [D2, const(0x0f0f0f0f0f0f0f0f)], D),
    let(l, mul, [D, const(0x0101010101010101)], E),
    let(l, shr, [E, const(56)], N).

% swapped_bytes(+Is, +X, +Last, +Y0, -Y)//: Y is Y0 (none for nothing
% yet) with each byte I in Is of X moved to byte Last - I.
swapped_bytes([], _, _, Y, Y) --> [].
swapped_bytes([I|Is], X, Last, Y0, Y) -->
    { From is 8 * I, To is 8 * (Last - I) },
    let(l, shr, [X, const(From)], B0), let(l, and, [B0, const(255)], B),
    let(l, shl, [B, const(To)], Moved),
    (   { Y0 == none } -> { Y1 = Moved } ; let(l, or, [Y0, Moved], Y1) ),
    swapped_bytes(Is, X, Last, Y1, Y).
% The generic builtins do NOT use the usual arithmetic conversions.
% Keep the exact result in two l limbs, then compare it with the stored
% value extended back to two limbs. 128 bits suffice for all supported
% integer operands (at most 64 bits), including unsigned 64-bit products.
checked_arithmetic(Args, Op, Fixed, Ctx, v(Flag, bool)) -->
    { ctx_loc(Ctx, Loc),
      ( Args = [A, B, P] -> true
      ; sema_error(Loc, 'checked arithmetic requires three arguments', []) ) },
    rval(A, Ctx, VA0), rval(B, Ctx, VB0), rval(P, Ctx, VP),
    { VA0 = v(_, TA), VB0 = v(_, TB),
      ( int_type(TA), int_type(TB), VP = v(Addr, ptr(Type)),
        int_type(Type), Type \== bool,
        ( Fixed == generic ; Fixed == Type )
      -> true
      ; sema_error(Loc, 'invalid checked arithmetic operand types', []) ) },
    overflow_operand(Fixed, VA0, VA), overflow_operand(Fixed, VB0, VB),
    overflow_widen(VA, X, XH), overflow_widen(VB, Y, YH),
    overflow_exact(Op, X, XH, Y, YH, Low, High),
    convert(v(Low, ulong), Type, v(Stored, Type)),
    store_typed(Type, Stored, Addr),
    overflow_widen(v(Stored, Type), Back, BackH),
    let(w, cmp(ne, l), [Low, Back], BadLow),
    let(w, cmp(ne, l), [High, BackH], BadHigh),
    let(w, or, [BadLow, BadHigh], Flag).

overflow_operand(generic, V, V) --> !.
overflow_operand(Type, V, R) --> convert(V, Type, R).

% Extension to l must explicitly truncate a w value first: int_convert
% can reuse an l temp after a cast to int, as w consumers ignore its top.
overflow_widen(v(V, Type), Low, High) -->
    { int_info(Type, Size, Sign) },
    (   { Size < 8 }
    ->  { Sign == signed -> Ext = sw ; Ext = uw },
        let(l, ext(Ext), [V], Low)
    ;   { Low = V }
    ),
    (   { Sign == signed }
    ->  let(l, sar, [Low, const(63)], High)
    ;   { High = const(0) }
    ).

overflow_exact(add, X, XH, Y, YH, Low, High) -->
    let(l, add, [X, Y], Low),
    let(w, cmp(ult, l), [Low, X], Carry),
    let(l, ext(uw), [Carry], C),
    let(l, add, [XH, YH], H), let(l, add, [H, C], High).
overflow_exact(sub, X, XH, Y, YH, Low, High) -->
    let(l, sub, [X, Y], Low),
    let(w, cmp(ult, l), [X, Y], Borrow),
    let(l, ext(uw), [Borrow], C),
    let(l, sub, [XH, YH], H), let(l, sub, [H, C], High).
overflow_exact(mul, X, XH, Y, YH, Low, High) -->
    let(l, mul, [X, Y], Low),
    let(l, and, [X, const(4294967295)], XL),
    let(l, shr, [X, const(32)], XU),
    let(l, and, [Y, const(4294967295)], YL),
    let(l, shr, [Y, const(32)], YU),
    let(l, mul, [XL, YL], LL), let(l, mul, [XU, YL], UL),
    let(l, mul, [XL, YU], LU), let(l, mul, [XU, YU], UU),
    let(l, shr, [LL, const(32)], LLH),
    let(l, and, [UL, const(4294967295)], ULL),
    let(l, and, [LU, const(4294967295)], LUL),
    let(l, add, [LLH, ULL], Mid0), let(l, add, [Mid0, LUL], Mid),
    let(l, shr, [Mid, const(32)], Carry),
    let(l, shr, [UL, const(32)], ULH), let(l, shr, [LU, const(32)], LUH),
    let(l, add, [UU, ULH], H0), let(l, add, [H0, LUH], H1),
    let(l, add, [H1, Carry], H2),
    % Signed inputs contribute -Y or -X to the unsigned product's high limb.
    let(l, and, [XH, Y], CX), let(l, and, [YH, X], CY),
    let(l, sub, [H2, CX], H3), let(l, sub, [H3, CY], High).

% type_size(+TypeName, +Env, +Loc, -Size): Size is sizeof(TypeName), a
% type of constant size.
type_size(TypeName, Env0, Loc, Size) :-
    % A type name can define a tag (sizeof(union {...}), dash's
    % SHELL_SIZE), which its own size needs.
    type_name_type(TypeName, Type, Env0, Env),
    supported(Type, Loc),
    catch(sizeof_size(Type, Env, Size), bad(Why),
          sema_error(Loc, 'sizeof: ~w', [Why])).

% type_name(+TypeName, -Type, +Env, +Loc): Type is the type TypeName
% names in a constant initializer, where nothing is evaluated: a
% variably modified one is refused.
type_name(TypeName, Type, Env, Loc) :-
    type_name_type(TypeName, Type, Env, _),
    supported(Type, Loc),
    (   vm_type(Type)
    ->  sema_error(Loc, 'a variably modified type in a constant initializer', [])
    ;   true
    ).

% evaluated_type(+TypeName, +Ctx, -Type)//: Type is the type TypeName
% names where it is evaluated (a cast, va_arg, sizeof of a variable
% length array type, a compound literal), its size expressions evaluated
% there (6.8p4).
evaluated_type(TypeName, Ctx, Type) -->
    env(Env),
    { ctx_loc(Ctx, Loc), type_name_type(TypeName, Type0, Env, _),
      supported(Type0, Loc) },
    realized(Type0, Type, Ctx).

% supported(+Type, +Loc): throw a semantic error if nanofil does not
% support Type (c_types' unsupported_type/3).
supported(Type, Loc) :-
    (   unsupported_type(Type, F, As) -> sema_error(Loc, F, As) ; true ).

% vm_typed(+T, +L, -U): U is the type code generation gives a tree of
% type T, when lowering knows it as L. A variably modified T may still
% hold the size expressions of a type name that lowering has evaluated
% since, so L, which has the lengths, is used; otherwise T unqualified.
vm_typed(T, L, U) :- ( vm_type(T) -> U = L ; unqualified(T, U) ).

/* Variable length arrays (C11 6.7.6.2). The type of each has an
   unevaluated length vla(E), until lowering reaches the declaration or
   type name: realized//3 evaluates E there, once, and the type holds
   the value as dyn(V). extent//3 is the size of a type then: a product
   of those lengths and a constant. A goto or switch may not jump into
   the scope of an identifier of variably modified type (6.8.6.1p1,
   6.8.4.2p2); vm_scope//1 enters one, and labels, cases and gotos
   remember the scopes they are in. */

% realized(+Type0, -Type, +Ctx)//: Type is Type0 with the size
% expressions of its variable length arrays evaluated, outermost first,
% each converted to a length of type long. Pointers and a function's
% return type are evaluated through; its parameters are not, since only
% a function's definition evaluates them, on entry.
realized(T, T, _) --> { \+ vm_type(T) }, !.
realized(ptr(T0), ptr(T), Ctx) --> !, realized(T0, T, Ctx).
realized(array(_, vla(star)), _, Ctx) --> !,               % 6.7.6.2p4
    { ctx_loc(Ctx, Loc),
      sema_error(Loc, '[*] is allowed only in a function prototype', []) }.
realized(array(T0, vla(E)), array(T, dyn(V)), Ctx) --> !,
    judged_rval(E, Ctx, V0),
    { V0 = v(_, LT), ctx_loc(Ctx, Loc),
      ( int_type(LT) -> true
      ; sema_error(Loc, 'array size is not an integer', []) ) },
    convert(V0, long, v(V, _)),
    realized(T0, T, Ctx).
realized(array(T0, N), array(T, N), Ctx) --> !, realized(T0, T, Ctx).
realized(func(R0, Ps, A), func(R, Ps, A), Ctx) --> realized(R0, R, Ctx).

% extent(+Type, +Ctx, -Size)//: Size is the size in bytes of Type, an
% l value: a constant unless Type is a variable length array.
extent(Type, Ctx, Size) -->
    { vla_type(Type) }, !,
    { Type = array(T, N) },
    extent(T, Ctx, ElemSize),
    { array_length(N, Ctx, Length) },
    product(Length, ElemSize, Size).
extent(Type, Ctx, const(Size)) -->
    env(Env),
    { ctx_loc(Ctx, Loc),
      catch(type_size_align(Type, Env, Size, _), bad(Why),
            sema_error(Loc, 'size of ~w (~w)', [Type, Why])) }.

array_length(dyn(V), _, V).
array_length(N, _, const(N)) :- integer(N).
array_length(vla(_), Ctx, _) :-
    ctx_loc(Ctx, Loc),
    sema_error(Loc, 'the length of a variable length array is not known here', []).

product(const(A), const(B), const(C)) --> !, { C is A * B }.
product(A, const(1), A) --> !.
product(A, B, C) --> let(l, mul, [A, B], C).

% vm_scope(+Type)//: a new identifier of Type is in scope; if Type is
% variably modified, this is a scope no jump may enter.
vm_scope(Type) -->
    (   { vm_type(Type) }
    ->  env(Env0),
        { vm_scopes(Env0, Scopes), next_id(K, Env0, Env1),
          bind_ordinary('vm.scopes', [K|Scopes], Env1, Env) },
        set_env(Env)
    ;   []
    ).

% vm_scopes(+Env, -Scopes): Scopes are the variably modified scopes
% that are open, innermost first.
vm_scopes(Env, Scopes) :-
    ( lookup_ordinary(Env, 'vm.scopes', Scopes0) -> Scopes = Scopes0 ; Scopes = [] ).

% vm_label(+Key)//, vm_goto(+Name, +Loc)//: remember the open scopes of
% a label or case, and of a goto, in the function's label assoc.
vm_label(Key) -->
    env(Env), { vm_scopes(Env, Scopes) },
    state(st(E, C, I, B, N, Labels0, Cs, A), st(E, C, I, B, N, Labels, Cs, A)),
    { put_assoc(vm(Key), Labels0, Scopes, Labels) }.

vm_goto(Name, Loc) -->
    env(Env), { vm_scopes(Env, Scopes) },
    state(st(E, C, I, B, N, Labels0, Cs, A), st(E, C, I, B, N, Labels, Cs, A)),
    { ( get_assoc(vm_gotos, Labels0, Gs) -> true ; Gs = [] ),
      put_assoc(vm_gotos, Labels0, [goto(Name, Scopes, Loc)|Gs], Labels) }.

vm_goto_from(Loc, Name) --> vm_goto(Name, Loc).

% vm_jumps//: no goto of the function enters a scope it is not in.
vm_jumps -->
    state(st(_, _, _, _, _, Labels, _, _)),
    { ( get_assoc(vm_gotos, Labels, Gs) -> true ; Gs = [] ),
      maplist(vm_goto_ok(Labels), Gs) }.

vm_goto_ok(Labels, goto(Name, From, Loc)) :-
    (   get_assoc(vm(label(Name)), Labels, To), \+ append(_, To, From)
    ->  (   entered_cleanup(To, From)
        ->  sema_error(Loc, 'cannot jump from this goto statement to its label: it bypasses the initialization of a variable with __attribute__((cleanup))', [])
        ;   sema_error(Loc, 'goto into the scope of a variably modified identifier', [])
        )
    ;   true
    ).

% entered_cleanup(+To, +From): a jump from scopes From to scopes To
% enters the scope of a cleanup variable (cleanup_var//4).
entered_cleanup(To, From) :- member(cleanup(K), To), \+ memberchk(cleanup(K), From), !.

% vm_case(+Ctx)//: a case or default label is in no variably modified
% scope its switch is not in.
vm_case(Ctx) -->
    env(Env),
    { vm_scopes(Env, Scopes),
      ( lookup_ordinary(Env, 'vm.switch', Outer) -> true ; Outer = [] ),
      ( Scopes == Outer -> true
      ; ctx_loc(Ctx, Loc), entered_cleanup(Scopes, Outer)
      -> sema_error(Loc, 'cannot jump from switch statement to this case label: it bypasses the initialization of a variable with __attribute__((cleanup))', [])
      ; ctx_loc(Ctx, Loc),
        sema_error(Loc, 'switch jumps into the scope of a variably modified identifier', []) ) }.

/* GNU's cleanup attribute (GCC, Common Variable Attributes): an
   automatic variable declared with cleanup(F) has F(&v) run when its
   scope ends, by falling off the end of its block, return (after the
   returned value is taken), break, continue or goto, in reverse order
   of declaration; longjmp runs none. Clang ignores it, with a warning,
   on a variable that is not automatic. Each such variable is a scope
   cleanup(K) in 'vm.scopes', so jumping into it is refused as clang
   refuses it, and K's call, F(&v) judged where v is declared, is kept
   in the label assoc with bindings of its own names, so a scope that
   shadows F or v cannot change it. A goto out of the scope runs the
   cleanups it leaves: a backward one before jumping, a forward one
   through a block emitted at its label. A function returning a struct
   copies the value before the cleanups run; clang, returning a named
   local in place (NRVO), lets the cleanup see the returned object. */
% cleanup_decls(+Decls, +Loc, +Fn, +Ctx)//: a cleanup attribute among a
% declaration's specifiers applies to each automatic variable it
% declares, as GCC's attributes in a specifier list apply to every
% declarator. Each variable's scope, and so its cleanup's, begins after
% its own declarator, so the cleanups of `T a = .., b = ..;` run b's
% first (C11 6.2.1p7; GLib's `g_autofree char *a = NULL, *b = NULL;`).
cleanup_decls([], _, _, _) --> [].
cleanup_decls([D|Ds], Loc, Fn, Ctx) -->
    local_decl(D, Ctx),
    (   { automatic(D), D = d(Name, _, _, _, _) } -> cleanup_var(Loc, Name, Fn, Ctx)
    ;   []
    ),
    cleanup_decls(Ds, Loc, Fn, Ctx).

cleanup_attr(Specs, Fn) :-
    member(attr(Tokens), Specs),
    attr_entry(Tokens, Word, [group(Arg)|_]),
    memberchk(Word, [cleanup, '__cleanup__']), !,
    (   Arg = [id(Fn)] -> true
    ;   throw(nanofil_error('the cleanup attribute takes one function name'))
    ).

automatic(d(_, Type, Storage, _, _)) :-
    Type \= func(_, _, _),
    \+ memberchk(Storage, [static, extern]), Storage \= thread_local(_).

cleanup_var(Loc, Name, Fn, Ctx) -->
    env(Env0),
    { lookup_ordinary(Env0, Name, VarB),
      (   lookup_ordinary(Env0, Fn, FnB), FnB = fn(_, _, _) -> true
      ;   sema_error(Loc, '\'cleanup\' argument ~w is not a function', [Fn])
      ),
      cleanup_parameter(Loc, Fn, FnB, VarB),
      next_id(K, Env0, Env1),
      format(atom(V), 'cleanup.~w.var', [K]),
      format(atom(F), 'cleanup.~w.fn', [K]),
      Binds = [V-VarB, F-FnB],
      foldl(bind_pair, Binds, Env1, Env2),
      elaborate(call(id(F), [un(addr, id(V))]), Env2, Loc, X), value(X, XV),
      vm_scopes(Env2, Scopes),
      bind_ordinary('vm.scopes', [cleanup(K)|Scopes], Env2, Env) },
    set_env(Env),
    { ctx_at(Ctx, Loc, Ctx1) },
    state(st(E, C, I, B, N, Labels0, Cs, A), st(E, C, I, B, N, Labels, Cs, A)),
    { put_assoc(cleanup(K), Labels0, c(XV, Binds, Ctx1), Labels) }.

% cleanup_parameter(+Loc, +Fn, +FnBinding, +VarBinding): Fn takes one
% parameter, a pointer that &v converts to without a diagnostic: to
% void or to a type compatible with v's (clang's 'cleanup' checks; it
% calls Fn as if by assignment).
cleanup_parameter(Loc, Fn, fn(func(_, PTs, _), _, _), VarB) :-
    (   VarB = var(_, VT0) -> unqualified(VT0, VT)
    ;   sema_error(Loc, 'a cleanup attribute on this variable is not supported', [])
    ),
    (   PTs = [PT], unqualified(PT, ptr(Q0)), unqualified(Q0, Q),
        ( Q == void ; compatible_type(Q, VT) )
    ->  true
    ;   PTs = [PT]
    ->  sema_error(Loc, '\'cleanup\' function ~w parameter has type ~w which is incompatible with type ~w',
                   [Fn, PT, ptr(VT0)])
    ;   sema_error(Loc, '\'cleanup\' function ~w must take 1 parameter', [Fn])
    ).

bind_pair(Name-Binding, Env0, Env) :- bind_ordinary(Name, Binding, Env0, Env).

% cleanup_keys(+Env, -Ks): the cleanup variables in scope, innermost
% first.
cleanup_keys(Env, Ks) :-
    vm_scopes(Env, Scopes), findall(K, member(cleanup(K), Scopes), Ks).

% run_cleanups(+Ks)//: call the cleanups of Ks, in order; none where
% control cannot reach.
run_cleanups(Ks) --> cur(Cur), run_cleanups(Cur, Ks).

run_cleanups(none, _) --> !.
run_cleanups(_, []) --> !.
run_cleanups(_, [K|Ks]) -->
    state(st(_, _, _, _, _, Labels, _, _)),
    { get_assoc(cleanup(K), Labels, c(XV, Binds, Ctx)) },
    env(Env0), { foldl(bind_pair, Binds, Env0, Env) }, set_env(Env),
    lower(XV, Ctx, _),
    run_cleanups(Ks).

% leaving(+Outer, -Ks)//: Ks are the cleanups in scope that Outer, the
% cleanup keys of an enclosing point, does not have. Outer is a suffix
% of those in scope: a jump into a cleanup's scope is refused before
% (entered_cleanup/2).
leaving(Outer, Ks) -->
    env(Env),
    {   cleanup_keys(Env, Ks0),
        (   append(Ks, Outer, Ks0) -> true
        ;   format(atom(Msg), 'cleanup scopes ~w are not enclosed by ~w', [Ks0, Outer]),
            throw(nanofil_error(Msg))
        )
    }.

% scope_cleanups(+Outer)//: at the end of a scope entered with cleanup
% keys Outer, run the scope's own.
scope_cleanups(Outer) --> leaving(Outer, Ks), run_cleanups(Ks).

% cleanup_targets(+Labels)//: break or continue to each of Labels runs
% the cleanups declared since.
cleanup_targets(Labels) -->
    env(Env0),
    { cleanup_keys(Env0, Ks),
      foldl(cleanup_target(Ks), Labels, Env0, Env) },
    set_env(Env).

cleanup_target(Ks, Label, Env0, Env) :- bind_ordinary(cleanup_at(Label), Ks, Env0, Env).

% jump_cleanups(+Target)//: before break or continue to Target.
jump_cleanups(none) --> [].
jump_cleanups(some(Label)) -->
    env(Env),
    { lookup_ordinary(Env, cleanup_at(Label), Outer) -> true ; Outer = [] },
    leaving(Outer, Ks), run_cleanups(Ks).

% return_cleanups(+RetType, +Addr0, -Addr)//: every cleanup in scope,
% before a return of the value at Addr0, copied first to Addr.
return_cleanups(RetType, Addr0, Addr) -->
    env(Env), { cleanup_keys(Env, Ks) },
    (   { Ks == [] } -> { Addr = Addr0 }
    ;   local_slot(RetType, Addr), copy_object(RetType, Addr0, Addr),
        run_cleanups(Ks)
    ).

% returned_cleanup_var(+Expr, +RetType, +Ks, +Loc)//: refuse return v
% of an aggregate v with a cleanup attribute. clang treats v as a
% named-return-value candidate when every return names it, so the
% cleanup runs on the returned object itself; otherwise it copies v
% first. nanofil always copies first, so it refuses instead of
% returning a different value.
returned_cleanup_var(Expr, RetType, Ks, Loc) -->
    (   { Ks \== [], unqualified(RetType, RT), aggregate(RT),
          Expr = id(Name) }
    ->  env(Env), state(st(_, _, _, _, _, Labels, _, _)),
        (   { lookup_ordinary(Env, Name, VarB),
              member(K, Ks), get_assoc(cleanup(K), Labels, c(_, [_-B|_], _)),
              B == VarB }
        ->  { sema_error(Loc, 'returning the aggregate cleanup variable ~w is not supported', [Name]) }
        ;   []
        )
    ;   []
    ).

% goto_cleanups(+Name, +Label, -Target)//: a goto to Name, whose block
% is Label, jumps to Target, having run the cleanups it leaves (a
% backward goto) or through Target, a block emitted at the label.
goto_cleanups(Name, Label, Target) -->
    env(Env), { cleanup_keys(Env, From) },
    state(st(_, _, _, _, _, Labels0, _, _)),
    (   { From == [] } -> { Target = Label }
    ;   { get_assoc(vm(label(Name)), Labels0, ToScopes) }
    ->  { Target = Label, findall(K, member(cleanup(K), ToScopes), To) },
        leaving(To, Ks), run_cleanups(Ks)
    ;   label(Target),
        state(st(E, C, I, B, N, Labels1, Cs, A), st(E, C, I, B, N, Labels, Cs, A)),
        { ( get_assoc(cleanup_gotos(Name), Labels1, Ps) -> true ; Ps = [] ),
          put_assoc(cleanup_gotos(Name), Labels1, [p(Target, From)|Ps], Labels) }
    ).

% label_cleanups(+Name, +Label)//: the blocks of the forward gotos to
% Name that leave cleanup scopes, each running those it leaves, before
% Label begins.
label_cleanups(Name, Label) -->
    state(st(_, _, _, _, _, Labels, _, _)),
    (   { get_assoc(cleanup_gotos(Name), Labels, Ps) }
    ->  term(goto(Label)),
        env(Env), { cleanup_keys(Env, To) },
        goto_blocks(Ps, To, Label)
    ;   []
    ).

goto_blocks([], _, _) --> [].
goto_blocks([p(T, From)|Ps], To, Label) -->
    start(T),
    { append(Ks, To, From) -> true ; Ks = [] },      % else vm_jumps refuses
    run_cleanups(Ks), term(goto(Label)),
    goto_blocks(Ps, To, Label).

%% Conversions

% convert(+Value0, +To, -R)//: R is v(V1, To), scalar Value0 =
% v(V, From) converted to scalar type To (or void). Callers check that
% the types are scalar first.
convert(v(V, Type), Type, v(V, Type)) --> !.
convert(v(V, From), To, R) -->                          % 6.3.1.7
    { complex_type(From, _) ; complex_type(To, _) }, !,
    complex_convert(v(V, From), To, R).
convert(v(V, vec(_, _, _)), To, v(V, To)) --> { To = vec(_, _, _) }, !.  % bitcast
convert(v(V, From), To, v(Addr, To)) -->                % a scalar repeated
    { To = vec(E, N, _) }, !,
    convert(v(V, From), E, v(X, _)),
    local_slot(To, Addr),
    { length(Xs, N), maplist(=(X), Xs) },
    lanes_stored(To, Addr, 0, Xs).
convert(v(V, _), void, v(V, void)) --> !.
convert(v(V, From), bool, v(B, bool)) --> !,
    { From \== void },
    truth(v(V, From), ctx(_, _, _, _, unknown), W),
    (   { type_class(From, w), \+ From == bool }
    ->  let(w, cmp(ne, w), [W, const(0)], B)
    ;   { B = W }
    ).
convert(v(const(N), From), To, v(const(W), To)) -->
    { ( float_type(From) ; float_type(To) ),
      arithmetic_type(From), arithmetic_type(To),
      const_convert(N, From, To, W), integer(W) }, !.
convert(v(V, float), double, v(R, double)) --> !,
    let(d, ext(s), [V], R).
convert(v(V, double), float, v(R, float)) --> !,
    let(s, truncd, [V], R).
convert(v(V, float), ldouble, v(R, ldouble)) --> !,
    let(x, ext(s), [V], R).
convert(v(V, double), ldouble, v(R, ldouble)) --> !,
    let(x, ext(d), [V], R).
convert(v(V, ldouble), To, v(R, To)) -->
    { memberchk(To, [float, double]) }, !,
    { type_class(To, K) },
    let(K, truncx, [V], R).
convert(v(V, From), To, v(R, To)) -->
    { int_type(From), float_type(To),
      type_class(From, IK), int_info(From, _, Sign),
      int_float_op(IK, Sign, Op), type_class(To, K) }, !,
    let(K, Op, [V], R).
convert(v(V, From), To, v(R, To)) -->
    { float_type(From), int_type(To),
      type_class(From, K), int_info(To, _, Sign), type_class(To, IK),
      float_int_op(K, Sign, Op),
      conversion_int_type(IK, Sign, Base) }, !,
    let(IK, Op, [V], I),
    int_convert(Base, To, I, R).
convert(v(const(N), From), To, v(const(W), To)) -->
    { int_type(From), int_type(To) },
    !,
    { convert_int(N, To, W) }.
convert(v(V, From), To, v(V1, To)) -->
    { int_type(From), int_type(To) },
    !,
    int_convert(From, To, V, V1).
convert(v(const(N), From), ptr(P), v(const(W), ptr(P))) -->
    { int_type(From) },
    !,
    { convert_int(N, ulong, W) }.
convert(v(V, From), ptr(P), v(V1, ptr(P))) -->
    { int_type(From) },
    !,
    int_convert(From, ulong, V, V2),
    let(p, itop, [V2], V1).
convert(v(V, ptr(_)), To, R) -->
    { int_type(To) },
    !,
    let(l, ptoi, [V], Int),
    convert(v(Int, ulong), To, R).
convert(v(V, ptr(_)), ptr(P), v(V, ptr(P))) --> [].

int_float_op(w, signed, swtof).
int_float_op(w, unsigned, uwtof).
int_float_op(l, signed, sltof).
int_float_op(l, unsigned, ultof).
float_int_op(s, signed, stosi).
float_int_op(s, unsigned, stoui).
float_int_op(d, signed, dtosi).
float_int_op(d, unsigned, dtoui).
float_int_op(x, signed, xtosi).
float_int_op(x, unsigned, xtoui).

% Float-to-integer instructions produce a full w/l; normalize narrow C
% destinations afterward, without ever routing an unsigned result via signed.
conversion_int_type(Class, Sign, Base) :-
    integer_type(Base, _, Sign, Rank), Rank >= 3, type_class(Base, Class), !.

% int_convert(+From, +To, +V, -V1)//: V1 is integer V of type From
% converted to type To, extended where the representation changes.
int_convert(From, To, V, V1) -->
    { int_info(From, SizeFrom, SignFrom), int_info(To, SizeTo, SignTo) },
    (   { SizeTo =:= 8, SizeFrom < 8 }
    ->  { narrow_type(Op, 4, SignFrom) },
        let(l, ext(Op), [V], V1)
    ;   { SizeTo < 4, \+ representable(SizeFrom, SignFrom, SizeTo, SignTo) }
    ->  { narrow_type(Op, SizeTo, SignTo) },
        let(w, ext(Op), [V], V1)
    ;   { V1 = V }
    ).

% representable(+SizeFrom, +SignFrom, +SizeTo, +SignTo): every value of
% the source type is a value of the target type.
representable(SizeFrom, SignFrom, SizeTo, SignTo) :-
    SizeTo > SizeFrom,
    ( SignTo == signed ; SignFrom == unsigned ),
    !.
representable(Size, Sign, Size, Sign).

% assign_convert(+Expr, +Value0, +To, +Loc, -R)//: R is Value0, the
% value of Expr, converted to To as by assignment: a return value, an
% initializer or a builtin's argument. c_types' assigned/4 judges that
% it may be.
assign_convert(Expr, Value0, To, Loc, R) -->
    env(Env),
    { assigned(Expr, Env, To, Loc) },
    converted(Value0, To, R).

%% _Complex
%
% A complex value, like a struct's, is the address of its object: its
% real part, then its imaginary part (c_types complex_type/2). Its
% operators take the parts apart and build a new object, as GNU
% vectors take lanes; a real operand stays real (Annex G.5.1), so
% z + 2 leaves z's imaginary part as it is, -0 included.

% complex_convert(+V, +To, -R)//: V converted to To, one of them complex.
% A real becomes the real part, with imaginary part +0; a complex keeps
% its real part as a real, or tests both for _Bool.
complex_convert(V, To, R) -->
    { V = v(_, From), complex_type(From, _) }, !,
    cx_parts(V, unknown_ctx, Re, Im),
    (   { complex_type(To, _) } -> cx_made(To, Re, Im, R)
    ;   { To == void } -> { R = v(const(0), void) }
    ;   { To == bool }
    ->  { cx_ctx(unknown_ctx, Ctx) },
        binary(ne, Re, v(const(0), int), Ctx, A),
        binary(ne, Im, v(const(0), int), Ctx, B),
        binary(or, A, B, Ctx, C), convert(C, bool, R)
    ;   convert(Re, To, R)
    ).
complex_convert(V, To, R) --> cx_made(To, V, v(const(0), int), R).

% cx_parts(+V, +Ctx, -Re, -Im)//: Re and Im, v(X, F), are the parts of
% the complex value V of real type F.
cx_parts(v(Addr, CT), Ctx0, v(X, F), v(Y, F)) -->
    { complex_type(CT, F), type_size_align(F, _, S, _), cx_ctx(Ctx0, Ctx) },
    load_typed(F, Addr, Ctx, X), offset(Addr, S, P), load_typed(F, P, Ctx, Y).

% cx_made(+CT, +Re, +Im, -R)//: R is a new complex value of type CT,
% its parts Re and Im converted to its real type.
cx_made(CT0, Re, Im, v(Addr, CT)) -->
    { unqualified(CT0, CT), complex_type(CT, F), type_size_align(F, _, S, _) },
    convert(Re, F, v(X, _)), convert(Im, F, v(Y, _)),
    local_slot(CT, Addr),
    store_typed(F, X, Addr), offset(Addr, S, P), store_typed(F, Y, P).

cx_ctx(unknown_ctx, ctx(_, _, _, _, unknown)) :- !.
cx_ctx(Ctx, Ctx).

% cx_split(+V, +Ctx, -Re, -Im)//: complex V's parts, or a real V and none.
cx_split(V, Ctx, Re, Im) --> { V = v(_, T), complex_type(T, _) }, !, cx_parts(V, Ctx, Re, Im).
cx_split(V, _, V, none) --> [].

% complex_binary(+Op, +A, +B, +T, +Ctx, -R)//: R, of type T, is Op on A
% and B, converted already (c_types binary_operands/6), one complex.
% clang multiplies and divides two complex values with compiler-rt's
% __muldc3 and __divdc3, native code in Fil-C that IR cannot call, so
% those are refused.
complex_binary(Op, A, B, T, Ctx, R) -->
    cx_split(A, Ctx, Ar, Ai), cx_split(B, Ctx, Br, Bi),
    (   { memberchk(Op, [mul, div]), Bi \== none, ( Op == div ; Ai \== none ) }
    ->  { ctx_loc(Ctx, Loc), complex_type(T, F), memberchk(F-L, [float-s, double-d, ldouble-x]),
          ( Op == mul -> W = 'multiplying a _Complex value by' ; W = 'dividing by' ),
          sema_error(Loc, '~w a _Complex value is not supported: clang calls compiler-rt\'s native __~w~wc3', [W, Op, L]) }
    ;   { memberchk(Op, [eq, ne]) }
    ->  binary(Op, Ar, Br, Ctx, E1),
        cx_im_compare(Op, Ai, Bi, Ctx, E2),
        { Op == eq -> J = and ; J = or },
        binary(J, E1, E2, Ctx, R)
    ;   binary(Op, Ar, Br, Ctx, Re),
        cx_im(Op, Ai, Bi, Ar, Br, Ctx, Im),
        cx_made(T, Re, Im, R)
    ).

% cx_im(+Op, +Ai, +Bi, +Ar, +Br, +Ctx, -Im)//: the imaginary part of A
% Op B for add, sub, mul and div, one of Ai and Bi none for a real.
cx_im(Op, Ai, Bi, _, _, Ctx, Im) --> { Ai \== none, Bi \== none }, !,
    binary(Op, Ai, Bi, Ctx, Im).
cx_im(add, Ai, none, _, _, _, Ai) --> !.
cx_im(sub, Ai, none, _, _, _, Ai) --> !.
cx_im(add, none, Bi, _, _, _, Bi) --> !.
cx_im(sub, none, Bi, _, _, Ctx, Im) --> !, unary(neg, Bi, Ctx, Im).
cx_im(Op, Ai, none, _, Br, Ctx, Im) --> !, binary(Op, Ai, Br, Ctx, Im).   % mul, div
cx_im(mul, none, Bi, Ar, _, Ctx, Im) --> binary(mul, Ar, Bi, Ctx, Im).

cx_im_compare(Op, Ai, Bi, Ctx, E) --> { Ai \== none, Bi \== none }, !,
    binary(Op, Ai, Bi, Ctx, E).
cx_im_compare(Op, Ai, none, Ctx, E) --> !, binary(Op, Ai, v(const(0), int), Ctx, E).
cx_im_compare(Op, none, Bi, Ctx, E) --> binary(Op, Bi, v(const(0), int), Ctx, E).

%% Operators

% unary(+Op, +Value0, +Ctx, -R)//: R is unary operator Op applied to
% Value0, converted as unary_operand/3 says.
unary(Op, Value0, Ctx, R) -->
    { Value0 = v(_, From), ctx_loc(Ctx, Loc),
      (   unary_operand(Op, From, Type) -> true
      ;   sema_error(Loc, 'invalid operand to ~w: ~w', [Op, From])
      ) },
    unary_value(Op, Value0, Type, Ctx, R).

unary_value(Op, V, T, Ctx, R) -->                       % ~z is conj(z)
    { complex_type(T, _) }, !,
    cx_parts(V, Ctx, Re, Im),
    (   { Op == plus } -> { R = V }
    ;   { Op == neg } -> unary(neg, Re, Ctx, Re1), unary(neg, Im, Ctx, Im1), cx_made(T, Re1, Im1, R)
    ;   unary(neg, Im, Ctx, Im1), cx_made(T, Re, Im1, R)
    ).
unary_value(Op, v(A, T), T, Ctx, v(Addr, T)) -->
    { T = vec(E, _, _) }, !,                            % GNU vectors
    lanes_loaded(T, A, Ctx, Xs),
    lane_unary(Xs, Op, E, Ctx, Zs),
    local_slot(T, Addr),
    lanes_stored(T, Addr, 0, Zs).
unary_value(not, Value0, _, Ctx, v(V, int)) --> !,
    truth(Value0, Ctx, W),
    let(w, cmp(eq, w), [W, const(0)], V).
unary_value(Op, Value0, Type, _, v(V, Type)) -->
    convert(Value0, Type, v(V1, _)),
    { type_class(Type, K) },
    unary_ins(Op, K, V1, V).

unary_ins(plus, _, V, V) --> [].
unary_ins(neg, K, V1, V) --> let(K, neg, [V1], V).
unary_ins(bnot, K, V1, V) --> let(K, xor, [V1, const(-1)], V).

% binary(+Op, +VA, +VB, +Ctx, -R)//: R is binary operator Op applied to
% the values VA and VB, converted as binary_operands/6 says.
binary(Op, VA, VB, Ctx, R) -->
    { VA = v(_, TA), VB = v(_, TB), ctx_loc(Ctx, Loc),
      (   binary_operands(Op, TA, TB, CA, CB, T) -> true
      ;   sema_error(Loc, 'invalid operands to ~w: ~w and ~w', [Op, TA, TB])
      ) },
    binary_value(Op, CA, CB, T, VA, VB, Ctx, R).

% binary_value(+Op, +CA, +CB, +T, +VA, +VB, +Ctx, -R)//: R, of type T,
% is Op applied to VA converted to CA and VB converted to CB. Pointer
% arithmetic scales by the element size. Direct ordered comparisons are
% essential: !(a < b) is not a >= b when either operand is NaN.
binary_value(Op, CA, CB, T, VA, VB, Ctx, R) -->
    { complex_type(CA, _) ; complex_type(CB, _) }, !,
    convert(VA, CA, A), convert(VB, CB, B),
    complex_binary(Op, A, B, T, Ctx, R).
binary_value(Op, C, _, T, VA, VB, Ctx, v(Addr, T)) -->
    { C = vec(E, _, _) }, !,                            % GNU vectors
    convert(VA, C, v(AA, _)), convert(VB, C, v(BA, _)),
    lanes_loaded(C, AA, Ctx, Xs), lanes_loaded(C, BA, Ctx, Ys),
    { T = vec(RE, _, _) },
    lane_results(Xs, Ys, Op, E, RE, Ctx, Zs),
    local_slot(T, Addr),
    lanes_stored(T, Addr, 0, Zs).
binary_value(Op, ptr(E), long, _, VA, VB, Ctx, R) --> !,
    ptr_offset(Op, VA, E, VB, Ctx, R).
binary_value(add, long, ptr(E), _, VA, VB, Ctx, R) --> !,
    ptr_offset(add, VB, E, VA, Ctx, R).
binary_value(sub, ptr(E), ptr(_), _, VA, VB, Ctx, R) --> !,
    ptr_diff(VA, VB, E, Ctx, R).
binary_value(Op, CA, CB, T, VA, VB, _, v(V, T)) -->
    convert(VA, CA, v(A, _)),
    convert(VB, CB, v(B, _)),
    { type_class(CA, K),
      ( float_type(CA) -> Sign = signed ; int_info(CA, _, Sign) ),
      (   cmp_op(Op, SignedCmp, UnsignedCmp)
      ->  Class = w,
          (   float_type(CA) -> Cmp = Op
          ;   Sign == signed -> Cmp = SignedCmp
          ;   Cmp = UnsignedCmp
          ),
          IOp = cmp(Cmp, K)
      ;   Class = K, arith_op(Op, Sign, IOp)
      ) },
    let(Class, IOp, [A, B], V).

% cmp_op(+Op, -SignedCmp, -UnsignedCmp): C comparison Op is IR
% comparison SignedCmp on signed and UnsignedCmp on unsigned operands.
cmp_op(eq, eq, eq).
cmp_op(ne, ne, ne).
cmp_op(lt, slt, ult).
cmp_op(gt, sgt, ugt).
cmp_op(le, sle, ule).
cmp_op(ge, sge, uge).

% arith_op(+Op, +Sign, -IROp): C arithmetic Op on operands of Sign is
% IR operation IROp.
arith_op(add, _, add).
arith_op(sub, _, sub).
arith_op(mul, _, mul).
arith_op(div, signed, div).
arith_op(div, unsigned, udiv).
arith_op(mod, signed, rem).
arith_op(mod, unsigned, urem).
arith_op(and, _, and).
arith_op(or, _, or).
arith_op(xor, _, xor).
arith_op(shl, _, shl).
arith_op(shr, signed, sar).
arith_op(shr, unsigned, shr).

% ptr_offset(+Op, +VP, +ElemType, +VI, +Ctx, -R)//: R is P + I or
% P - I, I scaled by the element size.
ptr_offset(Op, v(P, PtrType), ElemType, VI, Ctx, v(R, PtrType)) -->
    { PtrType = ptr(ElemType) },
    { vla_type(ElemType) }, !,
    extent(ElemType, Ctx, Size),
    convert(VI, long, v(I, _)),
    product(I, Size, OffV),
    let(p, Op, [P, OffV], R).
ptr_offset(Op, v(P, PtrType), ElemType, VI, Ctx, v(R, PtrType)) -->
    { PtrType = ptr(ElemType) },
    env(Env),
    { ctx_loc(Ctx, Loc),
      catch(arith_size(ElemType, Env, Size), bad(Why),
            sema_error(Loc, 'pointer arithmetic on ~w (~w)',
                       [ElemType, Why])) },
    convert(VI, long, v(I, _)),
    (   { I = const(N) } -> { Off is N * Size, OffV = const(Off) }
    ;   { Size =:= 1 } -> { OffV = I }
    ;   let(l, mul, [I, const(Size)], OffV)
    ),
    let(p, Op, [P, OffV], R).

% ptr_diff(+VA, +VB, +ElemType, +Ctx, -R)//: R is A - B in elements.
ptr_diff(v(A, _), v(B, _), ElemType, Ctx, v(V, long)) -->
    { vla_type(ElemType) }, !,
    extent(ElemType, Ctx, Size),
    let(l, ptoi, [A], IA),
    let(l, ptoi, [B], IB),
    let(l, sub, [IA, IB], Diff),
    let(l, div, [Diff, Size], V).
ptr_diff(v(A, _), v(B, _), ElemType, Ctx, v(V, long)) -->
    env(Env),
    { ctx_loc(Ctx, Loc),
      catch(arith_size(ElemType, Env, Size), bad(Why),
            sema_error(Loc, 'pointer subtraction on ~w (~w)',
                       [ElemType, Why])) },
    let(l, ptoi, [A], IA),
    let(l, ptoi, [B], IB),
    let(l, sub, [IA, IB], Diff),
    (   { Size =:= 1 } -> { V = Diff }
    ;   let(l, div, [Diff, const(Size)], V)
    ).

% logical(+Op, +XA, +XB, +Ctx, -R)//: R is XA && XB (land) or XA || XB
% (lor), a phi of 0/1 over the short-circuit edges.
logical(Op, XA, XB, Ctx, v(V, int)) -->
    lower(XA, Ctx, VA), truth(VA, Ctx, WA), here(LA),
    label(LRight), label(LJoin),
    {   Op == land -> Jump = branch(WA, LRight, LJoin), Short = 0
    ;   Jump = branch(WA, LJoin, LRight), Short = 1
    },
    term(Jump),
    start(LRight), lower(XB, Ctx, VB), truth(VB, Ctx, WB),
    let(w, cmp(ne, w), [WB, const(0)], NB),
    here(LB), term(goto(LJoin)),
    fresh(V),
    start_phi(LJoin, [phi(V, w, [LA-const(Short), LB-NB])]).

% join_arms(+Type, +LJoin, +LA-VA, +LB-VB, -R)//: start block LJoin; R
% is the ?: result there, a phi of VA from LA and VB from LB.
join_arms(Type, LJoin, LA-VA, LB-VB, R) -->
    (   { Type == void } -> start(LJoin), { R = v(const(0), void) }
    ;   { Type == ldouble }
    ->  fresh(A),
        start_phi(LJoin, [phi(A, p, [LA-VA, LB-VB])]),
        let(x, load(x), [A], V),
        { R = v(V, Type) }
    ;   { memtype(Type) -> Class = p ; type_class(Type, Class) },
        fresh(V),
        start_phi(LJoin, [phi(V, Class, [LA-VA, LB-VB])]),
        { R = v(V, Type) }
    ).

%% Calls

% A call (6.5.2.2) lowers from its tree, whose callee and arguments the
% elaborator has checked: the callee is a function, the arguments fit its
% arity and each converts to its parameter as by assignment.

% callee(+XF, +Ctx, -Callee, -FuncType)//: Callee is the IR callee of
% function pointer XF: the function itself when XF is a function
% designator decayed, else a temp holding the pointer.
callee(val(_, decay(X)), Ctx, Callee, FuncType) -->
    { X = fun(_, _) }, !,
    place(X, Ctx, fd(Callee0, FuncType)),
    env(Env),
    { X = fun(_, id(Name)), lookup_ordinary(Env, Name, fn(_, _, Linkage)) -> true ; Linkage = export },
    { Linkage == local -> true ; vector_abi(FuncType, Env, Ctx) },
    { env_defs(Env, Defs),
      (   Callee0 = global(Sym), get_assoc(inline_copy(Sym), Defs, Local)
      ->  Callee = global(Local)                % top_item's local copy
      ;   Callee = Callee0
      ) }.
callee(XF, Ctx, Callee, FuncType) -->
    lower(XF, Ctx, v(V, ptr(FuncType))),
    env(Env), { vector_abi(FuncType, Env, Ctx) },
    callee_temp(V, Callee).

% vector_abi(+FuncType, +Env, +Ctx): a call of FuncType with external
% linkage or through a pointer, or a definition with external linkage,
% passes no GNU vector, nor a struct, union or array holding one: filcc
% passes a vector in vector registers and lays a vector-holding struct
% out at its vector alignment, where nanofil passes them as a struct of
% words, so only nanofil's own static functions (immintrin.h's
% intrinsics) take or return one.
% The same holds for an _Atomic struct or union (c_types
% atomic_su_type/3), which filcc passes by its own rules (a struct
% holding one is returned through memory).
vector_abi(func(Ret, Ps, _), Env, Ctx) :-
    (   ( holds_vec(Ret, Env, K) ; is_list(Ps), member(P, Ps), holds_vec(P, Env, K) )
    ->  ctx_loc(Ctx, Loc),
        sema_error(Loc, 'a function with external linkage or called through a pointer cannot take or return ~w', [K])
    ;   true
    ).
vector_abi(_, _, _).

% holds_vec(+Type, +Env, -What): Type is, or is an array, struct or
% union with among its elements or members, a GNU vector (What is 'a
% vector') or an _Atomic struct or union.
holds_vec(vec(_, _, _), _, 'a vector') :- !.
holds_vec(atomic(_, _), _, 'an _Atomic struct or union') :- !.
holds_vec(array(T, _), Env, K) :- !, holds_vec(T, Env, K).
holds_vec(SU, Env, K) :-
    su(SU), SU =.. [_, Id], env_defs(Env, Defs),
    get_assoc(Id, Defs, def(_, Members, _, _)),
    member(M, Members), arg(2, M, T), holds_vec(T, Env, K), !.

% call_result(+Callee, +RetType, +IRArgs, +Ctx, -R)//: R is the result
% of calling Callee with IRArgs; setjmp and its kin are intrinsics.
call_result(global(Kind), RetType, IRArgs, Ctx, R) -->
    { op_kind(setjmp(Kind), setjmp) }, !,
    { ( RetType == int, setjmp_args(Kind, IRArgs, Operands) -> true
      ; ctx_loc(Ctx, Loc), sema_error(Loc, 'invalid ~w signature', [Kind]) ) },
    let(w, setjmp(Kind), Operands, V),
    { R = v(V, int) }.
call_result(Callee, RetType, IRArgs, Ctx, R) -->
    { ctx_loc(Ctx, Loc) },
    (   { complex_type(RetType, ldouble) }
    ->  { sema_error(Loc, 'calls returning _Complex long double are not supported yet', []) }
    ;   { memtype(RetType) } -> struct_call(RetType, Callee, IRArgs, Loc, R)
    ;   { RetType == ldouble }
    ->  struct_call(RetType, Callee, IRArgs, Loc, v(Tmp, _)),
        let(x, load(x), [Tmp], V),
        { R = v(V, RetType) }
    ;   { RetType == void }
    ->  emit(call(void, Callee, IRArgs)),
        { R = v(const(0), void) }
    ;   { type_class(RetType, Class) }
    ->  fresh(D),
        emit(call(result(D, Class), Callee, IRArgs)),
        normalize(RetType, D, V),
        { R = v(V, RetType) }
    ;   { sema_error(Loc, 'calls returning ~w are not supported yet',
                     [RetType]) }
    ).

setjmp_args(sigsetjmp, [arg(p, Buf), arg(w, Mask)], [Buf, Mask]).
setjmp_args(setjmp, [arg(p, Buf)], [Buf, const(0)]).
setjmp_args('_setjmp', [arg(p, Buf)], [Buf, const(0)]).

% call_args(+XArgs, +ParamTypes, +Ctx, -IRArgs)//: IRArgs pass the
% arguments whose trees are XArgs. A struct argument goes as
% one word per eightbyte; arguments past the prototype get the default
% promotions.
call_args([], _, _, []) --> [].
call_args([_|_], [atomic(S, P)|_], Ctx, _) --> !,       % c_types atomic_su_type/3
    { ctx_loc(Ctx, Loc), sema_error(Loc, 'parameter of type ~w is not supported yet', [atomic(S, P)]) }.
call_args([XA|XAs], [ParamType|ParamTypes], Ctx, IRArgs) -->
    { abi_memory(ParamType) }, !,
    lower(XA, Ctx, Value0),
    env(Env),
    % An argument for a transparent union initializes the member of its
    % own type in a temporary union, which is passed.
    (   { transparent_argument(ParamType, XA, Env, Member) }
    ->  local_slot(ParamType, V),
        converted(Value0, Member, v(MV, _)),
        store_typed(Member, MV, V)
    ;   converted(Value0, ParamType, v(V, _))
    ),
    abi_source(ParamType, V, Src),
    { ctx_loc(Ctx, Loc), arg_words(ParamType, Env, Loc, Ebs) },
    load_words(Ebs, Src, Words),
    { findall(arg(Class, W),
              ( nth0(I, Ebs, eb(_, _, Class)), nth0(I, Words, W) ),
              IRArgs00),
      pad16_mark(ParamType, Env, IRArgs00, IRArgs0) },
    call_args(XAs, ParamTypes, Ctx, IRArgs1),
    { append(IRArgs0, IRArgs1, IRArgs) }.
call_args([XA|XAs], ParamTypes0, Ctx, IRArgs) -->
    lower(XA, Ctx, Value0),
    (   { ParamTypes0 == [], Value0 = v(V0, Type0), abi_memory(Type0) }
    ->  env(Env),                       % 6.5.2.2p7: no conversion
        abi_source(Type0, V0, Src),
        { ctx_loc(Ctx, Loc),
          (   holds_vec(Type0, Env, K)  % filcc aligns it to its vector
          ->  sema_error(Loc, 'passing ~w to a variadic or unprototyped function is not supported', [K])
          ;   true
          ),
          variadic_words(Type0, Env, Loc, Ebs) },
        load_words(Ebs, Src, Words),
        { findall(arg(Class, W),
                  ( nth0(I, Ebs, eb(_, _, Class)), nth0(I, Words, W) ),
                  IRArgs00),
          pad16_mark(Type0, Env, IRArgs00, IRArgs0),
          ParamTypes = [] }
    ;   (   { ParamTypes0 = [ParamType|ParamTypes] }
        ->  converted(Value0, ParamType, v(V, Type))
        ;   { ParamTypes = [], Value0 = v(_, Type0) },
            (   { arithmetic_type(Type0) }
            ->  { default_promotion(Type0, Type) },
                convert(Value0, Type, v(V, _))
            ;   { Type0 = ptr(_) } -> { Value0 = v(V, Type) }
            ;   { ctx_loc(Ctx, Loc),
                  sema_error(Loc,
                    'passing ~w to a variadic or unprototyped function is not supported',
                    [Type0]) }
            )
        ),
        { type_class(Type, Class), IRArgs0 = [arg(Class, V)] }
    ),
    call_args(XAs, ParamTypes, Ctx, IRArgs1),
    { append(IRArgs0, IRArgs1, IRArgs) }.

% va_cells(+Ebs0, +Leaves, +Type, +Loc, -Ebs): Ebs are the cells in
% which a variadic caller passed a struct or union of Type with
% eightbytes Ebs0 and scalars Leaves: a long double is one x cell,
% 16-aligned, covering its two eightbytes; a pointer eightbyte is p, any
% other l. The x cell aligns the cursor, so a 16-aligned Type must start
% with one.
va_cells(Ebs0, Leaves, Type, Loc, Ebs) :-
    (   memberchk(_-x87, Leaves), Ebs0 = [eb(O, _, _)|_], \+ memberchk(O-x87, Leaves)
    ->  sema_error(Loc, 'va_arg of ~w, which does not start with its long double, is not supported', [Type])
    ;   va_cells(Ebs0, Leaves, Ebs)
    ).
va_cells([], _, []).
va_cells([eb(O, _, _), _|Ebs0], Leaves, [eb(O, 10, x)|Ebs]) :-
    memberchk(O-x87, Leaves), !,
    va_cells(Ebs0, Leaves, Ebs).
va_cells([eb(O, N, K0)|Ebs0], Leaves, [eb(O, N, K)|Ebs]) :-
    ( K0 == p -> K = p ; K = l ),
    va_cells(Ebs0, Leaves, Ebs).

% va_words(+Ebs, +P, -Words)//: Words are read through the va_list at
% P, one per eightbyte at its class.
va_words([], _, []) --> [].
va_words([eb(_, _, K)|Ebs], P, [W|Ws]) -->
    let(K, va_arg, [P], W), va_words(Ebs, P, Ws).

% struct_call(+RetType, +Callee, +Args, +Loc, -R)//: R is the result of a
% call returning a struct: its words land in a fresh local, or the
% callee writes the local through the sret pointer.
struct_call(RetType, Callee, Args, Loc, v(Tmp, RetType)) -->
    env(Env),
    { ret_shape(RetType, Env, Loc, Shape) },
    local_slot(RetType, Tmp),
    (   { Shape == sret }
    ->  emit(call(void, Callee, [arg(p, Tmp)|Args]))
    ;   { Shape = words([eb(_, _, Class)]) }
    ->  fresh(D),
        emit(call(result(D, Class), Callee, Args)),
        { Shape = words(Ebs) },
        store_words(Ebs, [D], Tmp)
    ;   { Shape = words(Ebs) },
        fresh(D1), fresh(D2),
        { Ebs = [eb(_, _, Class1), eb(_, _, Class2)] },
        emit(call(tuple([result(D1, Class1), result(D2, Class2)]), Callee, Args)),
        store_words(Ebs, [D1, D2], Tmp)
    ).

% return_struct(+RetType, +Addr, +Loc)//: return the struct at Addr, in
% words or through the sret pointer.
return_struct(RetType, Addr, Loc) -->
    env(Env),
    { ret_shape(RetType, Env, Loc, Shape) },
    (   { Shape == sret }
    ->  env(Env1),
        { lookup_ordinary(Env1, '%sret', sret(P)) },
        copy_object(RetType, Addr, P),
        term(ret)
    ;   { Shape = words(Ebs) },
        load_words(Ebs, Addr, Words),
        (   { Words = [W] } -> term(ret(W))
        ;   term(rets(Words))
        )
    ).

% normalize(+Type, +V0, -V)//: V is call result V0 of Type, a narrow one
% re-extended: nothing guarantees the callee did.
normalize(Type, V0, V) -->
    (   { int_info(Type, Size, Sign), Size < 4 }
    ->  { narrow_type(Op, Size, Sign) },
        let(w, ext(Op), [V0], V)
    ;   { Type == bool } -> let(w, ext(ub), [V0], V)
    ;   { V = V0 }
    ).

%% Struct values

/* A struct or union rvalue is v(Addr, T): Addr points at storage holding
   the value, a variable's or a temporary's. Copies, arguments and
   returns go an eightbyte at a time (eb(Offset, Bytes, Class)): class p
   if a pointer starts there, so its capability is copied with load(p) and
   store(p, ...), else l, with a short last eightbyte moved in 4-, 2- and 1-byte
   pieces. A value of at most 16 bytes is passed as one word per
   eightbyte, as clang does; a larger return goes through an sret
   pointer. */
su(struct(_)).
su(union(_)).

% memtype(+Type): a value of Type is the address of a copy of it, as a
% struct's or union's is, and is passed and returned as one. A GNU
% vector's is a copy that nothing else writes (vector_value//4).
memtype(Type) :- su(Type).
memtype(vec(_, _, _)).

/* GNU vectors are lowered element by element: a vector value is the
   address of a local slot holding a copy of it, made where an lvalue is
   loaded (loaded//4) or an operator computes it, and never written
   again, so a cast to another vector type of the same size keeps the
   address. An operator loads each element of its operands, applies the
   scalar operator to them, and stores each result. */

% vector_args(+Args, +Params, +Ctx, -Vs)//: Vs are Args' values, each
% converted to its parameter's type as for a call.
vector_args([], [], _, []) --> [].
vector_args([A|As], [P|Ps], Ctx, [V|Vs]) -->
    rval(A, Ctx, V0),
    { ctx_loc(Ctx, Loc) },
    assign_convert(A, V0, P, Loc, V),
    vector_args(As, Ps, Ctx, Vs).

% lanes(+V, +VT, +Ctx, -Ls)//: Ls are the elements, v(X, E), of vector
% value V read as a vector of type VT (the same bytes).
lanes(v(Addr, _), VT, Ctx, Ls) -->
    lanes_loaded(VT, Addr, Ctx, Xs),
    { VT = vec(E, _, _), findall(v(X, E), member(X, Xs), Ls0), Ls = Ls0 }.

% made(+VT, +Ls, -R)//: R is the vector of type VT whose elements are Ls,
% each converted to VT's element type.
made(VT, Ls, v(Addr, VT)) -->
    { VT = vec(E, N, _) },
    (   { length(Ls, N) } -> [] ; { throw(nanofil_error('vector arity')) } ),
    lane_converted(Ls, E, Xs),
    local_slot(VT, Addr),
    lanes_stored(VT, Addr, 0, Xs).

lane_converted([], _, []) --> [].
lane_converted([L|Ls], E, [X|Xs]) -->
    convert(L, E, v(X, _)), lane_converted(Ls, E, Xs).

% imm(+A, +Ctx, -I): argument expression A is an integer constant I, as
% an instruction's immediate operand must be.
imm(A, Ctx, I) -->
    env(Env),
    { ctx_loc(Ctx, Loc),
      (   catch(const_value(A, Env, I, _), not_constant, fail) -> true
      ;   sema_error(Loc, 'this vector builtin needs a constant operand', [])
      ) }.

% Scalar steps on v(V, Type) values, with C's conversions.
bop(Op, A, B, Ctx, R) --> binary(Op, A, B, Ctx, R).
k(N, v(const(N), int)).

% clmul_bits(+I, +A, +B, +Ctx, +Lo0, +Hi0, -Lo, -Hi)//: Lo:Hi is
% Lo0:Hi0 XOR the carry-less product of A by B's bits I to 63, each a
% mask that keeps or clears A's shifted copies, without a branch.
clmul_bits(64, _, _, _, Lo, Hi, Lo, Hi) --> !.
clmul_bits(I, A, B, Ctx, Lo0, Hi0, Lo, Hi) -->
    bop(shr, B, v(const(I), int), Ctx, B1),
    bop(and, B1, v(const(1), ullong), Ctx, Bit),
    bop(sub, v(const(0), ullong), Bit, Ctx, M),
    bop(shl, A, v(const(I), int), Ctx, AL),
    bop(and, AL, M, Ctx, TL),
    bop(xor, Lo0, TL, Ctx, Lo1),
    (   { I =:= 0 } -> { Hi1 = Hi0 }
    ;   { S is 64 - I },
        bop(shr, A, v(const(S), int), Ctx, AH),
        bop(and, AH, M, Ctx, TH),
        bop(xor, Hi0, TH, Ctx, Hi1)
    ),
    { I1 is I + 1 },
    clmul_bits(I1, A, B, Ctx, Lo1, Hi1, Lo, Hi).

% pcmpstr(?Name, ?Len, ?Out): Name is a SSE4.2 string compare with
% lengths Len (e or i) whose result is Out (m, i or a flag ia ... iz).
pcmpstr(Name, Len, Out) :-
    member(Len, [i, e]), member(Out, [m, i, ia, ic, io, is, iz]),
    atomic_list_concat([pcmp, Len, str, Out, '128'], Name).

pcmp_format(I, VT) :-
    F is I /\ 3,
    nth0(F, [vec(uchar, 16, 16), vec(ushort, 8, 16), vec(schar, 16, 16), vec(short, 8, 16)], VT).

% pcmp_valid(+Len, +Ls, +LV, +Ctx, -Vs)//: Vs are 1 for each element of
% Ls within its length, else 0.
pcmp_valid(i, Ls, _, Ctx, Vs) --> pcmp_nonzero(Ls, v(const(1), int), Ctx, Vs).
pcmp_valid(e, Ls, LV, Ctx, Vs) -->
    convert(LV, long, L), bop(lt, L, v(const(0), long), Ctx, Neg),
    bop(sub, v(const(0), long), L, Ctx, NegL),
    isel(Neg, NegL, L, long, Ctx, Abs),
    { numbered(Ls, Js) }, pcmp_below(Js, Abs, Ctx, Vs).
pcmp_nonzero([], _, _, []) --> [].
pcmp_nonzero([L|Ls], P, Ctx, [V|Vs]) -->
    bop(ne, L, v(const(0), int), Ctx, NZ), bop(and, P, NZ, Ctx, V),
    pcmp_nonzero(Ls, V, Ctx, Vs).
pcmp_below([], _, _, []) --> [].
pcmp_below([J|Js], A, Ctx, [V|Vs]) -->
    bop(lt, v(const(J), long), A, Ctx, V), pcmp_below(Js, A, Ctx, Vs).

% pcmp_aggregated(+Agg, +As, +Bs, +VAs, +VBs, +Ctx, -R1)//: IntRes1,
% bit j for element j of B, with the SDM's overrides for invalid
% elements. Where an override makes a pair false, the invalid element is
% first replaced by 65536, which equals no element and lies in no range
% of them, so the pair needs no test of its own.
pcmp_aggregated(0, As0, Bs, VAs, VBs, Ctx, R1) --> !,
    pcmp_masked(As0, VAs, Ctx, As), { numbered(Bs, Js) },
    pcmp_bits(Js, 0, As, Bs, VAs, VBs, Ctx, R1).
pcmp_aggregated(1, As0, Bs, VAs, VBs, Ctx, R1) --> !,
    pcmp_masked_ranges(As0, VAs, Ctx, As), { numbered(Bs, Js) },
    pcmp_bits(Js, 1, As, Bs, VAs, VBs, Ctx, R1).
pcmp_aggregated(3, As, Bs0, VAs, VBs, Ctx, R1) --> !,
    pcmp_masked(Bs0, VBs, Ctx, Bs), pcmp_nots(VAs, Ctx, NAs), { numbered(Bs, Js) },
    pcmp_bits(Js, 3, As, Bs, NAs, VBs, Ctx, R1).
pcmp_aggregated(Agg, As, Bs, VAs, VBs, Ctx, R1) -->
    { numbered(Bs, Js) }, pcmp_bits(Js, Agg, As, Bs, VAs, VBs, Ctx, R1).

pcmp_masked([], [], _, []) --> [].
pcmp_masked([X|Xs], [V|Vs], Ctx, [Y|Ys]) -->
    isel(V, X, v(const(65536), int), int, Ctx, Y), pcmp_masked(Xs, Vs, Ctx, Ys).
% a range whose bounds are not both valid gets the empty [65536, Hi]
pcmp_masked_ranges([], [], _, []) --> [].
pcmp_masked_ranges([Lo, Hi|Xs], [VLo, VHi|Vs], Ctx, [Lo1, Hi1|Ys]) -->
    bop(and, VLo, VHi, Ctx, V), isel(V, Lo, v(const(65536), int), int, Ctx, Lo1),
    convert(Hi, int, Hi1), pcmp_masked_ranges(Xs, Vs, Ctx, Ys).
pcmp_nots([], _, []) --> [].
pcmp_nots([V|Vs], Ctx, [N|Ns]) --> bop(xor, V, v(const(1), int), Ctx, N), pcmp_nots(Vs, Ctx, Ns).
pcmp_bits([], _, _, _, _, _, _, []) --> [].
pcmp_bits([J|Js], Agg, As, Bs, VAs, VBs, Ctx, [R|Rs]) -->
    pcmp_bit(Agg, J, As, Bs, VAs, VBs, Ctx, R),
    pcmp_bits(Js, Agg, As, Bs, VAs, VBs, Ctx, Rs).

pcmp_bit(0, J, As, Bs, _, VBs, Ctx, R) -->        % equal any; As masked
    { nth0(J, Bs, B), nth0(J, VBs, VB) },
    pcmp_any(As, B, Ctx, v(const(0), int), Any),
    bop(and, Any, VB, Ctx, R).
pcmp_bit(1, J, As, Bs, _, VBs, Ctx, R) -->        % ranges; As masked
    { nth0(J, Bs, B), nth0(J, VBs, VB) },
    pcmp_ranges(As, B, Ctx, v(const(0), int), Any),
    bop(and, Any, VB, Ctx, R).
pcmp_bit(2, J, As, Bs, VAs, VBs, Ctx, R) -->      % equal each
    { nth0(J, As, A), nth0(J, Bs, B), nth0(J, VAs, VA), nth0(J, VBs, VB) },
    bop(eq, A, B, Ctx, E), bop(and, VA, VB, Ctx, Both), bop(and, Both, E, Ctx, T),
    bop(or, VA, VB, Ctx, Either), bop(xor, Either, v(const(1), int), Ctx, Neither),
    bop(or, T, Neither, Ctx, R).
pcmp_bit(3, J, As, Bs, NAs, _, Ctx, R) -->        % equal ordered; Bs masked
    { length(As, N), K1 is N - 1 - J, numlist(0, K1, Ks) },
    pcmp_ordered(Ks, J, As, Bs, NAs, Ctx, v(const(1), int), R).

pcmp_any([], _, _, Acc, Acc) --> [].
pcmp_any([A|As], B, Ctx, Acc0, Acc) -->
    bop(eq, A, B, Ctx, E), bop(or, Acc0, E, Ctx, Acc1),
    pcmp_any(As, B, Ctx, Acc1, Acc).

pcmp_ranges([], _, _, Acc, Acc) --> [].
pcmp_ranges([Lo, Hi|As], B, Ctx, Acc0, Acc) -->
    bop(le, Lo, B, Ctx, C1), bop(le, B, Hi, Ctx, C2),
    bop(and, C1, C2, Ctx, C), bop(or, Acc0, C, Ctx, Acc1),
    pcmp_ranges(As, B, Ctx, Acc1, Acc).

% an invalid element of A matches anything (NA, its negated validity, is
% 1); an invalid element of B, masked, matches no valid one of A
pcmp_ordered([], _, _, _, _, _, Acc, Acc) --> [].
pcmp_ordered([K|Ks], J, As, Bs, NAs, Ctx, Acc0, Acc) -->
    { X is J + K, nth0(K, As, A), nth0(K, NAs, NA), nth0(X, Bs, B) },
    bop(eq, A, B, Ctx, E), bop(or, NA, E, Ctx, T),
    bop(and, Acc0, T, Ctx, Acc1),
    pcmp_ordered(Ks, J, As, Bs, NAs, Ctx, Acc1, Acc).

% pcmp_polarity(+Pol, +R1, +VBs, +Ctx, -R2)//: IntRes2.
pcmp_polarity(Pol, R1, _, _, R1) --> { Pol /\ 1 =:= 0 }, !.
pcmp_polarity(1, R1, _, Ctx, R2) --> pcmp_xors(R1, _, Ctx, R2).
pcmp_polarity(3, R1, VBs, Ctx, R2) --> pcmp_xors(R1, VBs, Ctx, R2).
pcmp_xors([], _, _, []) --> [].
pcmp_xors([R|Rs], Ms, Ctx, [X|Xs]) -->
    { var(Ms) -> M = v(const(1), int), Ms1 = Ms ; Ms = [M|Ms1] },
    bop(xor, R, M, Ctx, X), pcmp_xors(Rs, Ms1, Ctx, Xs).

% pcmp_result(+Out, +Msb, +VT, +N, +R2, +Js, +R20, +VaN, +VbN, +Ret, +Ctx, -R)//
% the index of IntRes2's lowest set bit, N if none: ctz of it with bit N
% set; or of its highest, the bits up to it counted less 1, N if none
pcmp_result(i, 0, _, N, R2, Js, _, _, _, _, Ctx, v(I, int)) --> !,
    pcmp_mask(R2, Js, Ctx, v(const(0), int), M0),
    { Stop is 1 << N }, bop(or, M0, v(const(Stop), int), Ctx, M1),
    convert(M1, ullong, v(X, _)), bit_count(ctz, 32, X, C), let(w, copy, [C], I).
pcmp_result(i, 1, _, N, R2, Js, _, _, _, _, Ctx, R) --> !,
    pcmp_mask(R2, Js, Ctx, v(const(0), int), M),
    convert(M, ullong, v(X, _)), smear([1, 2, 4, 8, 16], X, S), popcount64(S, P),
    let(l, sub, [P, const(1)], Hi), let(w, copy, [Hi], HiW),
    bop(eq, M, v(const(0), int), Ctx, None),
    isel(None, v(const(N), int), v(HiW, int), int, Ctx, R).
pcmp_result(m, 0, _, _, R2, Js, _, _, _, Ret, Ctx, R) --> !,
    pcmp_mask(R2, Js, Ctx, v(const(0), int), M),
    { Z = v(const(0), int) },
    made(vec(ushort, 8, 16), [M, Z, Z, Z, Z, Z, Z, Z], v(Addr, _)), { R = v(Addr, Ret) }.
pcmp_result(m, 1, VT, _, R2, _, _, _, _, Ret, Ctx, R) --> !,
    pcmp_units(R2, Ctx, Us),
    made(VT, Us, v(Addr, _)), { R = v(Addr, Ret) }.
pcmp_result(ic, _, _, _, R2, _, _, _, _, _, Ctx, R) --> !, pcmp_or(R2, Ctx, R).
pcmp_result(ia, _, _, _, R2, _, _, _, VbN, _, Ctx, R) --> !,
    pcmp_or(R2, Ctx, C), bop(xor, C, v(const(1), int), Ctx, NC), bop(and, NC, VbN, Ctx, R).
pcmp_result(io, _, _, _, _, _, R20, _, _, _, _, R20) --> !.
pcmp_result(is, _, _, _, _, _, _, VaN, _, _, Ctx, R) --> !, bop(xor, VaN, v(const(1), int), Ctx, R).
pcmp_result(iz, _, _, _, _, _, _, _, VbN, _, Ctx, R) --> bop(xor, VbN, v(const(1), int), Ctx, R).

pcmp_mask([], [], _, M, M) --> [].
pcmp_mask([B|Bs], [J|Js], Ctx, M0, M) -->
    bop(shl, B, v(const(J), int), Ctx, S), bop(or, M0, S, Ctx, M1), pcmp_mask(Bs, Js, Ctx, M1, M).
pcmp_units([], _, []) --> [].
pcmp_units([B|Bs], Ctx, [U|Us]) -->
    bop(sub, v(const(0), int), B, Ctx, U), pcmp_units(Bs, Ctx, Us).
pcmp_or([B|Bs], Ctx, R) --> pcmp_or_(Bs, Ctx, B, R).
pcmp_or_([], _, R, R) --> [].
pcmp_or_([B|Bs], Ctx, R0, R) --> bop(or, R0, B, Ctx, R1), pcmp_or_(Bs, Ctx, R1, R).

addsub_lanes([], [], _, _, []) --> [].
addsub_lanes([A|As], [B|Bs], J, Ctx, [O|Os]) -->
    { J /\ 1 =:= 0 -> Op = sub ; Op = add },
    bop(Op, A, B, Ctx, O), { J1 is J + 1 },
    addsub_lanes(As, Bs, J1, Ctx, Os).

fma_lanes([], [], [], _, _, _, []) --> [].
fma_lanes([A|As], [B|Bs], [C0|Cs], Sub, J, Ctx, [v(D, E)|Os]) -->
    (   { Sub == even, J /\ 1 =:= 0 } -> unary(neg, C0, Ctx, C) ; { C = C0 } ),
    { A = v(X, E), B = v(Y, _), C = v(Z, _),
      ( E == float -> K = s, F = fmaf ; K = d, F = fma ) },
    fresh(D),
    emit(call(result(D, K), global(F), [arg(K, X), arg(K, Y), arg(K, Z)])),
    { J1 is J + 1 },
    fma_lanes(As, Bs, Cs, Sub, J1, Ctx, Os).

% half_type(+VT, -HT): HT is the 16-byte half of the 32-byte vector VT.
half_type(vec(E, N, _), vec(E, H, 16)) :- H is N // 2.

% halves(+Vs, +Off, -Hs): Hs are Vs with each 32-byte vector replaced by
% its half at Off; a 16-byte count vector or a scalar is kept.
halves([], _, []) --> [].
halves([V|Vs], Off, [H|Hs]) -->
    env(Env),
    (   { V = v(A, VT), VT = vec(_, _, _), type_size_align(VT, Env, 32, _) }
    ->  { half_type(VT, HT) }, offset(A, Off, B), { H = v(B, HT) }
    ;   { H = V }
    ),
    halves(Vs, Off, Hs).

perm2_half(J, I, VA, VB, C) -->
    { S is (I >> (4 * J)) /\ 15, Off is 16 * J, HT = vec(ullong, 2, 16) },
    offset(C, Off, D),
    (   { S /\ 8 =\= 0 }
    ->  lanes_stored(HT, D, 0, [const(0), const(0)])
    ;   { S /\ 2 =:= 0 -> Src0 = VA ; Src0 = VB },
        { SOff is 16 * (S /\ 1) }, offset(Src0, SOff, Src),
        copy_object(HT, Src, D)
    ).

permuted([], _, _, []) --> [].
permuted([I|Is], VA, Ctx, [L|Ls]) -->
    { k(7, K7), k(2, K2) },
    bop(and, I, K7, Ctx, J), bop(shl, J, K2, Ctx, Off0), convert(Off0, long, v(Off, _)),
    let(p, add, [VA, Off], P), load_typed(uint, P, Ctx, X), { L = v(X, uint) },
    permuted(Is, VA, Ctx, Ls).

% safety_error(+Msg)//: call zsafety_error with Msg, a Fil-C panic.
safety_error(Msg) -->
    env(Env0), { new_literal(Msg, Sym, Env0, Env) }, set_env(Env),
    let(p, copy, [global(Sym)], Addr),
    emit(call(void, global(zsafety_error), [arg(p, Addr)])).

% An _Atomic struct or union of size P (c_types atomic_su_type/3) is
% accessed as one P-byte unsigned integer, its padding stored as zero.
atomic_word(P, T) :- memberchk(P-T, [1-uchar, 2-ushort, 4-uint, 8-ulong]).

% atomic_rmw_value(...)//: the result R of an atomic read-modify-write
% builtin on a scalar T at Addr (builtin//4's rmw_builtin clause).
atomic_rmw_value(Family, Op, Which, T, Addr, V, V0, Loc, Ctx, R) -->
    { ( T = ptr(_), Op \== xchg -> To = long ; To = T ) },
    assign_convert(V, V0, To, Loc, V1),
    rmw(T, Addr, Op, V1, Ctx, Old, New),
    { Which == old -> R0 = Old ; R0 = New },
    (   { Family == c11, T = ptr(_), Op \== xchg, R0 = v(A, _) }
    ->  % Built on a null base: no capability, as filcc's result has,
        % and not one launder.pl could trace back to A.
        let(l, ptoi, [A], I), let(p, add, [const(0), I], D), { R = v(D, T) }
    ;   { R = R0 }
    ).

% atomic_su_loaded(+S, +P, +Addr, +Ctx, -R)//: R, an S, is read from the
% atomic object at Addr by one P-byte load into a P-byte copy.
atomic_su_loaded(S, P, Addr, Ctx, v(Slot, S)) -->
    { atomic_word(P, T) },
    local_slot(atomic(S, P), Slot),
    load_typed(T, Addr, Ctx, X), store_typed(T, X, Slot).

% atomic_su_word(+S, +P, +V, +Ctx, -W)//: W is the P-byte integer that
% the S value V is in an atomic object: V's bytes, then zeros.
atomic_su_word(S, P, v(Src, _), Ctx, W) -->
    { atomic_word(P, T) },
    local_slot(atomic(S, P), Slot),
    store_typed(T, const(0), Slot), copy_object(S, Src, Slot),
    load_typed(T, Slot, Ctx, W).

cpu_word(Sym, Off, Ctx, W) -->
    let(p, copy, [global(Sym)], G), offset(G, Off, A), load_typed(uint, A, Ctx, W).

% isel(+C, +A, +B, +T, +Ctx, -R)//: R, of integer type T, is A where the
% int C is 1 and B where it is 0: B ^ ((A ^ B) & -C).
isel(C, A, B, T, Ctx, R) -->
    convert(A, T, A1), convert(B, T, B1),
    { k(0, Z) }, bop(sub, Z, C, Ctx, M0), convert(M0, T, M),
    bop(xor, A1, B1, Ctx, D), bop(and, D, M, Ctx, D1),
    bop(xor, B1, D1, Ctx, R0), convert(R0, T, R).

% clamped(+X, +Lo, +Hi, +T, +Ctx, -R)//: R is int X clamped to [Lo, Hi].
clamped(X, Lo, Hi, T, Ctx, R) -->
    { k(Lo, VLo), k(Hi, VHi) },
    bop(lt, X, VLo, Ctx, CLo), isel(CLo, VLo, X, long, Ctx, X1),
    bop(gt, X1, VHi, Ctx, CHi), isel(CHi, VHi, X1, long, Ctx, X2),
    convert(X2, T, R).

numbered(Ls, Is) :- length(Ls, N), N1 is N - 1, numlist(0, N1, Is).

v16qu(vec(uchar, 16, 16)).
v8hu(vec(ushort, 8, 16)).
v4su(vec(uint, 4, 16)).
v2du(vec(ullong, 2, 16)).
v16qi(vec(char, 16, 16)).
v8hi(vec(short, 8, 16)).
v4si(vec(int, 4, 16)).
v2di(vec(llong, 2, 16)).

% vector_op(+Short, +Args, +Vs, +Ret, +Ctx, -R)//: R is the result of
% __builtin_ia32_Short on argument expressions Args, whose values are Vs.
% AVX2's per-lane builtins (c_types lane_builtin/2): the SSE builtin
% on each 16-byte half of the 32-byte operands, with the same immediate
% and the same 16-byte shift count, the halves joined.
vector_op(Name, Args, Vs, Ret, Ctx, R) -->
    { lane_builtin(Name, Name128) }, !,
    { half_type(Ret, RetH) },
    halves(Vs, 0, Vs0), halves(Vs, 16, Vs1),
    vector_op(Name128, Args, Vs0, RetH, Ctx, v(A0, _)),
    vector_op(Name128, Args, Vs1, RetH, Ctx, v(A1, _)),
    local_slot(Ret, C),
    copy_object(RetH, A0, C), offset(C, 16, C1), copy_object(RetH, A1, C1),
    { R = v(C, Ret) }.
% VEXTRACTI128 and VEXTRACTF128: imm8 bit 0 picks the half, which a
% vector value, a copy nothing writes, may share.
vector_op(Name, [_, A], [v(W, _), _], Ret, Ctx, v(H, Ret)) -->
    { memberchk(Name, [extract128i256, vextractf128_si256, vextractf128_ps256,
                       vextractf128_pd256]) }, !,
    imm(A, Ctx, I), { Off is 16 * (I /\ 1) }, offset(W, Off, H).
% VINSERTI128 and VINSERTF128: W with the half imm8 bit 0 picks replaced.
vector_op(Name, [_, _, A], [v(W, _), v(H, HT), _], Ret, Ctx, v(C, Ret)) -->
    { memberchk(Name, [insert128i256, vinsertf128_si256, vinsertf128_ps256,
                       vinsertf128_pd256]) }, !,
    imm(A, Ctx, I), { Off is 16 * (I /\ 1) },
    local_slot(Ret, C), copy_object(Ret, W, C),
    offset(C, Off, D), copy_object(HT, H, D).
% VPERM2I128 and VPERM2F128: each half of the result is the half of A
% or B that imm8's nibble for it picks (bits 0-1: A's low, A's high, B's
% low, B's high), or zero where the nibble's bit 3 is set.
vector_op(Name, [_, _, A], [v(VA, _), v(VB, _), _], Ret, Ctx, v(C, Ret)) -->
    { memberchk(Name, [permti256, vperm2f128_si256, vperm2f128_ps256,
                       vperm2f128_pd256]) }, !,
    imm(A, Ctx, I), local_slot(Ret, C),
    perm2_half(0, I, VA, VB, C), perm2_half(1, I, VA, VB, C).
% VPERMD and VPERMPS: element i of the result is A's element at B's
% element i mod 8, read at that offset in A's copy.
vector_op(Name, _, [v(VA, _), VB], Ret, Ctx, R) -->
    { memberchk(Name, [permvarsi256, permvarsf256]) }, !,
    { Q = vec(uint, 8, 32) }, lanes(VB, Q, Ctx, Is),
    permuted(Is, VA, Ctx, Out),
    made(Q, Out, v(Addr, _)), { R = v(Addr, Ret) }.
vector_op(Name, [_, A], [V, _], E, Ctx, L) -->
    { memberchk(Name, [vec_ext_v32qi, vec_ext_v16hi, vec_ext_v8si, vec_ext_v4di]) }, !,
    { V = v(_, VT), VT = vec(_, N, _) },
    imm(A, Ctx, I), { J is I mod N },
    lanes(V, VT, Ctx, Ls), { nth0(J, Ls, v(X, _)), L = v(X, E) }.
% filcc compiles VZEROUPPER and VZEROALL to its run-time "Unhandled
% intrinsic" error, as _mm_lfence's.
vector_op(Name, _, [], _, _, v(const(0), void)) -->
    { memberchk(Name, [vzeroupper, vzeroall]) }, !,
    { format(codes(Msg), 'Unhandled intrinsic:   call void @llvm.x86.avx.~w()', [Name]) },
    safety_error(Msg).
% ADDSUBPS and ADDSUBPD subtract in the even elements and add in the
% odd; the FMA builtins round a * b + c once (libm's fma), and the
% fmaddsub ones subtract c in the even elements.
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name, [addsubps, addsubpd]) }, !,
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb),
    addsub_lanes(La, Lb, 0, Ctx, Out),
    made(Ret, Out, R).
vector_op(Name, _, [VA, VB, VC], Ret, Ctx, R) -->
    { memberchk(Name-Sub, [vfmaddps-none, vfmaddpd-none, vfmaddsubps-even, vfmaddsubpd-even]) }, !,
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb), lanes(VC, Ret, Ctx, Lc),
    fma_lanes(La, Lb, Lc, Sub, 0, Ctx, Out),
    made(Ret, Out, R).
% VPERMILPS picks within each 128-bit lane by imm8's 2-bit fields;
% VPERMILPD's element i picks by imm8 bit i within its lane.
vector_op(vpermilps, [_, A], [V, _], Ret, Ctx, R) --> !,
    imm(A, Ctx, I), { Q = vec(uint, 4, 16) }, lanes(V, Q, Ctx, Ls),
    { findall(L, ( between(0, 3, J), S is (I >> (2 * J)) /\ 3, nth0(S, Ls, L) ), Out) },
    made(Q, Out, v(Addr, _)), { R = v(Addr, Ret) }.
vector_op(Name, [_, A], [V, _], Ret, Ctx, R) -->
    { memberchk(Name, [vpermilpd, vpermilpd256]) }, !,
    imm(A, Ctx, I), { Ret = vec(_, N, Al), Q = vec(ullong, N, Al) }, lanes(V, Q, Ctx, Ls),
    { N1 is N - 1,
      findall(L, ( between(0, N1, J), S is (J /\ -2) + ((I >> J) /\ 1), nth0(S, Ls, L) ), Out) },
    made(Q, Out, v(Addr, _)), { R = v(Addr, Ret) }.
% VSHUFPD on 32 bytes: element j is A's (even j) or B's (odd j) element
% in j's lane that imm8 bit j picks.
vector_op(shufpd256, [_, _, C], [VA, VB, _], Ret, Ctx, R) --> !,
    imm(C, Ctx, I), { Q = vec(ullong, 4, 32) },
    lanes(VA, Q, Ctx, La), lanes(VB, Q, Ctx, Lb),
    { findall(L, ( between(0, 3, J), S is (J /\ -2) + ((I >> J) /\ 1),
                   ( J /\ 1 =:= 0 -> nth0(S, La, L) ; nth0(S, Lb, L) ) ), Out) },
    made(Q, Out, v(Addr, _)), { R = v(Addr, Ret) }.
% lddqu is an unaligned 16-byte load, checked as _mm_loadu_si128's.
vector_op(lddqu, _, [v(P, _)], Ret, _, v(Copy, Ret)) --> !,
    local_slot(Ret, Copy),
    vector_access(read, vec(char, 16, 1), P),
    copy_object(Ret, P, Copy).
vector_op(Name, _, [V], _, Ctx, v(M, int)) -->
    { memberchk(Name-VT-Bit, [pmovmskb128-vec(uchar, 16, 16)-7,
                              movmskps-vec(uint, 4, 16)-31,
                              movmskpd-vec(ullong, 2, 16)-63,
                              pmovmskb256-vec(uchar, 32, 32)-7,
                              movmskps256-vec(uint, 8, 32)-31,
                              movmskpd256-vec(ullong, 4, 32)-63]) }, !,
    lanes(V, VT, Ctx, Ls),
    sign_bits(Ls, 0, Bit, Ctx, v(const(0), int), v(M, _)).
vector_op(Name, _, [V, C], Ret, Ctx, R) -->
    { shift_builtin(Name, Kind, imm) }, !,
    shifted_lanes(Kind, V, C, Ret, Ctx, R).
vector_op(Name, _, [V, CV], Ret, Ctx, R) -->
    { shift_builtin(Name, Kind, vector) }, !,
    { v2du(Q) }, lanes(CV, Q, Ctx, [C|_]),
    shifted_lanes(Kind, V, C, Ret, Ctx, R).
vector_op(Name, [_, A], [V, _], Ret, Ctx, R) -->
    { memberchk(Name-Dir, [pslldqi128_byteshift-left, psrldqi128_byteshift-right]) }, !,
    imm(A, Ctx, I0), { I is I0 /\ 255 },
    { v16qu(B) }, lanes(V, B, Ctx, Ls),
    { numbered(Ls, Is), k(0, Z),
      findall(L, ( member(J, Is),
                   ( Dir == left -> S is J - I ; S is J + I ),
                   ( S >= 0, S < 16 -> nth0(S, Ls, L) ; L = Z ) ), Out) },
    made(B, Out, v(Addr, _)), { R = v(Addr, Ret) }.
vector_op(Name, _, [A, B], Ret, Ctx, R) -->
    { memberchk(Name-Lo-Hi, [packsswb128-(-128)-127, packuswb128-0-255,
                             packssdw128-(-32768)-32767, packusdw128-0-65535]) }, !,
    { [A, B] = [v(_, In), _] },
    lanes(A, In, Ctx, La), lanes(B, In, Ctx, Lb),
    { append(La, Lb, Ls), Ret = vec(RE, _, _) },
    clamp_all(Ls, Lo, Hi, RE, Ctx, Out),
    made(Ret, Out, R).
vector_op(Name, [_, A], [V, _], Ret, Ctx, R) -->
    { memberchk(Name, [pshufd, pshuflw, pshufhw]) }, !,
    imm(A, Ctx, I),
    lanes(V, Ret, Ctx, Ls),
    { findall(L, ( nth0(J, Ls, _), shuffled(Name, I, J, S), nth0(S, Ls, L) ), Out) },
    made(Ret, Out, R).
vector_op(palignr128, [_, _, A], [VA, VB, _], Ret, Ctx, R) --> !,
    imm(A, Ctx, I0), { I is I0 /\ 255 },
    { v16qu(B) }, lanes(VB, B, Ctx, Lb), lanes(VA, B, Ctx, La),
    { append(Lb, La, T), k(0, Z),
      findall(L, ( between(0, 15, J), S is J + I,
                   ( S < 32 -> nth0(S, T, L) ; L = Z ) ), Out) },
    made(B, Out, v(Addr, _)), { R = v(Addr, Ret) }.
vector_op(pblendvb128, _, [VA, VB, VM], Ret, Ctx, R) --> !,
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb), lanes(VM, Ret, Ctx, Lm),
    blendv(La, Lb, Lm, Ctx, Out),
    made(Ret, Out, R).
vector_op(pblendw128, [_, _, A], [VA, VB, _], Ret, Ctx, R) --> !,
    imm(A, Ctx, I),
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb),
    { findall(L, ( nth0(J, La, X), nth0(J, Lb, Y),
                   ( I >> J /\ 1 =:= 1 -> L = Y ; L = X ) ), Out) },
    made(Ret, Out, R).
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name-In-Wide, [pmuludq128-vec(uint, 4, 16)-ullong,
                               pmuldq128-vec(int, 4, 16)-llong]) }, !,
    lanes(VA, In, Ctx, [A0, _, A2, _]), lanes(VB, In, Ctx, [B0, _, B2, _]),
    convert(A0, Wide, X0), convert(A2, Wide, X2),
    bop(mul, X0, B0, Ctx, P0), bop(mul, X2, B2, Ctx, P2),
    made(Ret, [P0, P2], R).
% PCLMULQDQ: the carry-less product of A's quadword imm8 bit 0 selects
% and B's quadword bit 4 selects, as the XOR over each bit i set in b of
% a shifted left by i (its low quadword) and right by 64 - i (its high).
vector_op(pclmulqdq128, [_, _, C], [VA, VB, _], Ret, Ctx, R) --> !,
    imm(C, Ctx, I),
    { v2du(Q), SA is I /\ 1, SB is (I >> 4) /\ 1 },
    lanes(VA, Q, Ctx, La), lanes(VB, Q, Ctx, Lb),
    { nth0(SA, La, A), nth0(SB, Lb, B), Z = v(const(0), ullong) },
    clmul_bits(0, A, B, Ctx, Z, Z, Lo, Hi),
    made(Ret, [Lo, Hi], R).
% SHUFPD and SHUFPS: imm8 picks each half's elements, the low half's
% from A and the high half's from B; done on integer lanes, bit-exact.
vector_op(Name, [_, _, C], [VA, VB, _], Ret, Ctx, R) -->
    { memberchk(Name-Q-Bits, [shufpd-vec(ullong, 2, 16)-1, shufps-vec(uint, 4, 16)-2]) }, !,
    imm(C, Ctx, I),
    lanes(VA, Q, Ctx, La), lanes(VB, Q, Ctx, Lb),
    { Q = vec(_, N, _), Half is N // 2, Mask is (1 << Bits) - 1, N1 is N - 1,
      findall(L, ( between(0, N1, J), S is (I >> (Bits * J)) /\ Mask,
                   ( J < Half -> nth0(S, La, L) ; nth0(S, Lb, L) ) ), Out) },
    made(Q, Out, v(Addr, _)), { R = v(Addr, Ret) }.
% SSE4.2's PCMPESTR* and PCMPISTR* (Intel SDM 4.1): imm8 bits 0-1 give
% the elements' format, 2-3 the aggregation, 4-5 the polarity, and 6
% the index's end or the mask's form; the lengths are explicit (e, the
% absolute value of an int, saturated) or implicit (i, up to the first
% zero element). IntRes1 and IntRes2 are computed element by element,
% branch-free, then the index, mask or one flag is the result.
vector_op(Name, Args, Vs, Ret, Ctx, R) -->
    { pcmpstr(Name, Len, Out) }, !,
    { last(Args, IA) }, imm(IA, Ctx, I),
    { pcmp_format(I, VT), VT = vec(_, N, _) },
    (   { Len == e } -> { Vs = [VA, LA, VB, LB, _] } ; { Vs = [VA, VB, _], LA = none, LB = none } ),
    lanes(VA, VT, Ctx, La), lanes(VB, VT, Ctx, Lb),
    pcmp_valid(Len, La, LA, Ctx, Va), pcmp_valid(Len, Lb, LB, Ctx, Vb),
    { Agg is (I >> 2) /\ 3, Pol is (I >> 4) /\ 3, Msb is (I >> 6) /\ 1 },
    (   { memberchk(Out, [is, iz]) } -> { R2 = [none] }   % the lengths alone
    ;   pcmp_aggregated(Agg, La, Lb, Va, Vb, Ctx, R1),
        pcmp_polarity(Pol, R1, Vb, Ctx, R2)
    ),
    { last(Va, VaN), last(Vb, VbN), R2 = [R20|_], numbered(R2, Js) },
    pcmp_result(Out, Msb, VT, N, R2, Js, R20, VaN, VbN, Ret, Ctx, R).
vector_op(pmaddwd128, _, [VA, VB], Ret, Ctx, R) --> !,
    { v8hi(H) }, lanes(VA, H, Ctx, La), lanes(VB, H, Ctx, Lb),
    pair_products(La, Lb, uint, Ctx, Out),
    made(Ret, Out, R).
vector_op(pmaddubsw128, _, [VA, VB], Ret, Ctx, R) --> !,
    { v16qu(U), v16qi(S) }, lanes(VA, U, Ctx, La), lanes(VB, S, Ctx, Lb),
    pair_products(La, Lb, int, Ctx, Sums),
    clamp_all(Sums, -32768, 32767, short, Ctx, Out),
    made(Ret, Out, R).
vector_op(psadbw128, _, [VA, VB], Ret, Ctx, R) --> !,
    { v16qu(U) }, lanes(VA, U, Ctx, La), lanes(VB, U, Ctx, Lb),
    { length(La1, 8), append(La1, La2, La), length(Lb1, 8), append(Lb1, Lb2, Lb) },
    abs_diff_sum(La1, Lb1, Ctx, v(const(0), int), S1),
    abs_diff_sum(La2, Lb2, Ctx, v(const(0), int), S2),
    made(Ret, [S1, S2], R).
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name-In-Shift, [pmulhuw128-vec(ushort, 8, 16)-16,
                                pmulhw128-vec(short, 8, 16)-16]) }, !,
    lanes(VA, In, Ctx, La), lanes(VB, In, Ctx, Lb),
    mulhi(La, Lb, Shift, Ctx, Out),
    made(Ret, Out, R).
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name-In, [pavgb128-vec(uchar, 16, 16), pavgw128-vec(ushort, 8, 16)]) }, !,
    lanes(VA, In, Ctx, La), lanes(VB, In, Ctx, Lb),
    averaged(La, Lb, Ctx, Out),
    made(Ret, Out, R).
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name, [psignb128, psignw128, psignd128]) }, !,
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb),
    signed_lanes(La, Lb, Ctx, Out),
    made(Ret, Out, R).
vector_op(Name, _, [VA, VB], Ret, Ctx, R) -->
    { memberchk(Name-Op-Sat, [phaddw128-add-no, phaddd128-add-no, phsubw128-sub-no,
                              phsubd128-sub-no, phaddsw128-add-yes, phsubsw128-sub-yes]) }, !,
    lanes(VA, Ret, Ctx, La), lanes(VB, Ret, Ctx, Lb),
    { append(La, Lb, Ls), Ret = vec(E, _, _) },
    horizontal(Ls, Op, Sat, E, Ctx, Out),
    made(Ret, Out, R).
vector_op(pshufb128, _, [VA, VB], Ret, Ctx, R) --> !,
    { v16qu(U), VA = v(AAddr, _) }, lanes(VB, U, Ctx, Lb),
    shuffled_bytes(Lb, AAddr, Ctx, Out),
    made(U, Out, v(Addr, _)), { R = v(Addr, Ret) }.
vector_op(Name, _, [VA, VB], int, Ctx, v(T, int)) -->
    { memberchk(Name, [ptestz128, ptestc128, ptestnzc128]) }, !,
    { v2du(Q) }, lanes(VA, Q, Ctx, La), lanes(VB, Q, Ctx, Lb),
    tested(La, Lb, z, Ctx, Z), tested(La, Lb, c, Ctx, C),
    (   { Name == ptestz128 } -> { v(T, _) = Z }
    ;   { Name == ptestc128 } -> { v(T, _) = C }
    ;   { k(0, K0) }, bop(eq, Z, K0, Ctx, NZ), bop(eq, C, K0, Ctx, NC),
        bop(and, NZ, NC, Ctx, v(T, _))
    ).
vector_op(Name, [_, A], [V, _], Ret, Ctx, R) -->
    { atom_concat(vec_ext_, _, Name) }, !,
    imm(A, Ctx, I0),
    { V = v(_, VT), VT = vec(_, N, _), I is I0 mod N },
    lanes(V, VT, Ctx, Ls), { nth0(I, Ls, L) },
    convert(L, Ret, R).
vector_op(Name, [_, _, A], [V, X, _], Ret, Ctx, R) -->
    { atom_concat(vec_set_, _, Name) }, !,
    imm(A, Ctx, I0),
    { Ret = vec(_, N, _), I is I0 mod N },
    lanes(V, Ret, Ctx, Ls),
    { nth0(I, Ls, _, Rest), nth0(I, Out, X, Rest) },
    made(Ret, Out, R).
vector_op(undef128, _, [], Ret, _, R) --> !,          % unspecified: zero
    { Ret = vec(_, N, _), length(Ls, N), maplist(=(v(const(0), int)), Ls) },
    made(Ret, Ls, R).
vector_op(Name, _, [V], Ret, Ctx, R) -->
    { memberchk(Name-F, [cvtss2si-float, cvtss2si64-float, cvtsd2si-double, cvtsd2si64-double]) }, !,
    { V = v(_, VT) }, lanes(V, VT, Ctx, [X|_]),
    rounded_even(X, F, Ctx, Y),
    convert(Y, Ret, R).
% CVTPD2PS: the two doubles rounded to float (to nearest, as the
% default MXCSR and a C conversion round), the upper two elements zero.
vector_op(cvtpd2ps, _, [V], Ret, Ctx, R) --> !,
    { V = v(_, VT) }, lanes(V, VT, Ctx, [A, B]),
    convert(A, float, FA), convert(B, float, FB),
    made(Ret, [FA, FB, v(const(0), int), v(const(0), int)], R).
vector_op(Name, _, _, _, Ctx, _) -->
    { ctx_loc(Ctx, Loc), sema_error(Loc, '__builtin_ia32_~w is not supported', [Name]) }.

% shift_builtin(?Name, ?Kind, ?Count): Name shifts each element, Kind
% shl, shr (logical) or sar, by an int count or the low quadword of a
% vector.
shift_builtin(Name, Kind, Count) :-
    member(Kind-P, [shl-psll, shr-psrl, sar-psra]),
    member(W, [w, d, q]),
    member(Count-S, [imm-'i128', vector-'128']),
    atomic_list_concat([P, W, S], Name),
    \+ ( Kind == sar, W == q ).

% shifted_lanes(+Kind, +V, +C, +Ret, +Ctx, -R)//: a count at or above
% the element width gives 0, or the sign, for sar.
shifted_lanes(Kind, V, C, Ret, Ctx, R) -->
    { Ret = vec(E, N, A), int_info(E, Bytes, _), Bits is 8 * Bytes, Max is Bits - 1,
      unsigned_type(E, UE),
      ( Kind == sar -> LT = vec(E, N, A) ; LT = vec(UE, N, A) ) },
    convert(C, ullong, CU),
    { k(Bits, KB), k(Max, KM) },
    bop(lt, CU, KB, Ctx, InRange),
    (   { Kind == sar }
    ->  isel(InRange, CU, KM, int, Ctx, S)
    ;   bop(and, CU, KM, Ctx, S0), convert(S0, int, S)
    ),
    lanes(V, LT, Ctx, Ls),
    shift_each(Ls, Kind, S, InRange, UE, Ctx, Out),
    made(Ret, Out, R).

shift_each([], _, _, _, _, _, []) --> [].
shift_each([L|Ls], Kind, S, InRange, UE, Ctx, [O|Os]) -->
    (   { Kind == sar } -> bop(shr, L, S, Ctx, O)
    ;   { Kind == shl -> Op = shl ; Op = shr },
        bop(Op, L, S, Ctx, O0), convert(O0, UE, O1),
        isel(InRange, O1, v(const(0), int), UE, Ctx, O)
    ),
    shift_each(Ls, Kind, S, InRange, UE, Ctx, Os).

unsigned_type(E, U) :-
    int_info(E, Bytes, _),
    memberchk(Bytes-U, [1-uchar, 2-ushort, 4-uint, 8-ullong]).

sign_bits([], _, _, _, M, M) --> [].
sign_bits([L|Ls], I, Bit, Ctx, M0, M) -->
    bop(shr, L, v(const(Bit), int), Ctx, B0), convert(B0, int, B),
    bop(shl, B, v(const(I), int), Ctx, B1),
    bop(or, M0, B1, Ctx, M1),
    { I1 is I + 1 },
    sign_bits(Ls, I1, Bit, Ctx, M1, M).

clamp_all([], _, _, _, _, []) --> [].
clamp_all([L|Ls], Lo, Hi, T, Ctx, [O|Os]) -->
    convert(L, long, L1),
    clamped(L1, Lo, Hi, T, Ctx, O),
    clamp_all(Ls, Lo, Hi, T, Ctx, Os).

% shuffled(+Name, +Imm, +J, -S): element J of pshufd, pshuflw or
% pshufhw's result is element S of its operand.
shuffled(pshufd, I, J, S) :- S is (I >> (2 * J)) /\ 3.
shuffled(pshuflw, I, J, S) :- ( J < 4 -> S is (I >> (2 * J)) /\ 3 ; S = J ).
shuffled(pshufhw, I, J, S) :- ( J >= 4 -> S is 4 + ((I >> (2 * (J - 4))) /\ 3) ; S = J ).

blendv([], [], [], _, []) --> [].
blendv([A|As], [B|Bs], [M|Ms], Ctx, [O|Os]) -->
    { M = v(_, T) },
    bop(lt, M, v(const(0), int), Ctx, C),
    isel(C, B, A, T, Ctx, O),
    blendv(As, Bs, Ms, Ctx, Os).

% pair_products(+As, +Bs, +T, +Ctx, -Sums)//: Sums are A0*B0 + A1*B1 for
% each pair of elements, computed in T.
pair_products([], [], _, _, []) --> [].
pair_products([A0, A1|As], [B0, B1|Bs], T, Ctx, [S|Ss]) -->
    convert(A0, int, X0), convert(A1, int, X1),
    convert(B0, int, Y0), convert(B1, int, Y1),
    bop(mul, X0, Y0, Ctx, P0), bop(mul, X1, Y1, Ctx, P1),
    convert(P0, T, Q0), convert(P1, T, Q1),
    bop(add, Q0, Q1, Ctx, S),
    pair_products(As, Bs, T, Ctx, Ss).

abs_diff_sum([], [], _, S, S) --> [].
abs_diff_sum([A|As], [B|Bs], Ctx, S0, S) -->
    bop(sub, A, B, Ctx, D),
    bop(lt, D, v(const(0), int), Ctx, Neg),
    bop(sub, v(const(0), int), D, Ctx, ND),
    isel(Neg, ND, D, int, Ctx, AD),
    bop(add, S0, AD, Ctx, S1),
    abs_diff_sum(As, Bs, Ctx, S1, S).

mulhi([], [], _, _, []) --> [].
mulhi([A|As], [B|Bs], Shift, Ctx, [O|Os]) -->
    bop(mul, A, B, Ctx, P),
    bop(shr, P, v(const(Shift), int), Ctx, O),
    mulhi(As, Bs, Shift, Ctx, Os).

horizontal([], _, _, _, _, []) --> [].
horizontal([A, B|Ls], Op, Sat, E, Ctx, [O|Os]) -->
    bop(Op, A, B, Ctx, O0),
    (   { Sat == yes } -> convert(O0, long, O1), clamped(O1, -32768, 32767, E, Ctx, O)
    ;   { O = O0 }
    ),
    horizontal(Ls, Op, Sat, E, Ctx, Os).

averaged([], [], _, []) --> [].
averaged([A|As], [B|Bs], Ctx, [O|Os]) -->
    bop(add, A, B, Ctx, S), bop(add, S, v(const(1), int), Ctx, S1),
    bop(shr, S1, v(const(1), int), Ctx, O),
    averaged(As, Bs, Ctx, Os).

signed_lanes([], [], _, []) --> [].
signed_lanes([A|As], [B|Bs], Ctx, [O|Os]) -->
    { A = v(_, T), k(0, Z) },
    bop(lt, B, Z, Ctx, Neg), bop(eq, B, Z, Ctx, IsZ),
    bop(sub, Z, A, Ctx, NA),
    isel(Neg, NA, A, T, Ctx, O1),
    isel(IsZ, Z, O1, T, Ctx, O),
    signed_lanes(As, Bs, Ctx, Os).

% shuffled_bytes(+Idx, +Addr, +Ctx, -Out)//: pshufb: byte J is 0 where
% control byte J has its top bit set, else byte (control & 15) of the
% copy at Addr, which is 16 bytes, so no index leaves it.
shuffled_bytes([], _, _, []) --> [].
shuffled_bytes([I|Is], Addr, Ctx, [O|Os]) -->
    bop(and, I, v(const(15), int), Ctx, J), convert(J, long, v(JL, _)),
    let(p, add, [Addr, JL], P),
    load_typed(uchar, P, Ctx, X),
    bop(and, I, v(const(128), int), Ctx, Top),
    bop(ne, Top, v(const(0), int), Ctx, Zero),
    isel(Zero, v(const(0), int), v(X, uchar), uchar, Ctx, O),
    shuffled_bytes(Is, Addr, Ctx, Os).

% tested(+As, +Bs, +Which, +Ctx, -F)//: ptest's ZF (A & B all zero) or
% CF (~A & B all zero), an int.
tested(As, Bs, Which, Ctx, F) -->
    tested_or(As, Bs, Which, Ctx, v(const(0), ullong), Or),
    bop(eq, Or, v(const(0), int), Ctx, F).

tested_or([], [], _, _, Or, Or) --> [].
tested_or([A|As], [B|Bs], Which, Ctx, Or0, Or) -->
    (   { Which == z } -> { A1 = A } ; unary(bnot, A, Ctx, A1) ),
    bop(and, A1, B, Ctx, X), bop(or, Or0, X, Ctx, Or1),
    tested_or(As, Bs, Which, Ctx, Or1, Or).

% rounded_even(+X, +F, +Ctx, -Y)//: Y is float or double X rounded to an
% integer, ties to even, as cvtss2si and cvtsd2si round by default:
% adding and subtracting 2^23 (2^52) with X's sign rounds a smaller
% magnitude; a larger one, an infinity or a NaN is kept.
rounded_even(X, F, Ctx, Y) -->
    { F == float -> (IT = uint, Sign = 0x80000000, Magic = 0x4B000000, Abs = 0x7fffffff)
    ; (IT = ullong, Sign = 0x8000000000000000, Magic = 0x4330000000000000, Abs = 0x7fffffffffffffff) },
    bits_of(X, F, IT, Ctx, XB),
    bop(and, XB, v(const(Sign), IT), Ctx, S),
    bop(or, S, v(const(Magic), IT), Ctx, MB),
    bits_of(MB, IT, F, Ctx, M),
    bop(add, X, M, Ctx, X1), convert(X1, F, X2),
    bop(sub, X2, M, Ctx, X3), convert(X3, F, X4),
    bits_of(X4, F, IT, Ctx, RB),
    bop(and, XB, v(const(Abs), IT), Ctx, AB),
    bop(ge, AB, v(const(Magic), IT), Ctx, Big),
    isel(Big, XB, RB, IT, Ctx, YB),
    bits_of(YB, IT, F, Ctx, Y).

% bits_of(+V, +From, +To, +Ctx, -R)//: R has V's bytes, read as To.
bits_of(v(V, _), From, To, Ctx, R) -->
    local_slot(From, Tmp), store_typed(From, V, Tmp),
    loaded(To, Tmp, Ctx, R).

% generic_vector_op(+Name, +Args, +T, +Ctx, -R)//: a generic vector
% builtin of result type T.
generic_vector_op('__builtin_nondeterministic_value', [_], T, _, R) --> !,
    { T = vec(_, N, _), length(Zs, N), maplist(=(v(const(0), int)), Zs) },
    made(T, Zs, R).
generic_vector_op('__builtin_shufflevector', [A, B|Is], T, Ctx, R) --> !,
    rval(A, Ctx, VA), rval(B, Ctx, VB),
    { VA = v(_, VT) }, lanes(VA, VT, Ctx, La), lanes(VB, VT, Ctx, Lb),
    { append(La, Lb, Ls), length(Ls, NL) },
    shuffle_picks(Is, Ls, NL, Ctx, Out),
    made(T, Out, R).
generic_vector_op('__builtin_convertvector', [A, _], T, Ctx, R) --> !,
    rval(A, Ctx, VA), { VA = v(_, VT) },
    lanes(VA, VT, Ctx, Ls),
    made(T, Ls, R).
generic_vector_op(Name, Args, T, Ctx, R) -->
    { atom_concat('__builtin_elementwise_', Op, Name), T = vec(E, _, _) },
    elementwise_args(Args, T, Ctx, Vs),
    { ctx_loc(Ctx, Loc),
      (   int_type(E), int_info(E, Bytes, Sign),
          ( memberchk(Op, [add_sat, sub_sat]) -> Bytes =< 2 ; true )
      ->  true
      ;   sema_error(Loc, '~w of a vector of ~w is not supported', [Name, E])
      ) },
    elementwise(Op, Vs, T, E, Sign, Bytes, Ctx, R).

shuffle_picks([], _, _, _, []) --> [].
shuffle_picks([I|Is], Ls, NL, Ctx, [L|Out]) -->
    imm(I, Ctx, K),
    { ctx_loc(Ctx, Loc),
      (   K =:= -1 -> L = v(const(0), int)                % undefined
      ;   K >= 0, K < NL -> nth0(K, Ls, L)
      ;   sema_error(Loc, 'shuffle index ~w out of range', [K])
      ) },
    shuffle_picks(Is, Ls, NL, Ctx, Out).

elementwise_args([], _, _, []) --> [].
elementwise_args([A|As], T, Ctx, [V|Vs]) -->
    rval(A, Ctx, V0), convert(V0, T, V),
    elementwise_args(As, T, Ctx, Vs).

elementwise(Op, Vs, T, E, Sign, Bytes, Ctx, R) -->
    lanes_of(Vs, T, Ctx, Lss),
    { transpose_lanes(Lss, Rows) },
    elementwise_rows(Rows, Op, E, Sign, Bytes, Ctx, Out),
    made(T, Out, R).

lanes_of([], _, _, []) --> [].
lanes_of([V|Vs], T, Ctx, [Ls|Lss]) --> lanes(V, T, Ctx, Ls), lanes_of(Vs, T, Ctx, Lss).

transpose_lanes([Ls], Rows) :- !, findall([L], member(L, Ls), Rows).
transpose_lanes([As, Bs], Rows) :- pairs_rows(As, Bs, Rows).
pairs_rows([], [], []).
pairs_rows([A|As], [B|Bs], [[A, B]|Rs]) :- pairs_rows(As, Bs, Rs).

elementwise_rows([], _, _, _, _, _, []) --> [].
elementwise_rows([Row|Rows], Op, E, Sign, Bytes, Ctx, [O|Os]) -->
    elementwise_one(Op, Row, E, Sign, Bytes, Ctx, O),
    elementwise_rows(Rows, Op, E, Sign, Bytes, Ctx, Os).

elementwise_one(abs, [A], E, _, _, Ctx, O) -->
    { k(0, Z) }, bop(lt, A, Z, Ctx, Neg), bop(sub, Z, A, Ctx, NA),
    isel(Neg, NA, A, E, Ctx, O).
elementwise_one(min, [A, B], E, _, _, Ctx, O) -->
    bop(lt, A, B, Ctx, C), isel(C, A, B, E, Ctx, O).
elementwise_one(max, [A, B], E, _, _, Ctx, O) -->
    bop(gt, A, B, Ctx, C), isel(C, A, B, E, Ctx, O).
elementwise_one(Op, [A, B], E, Sign, Bytes, Ctx, O) -->
    { memberchk(Op-BOp, [add_sat-add, sub_sat-sub]),
      Bits is 8 * Bytes,
      (   Sign == signed -> Lo is -(1 << (Bits - 1)), Hi is (1 << (Bits - 1)) - 1
      ;   Lo = 0, Hi is (1 << Bits) - 1
      ) },
    convert(A, int, A1), convert(B, int, B1),
    bop(BOp, A1, B1, Ctx, S), convert(S, long, S1),
    clamped(S1, Lo, Hi, E, Ctx, O).

% vector_access(+K, +VT, +Addr)//: a K (read or write) access of a
% vector of type VT at Addr is checked as one access of its full width,
% with its alignment capped at 8, before any of its 8-byte chunks
% (docs/vector-access.md), as filcc checks it.
vector_access(K, VT, Addr) -->
    env(Env),
    { type_size_align(VT, Env, Size, A), Align is min(A, 8) },
    emit(access(K, Addr, Size, Align)).

% vector_chunks_loaded(+Ebs, +Src, -Xs)//, vector_chunks_stored(+Ebs,
% +Xs, +Dst)//: a vector store's 8-byte chunks, loaded from the copy
% that is its value before the full-width check, and stored after it.
vector_chunks_loaded([], _, []) --> [].
vector_chunks_loaded([eb(Off, _, _)|Ebs], Src, [X|Xs]) -->
    offset(Src, Off, S), let(l, load(l), [S], X),
    vector_chunks_loaded(Ebs, Src, Xs).

vector_chunks_stored([], [], _) --> [].
vector_chunks_stored([eb(Off, _, _)|Ebs], [X|Xs], Dst) -->
    offset(Dst, Off, D), emit(store(l, X, D)),
    vector_chunks_stored(Ebs, Xs, Dst).

% lanes_loaded(+VT, +Addr, +Ctx, -Xs)//: Xs are the elements of the
% vector of type VT at Addr.
lanes_loaded(vec(E, N, _), Addr, Ctx, Xs) -->
    env(Env),
    { type_size_align(E, Env, ES, _), N1 is N - 1, numlist(0, N1, Is) },
    lanes_loaded_(Is, E, ES, Addr, Ctx, Xs).

lanes_loaded_([], _, _, _, _, []) --> [].
lanes_loaded_([I|Is], E, ES, Addr, Ctx, [X|Xs]) -->
    { Off is I * ES }, offset(Addr, Off, P),
    load_typed(E, P, Ctx, X),
    lanes_loaded_(Is, E, ES, Addr, Ctx, Xs).

% lanes_stored(+VT, +Addr, +I, +Xs)//: store Xs as the elements of the
% vector of type VT at Addr from element I.
lanes_stored(_, _, _, []) --> [].
lanes_stored(VT, Addr, I, [X|Xs]) -->
    { VT = vec(E, _, _) }, env(Env),
    { type_size_align(E, Env, ES, _), Off is I * ES },
    offset(Addr, Off, P),
    store_typed(E, X, P),
    { I1 is I + 1 },
    lanes_stored(VT, Addr, I1, Xs).

% lane_results(+Xs, +Ys, +Op, +E, +RE, +Ctx, -Zs)//: Zs, of element
% type RE, are Op applied to elements Xs and Ys of type E: a comparison
% gives -1 where it holds, as GNU C's does, and other operators wrap
% to the element type.
lane_results([], [], _, _, _, _, []) --> [].
lane_results([X|Xs], [Y|Ys], Op, E, RE, Ctx, [Z|Zs]) -->
    binary(Op, v(X, E), v(Y, E), Ctx, Z0),
    (   { cmp_op(Op, _, _) }
    ->  binary(sub, v(const(0), int), Z0, Ctx, Z1)
    ;   { Z1 = Z0 }
    ),
    convert(Z1, RE, v(Z, _)),
    lane_results(Xs, Ys, Op, E, RE, Ctx, Zs).

lane_unary([], _, _, _, []) --> [].
lane_unary([X|Xs], Op, E, Ctx, [Z|Zs]) -->
    unary(Op, v(X, E), Ctx, Z0),
    convert(Z0, E, v(Z, _)),
    lane_unary(Xs, Op, E, Ctx, Zs).

% eightbytes(+Type, +Env, +Loc, -Ebs): Ebs are the eightbytes of Type.
eightbytes(Type, Env, Loc, Ebs) :-
    catch(type_size_align(Type, Env, Size, _), bad(Why),
          sema_error(Loc, '~w has an unsupported type (~w)', [Type, Why])),
    ptr_offsets(Type, Env, 0, PtrOffs0, []),
    sort(PtrOffs0, PtrOffs),
    Last is (Size + 7) // 8 - 1,
    findall(eb(Off, N, Class),
            (   between(0, Last, I),
                Off is 8 * I,
                N is min(8, Size - Off),
                ( memberchk(Off, PtrOffs) -> Class = p ; Class = l )
            ),
            Ebs).

% ptr_offsets(+Type, +Env, +Base, -Offs0, ?Offs): Offs0-Offs is the
% difference list of the offsets, from Base, where Type holds pointers.
ptr_offsets(ptr(_), _, Base, [Base|Offs], Offs) :- !.
ptr_offsets(array(ElemType, N), Env, Base, Offs0, Offs) :-
    integer(N),
    !,
    ptr_offsets(ElemType, Env, 0, ElemOffs, []),
    (   ElemOffs == [] -> Offs0 = Offs
    ;   type_size_align(ElemType, Env, Size, _),
        Last is N - 1,
        findall(I, between(0, Last, I), Indices),
        foldl(elem_ptrs(ElemType, Env, Base, Size), Indices, Offs0, Offs)
    ).
ptr_offsets(SU, Env, Base, Offs0, Offs) :-
    su(SU),
    !,
    SU =.. [_, Id],
    env_defs(Env, Defs),
    get_assoc(Id, Defs, def(_, Members, _, _)),
    foldl(member_ptrs(Env, Base), Members, Offs0, Offs).
ptr_offsets(_, _, _, Offs, Offs).

elem_ptrs(ElemType, Env, Base, Size, I, Offs0, Offs) :-
    Base1 is Base + I * Size,
    ptr_offsets(ElemType, Env, Base1, Offs0, Offs).

member_ptrs(Env, Base, m(_, Type, Off), Offs0, Offs) :-
    Base1 is Base + Off,
    ptr_offsets(Type, Env, Base1, Offs0, Offs).
member_ptrs(_, _, m(_, _, _, bits(_, _)), Offs, Offs).

% arg_words(+Type, +Env, +Loc, -Ebs): Ebs are the eightbytes in which a
% struct or union argument of Type is passed. A byval one (class MEMORY)
% goes only in the generic packet, where its words are its bytes, so a
% float member does not matter; its eightbytes start at an 8-aligned
% offset, as clang's do for alignments up to 8, the most nanofil's
% types have. Others are classified as SysV does (abi_eightbytes/4).
arg_words(ldouble, _, _, [eb(0, 8, l), eb(8, 8, l)]) :- !.
arg_words(Type, Env, Loc, Ebs) :-
    (   byval_type(Type, Env) -> eightbytes(Type, Env, Loc, Ebs)
    ;   abi_eightbytes(Type, Env, Loc, Ebs)
    ).

% abi_memory(+Type): an argument or result of Type crosses calls as the
% words of its bytes (arg_words/4): a struct or union, or a long double,
% whose 10 bytes and 6 zero bytes of padding go as two l words, as in
% clang's generic packet (docs/float.md).
abi_memory(Type) :- memtype(Type).
abi_memory(ldouble).

% abi_source(+Type, +V, -Addr)//: Addr holds the bytes of the value V of
% Type: V itself for a struct or union, whose value is its address; a
% fresh 16-byte local for a long double. Only store(x) ever writes the
% local, so its last 6 bytes stay zero.
abi_source(ldouble, V, Addr) --> !,
    local_slot(ldouble, Addr),
    emit(store(x, V, Addr)).
abi_source(_, Addr, Addr) --> [].

% arm_value(+Type, +V0, -V)//: V is the ?: arm value V0 as the join's
% phi carries it: a long double through memory, since no phi has class x.
arm_value(ldouble, V0, A) --> !, abi_source(ldouble, V0, A).
arm_value(_, V, V) --> [].

% x87_type(+Type, +Env): Type is or holds a long double. clang passes
% none of them in the fast convention's registers (a long double is
% digit 3, on the native stack), and nanofil makes a function taking or
% returning one generic-only (docs/float.md).
x87_type(ldouble, _) :- !.
x87_type(Type, Env) :-
    su(Type), leaves(Type, Env, 0, Leaves, []), memberchk(_-x87, Leaves).

% pad16_mark(+Type, +Env, +Args0, -Args): an argument of Type with
% alignment 16 that holds a long double starts at a 16-aligned packet
% offset, as clang lays out the generic packet: Args is Args0 after a
% pad16 marker, which pad_args//3 resolves once the word count before
% it is known.
pad16_mark(Type, Env, Args, [pad16|Args]) :-
    x87_type(Type, Env), !.
pad16_mark(_, _, Args, Args).

% pad_args(+Args0, +N0, -Args)// and pad_params(+Params0, +N0, -Params)//:
% each pad16 marker becomes a zero l word when N0 words, counting an
% sret pointer, precede it at an odd count, and is dropped otherwise.
pad_args([], _, []) --> [].
pad_args([pad16|As0], N0, As) --> !,
    (   { N0 mod 2 =:= 1 } -> { As = [arg(l, const(0))|As1], N = N0 + 1 }
    ;   { As = As1, N = N0 }
    ),
    { N1 is N }, pad_args(As0, N1, As1).
pad_args([A|As0], N0, [A|As]) --> { N is N0 + 1 }, pad_args(As0, N, As).

pad_params([], _, []) --> [].
pad_params([pad16|Ps0], N0, Ps) --> !,
    (   { N0 mod 2 =:= 1 } -> fresh(P), { Ps = [param(l, P)|Ps1], N is N0 + 1 }
    ;   { Ps = Ps1, N = N0 }
    ),
    pad_params(Ps0, N, Ps1).
pad_params([P|Ps0], N0, [P|Ps]) --> { N is N0 + 1 }, pad_params(Ps0, N, Ps).

% generic_only_type(+Type, +Env): clang gives a function taking a
% struct or union of Type no fast entry: it is byval, or (as for a
% result, float_pair_type/2) an eightbyte of it holds two floats, which clang passes as <2 x float>,
% a type outside the fast signature's digits. nanofil makes such a
% function generic-only too, so the signatures agree.
% A byval result is an sret pointer, which leaves the fast entry.
generic_only_type(Type, Env) :- x87_type(Type, Env), !.
generic_only_type(Type, Env) :- byval_type(Type, Env), !.
generic_only_type(Type, Env) :- float_pair_type(Type, Env).

float_pair_type(Type, Env) :-
    \+ byval_type(Type, Env),
    eightbytes(Type, Env, unknown, Ebs),
    leaves(Type, Env, 0, Leaves, []),
    member(eb(O, _, _), Ebs), End is O + 8,
    findall(T, ( member(Off-T, Leaves), Off >= O, Off < End ), [T1, T2|Ts]),
    forall(member(T, [T1, T2|Ts]), T == float), !.

% byval_type(+Type, +Env): a struct or union of Type has SysV class
% MEMORY, so clang passes it byval and returns it through sret: it is
% larger than 16 bytes, or packed with misaligned members.
byval_type(Type, Env) :-
    type_size_align(Type, Env, Size, _),
    ( Size > 16 -> true ; unaligned_type(Type, Env) ).

% ret_shape(+Type, +Env, +Loc, -Shape): Shape is how a struct or union
% of Type is returned: sret, or words(Eightbytes).
ret_shape(ldouble, _, _, words([eb(0, 8, l), eb(8, 8, l)])) :- !.
ret_shape(Type, Env, Loc, Shape) :-
    (   byval_type(Type, Env) -> Shape = sret
    ;   abi_eightbytes(Type, Env, Loc, Ebs),
        Shape = words(Ebs)
    ).

% abi_eightbytes(+Type, +Env, +Loc, -Ebs): the eightbytes of a struct
% or union of 16 bytes or less, classed as the SysV psABI (3.2.3) and
% clang do. An eightbyte is p where a pointer starts. One holding only
% floating members is SSE: d if a double is among them, s for a lone
% float at its start, else l, for clang's <2 x float>, whose bytes go
% in an integer word in nanofil and in the generic packet's cell in
% both (so the function is generic-only in clang, by signature). Any
% other eightbyte is INTEGER, l. One without a scalar in it (only
% padding, as after aligned(16) on a struct of one int, or only unnamed
% bit-fields) is NO_CLASS, and is not passed at all, as clang does: its
% coerced type covers only the other eightbyte.
abi_eightbytes(Type, Env, Loc, Ebs) :-
    classed_eightbytes(Type, Env, Loc, Leaves, Ebs0),
    include(holds_leaf(Leaves), Ebs0, Ebs).

% classed_eightbytes(+Type, +Env, +Loc, -Leaves, -Ebs): Ebs are all the
% eightbytes of Type, classed as abi_eightbytes/4 does; Leaves are its
% scalars (leaves/5).
classed_eightbytes(Type, Env, Loc, Leaves, Ebs) :-
    eightbytes(Type, Env, Loc, Ebs0),
    leaves(Type, Env, 0, Leaves, []),
    maplist(eightbyte_class(Leaves), Ebs0, Ebs).

% variadic_words(+Type, +Env, +Loc, -Ebs): the eightbytes in which a
% struct or union of Type is passed past a prototype. clang passes it
% byval there, every eightbyte in the packet, NO_CLASS ones included,
% which is where va_arg reads them.
variadic_words(Type, Env, Loc, Ebs) :-
    (   ( Type == ldouble ; byval_type(Type, Env) )
    ->  arg_words(Type, Env, Loc, Ebs)
    ;   classed_eightbytes(Type, Env, Loc, _, Ebs)
    ).

holds_leaf(Leaves, eb(O, _, _)) :-
    End is O + 8,
    member(Off-T, Leaves),
    ( T == x87 -> LeafEnd is Off + 16 ; LeafEnd is Off + 1 ),  % X87UP too
    Off < End, LeafEnd > O, !.

eightbyte_class(_, eb(O, N, p), eb(O, N, p)) :- !.
eightbyte_class(Leaves, eb(O, N, _), eb(O, N, K)) :-
    End is O + 8,
    findall(Off-T, ( member(Off-T, Leaves), Off >= O, Off < End ), In),
    (   In \== [], forall(member(_-T, In), memberchk(T, [float, double]))
    ->  (   memberchk(_-double, In) -> K = d
        ;   forall(member(Off-_, In), Off =:= O) -> K = s
        ;   K = l
        )
    ;   K = l
    ).

% leaves(+Type, +Env, +Base, -Leaves0, ?Leaves): Leaves0-Leaves are the
% scalars of Type as Offset-Kind, Offset from Base and Kind one of int,
% ptr, float, double or x87; a bit-field is an int at its unit.
leaves(float, _, B, [B-float|L], L) :- !.
leaves(double, _, B, [B-double|L], L) :- !.
leaves(ldouble, _, B, [B-x87|L], L) :- !.
leaves(ptr(_), _, B, [B-ptr|L], L) :- !.
leaves(vec(T, N, _), Env, B, L0, L) :- !, leaves(array(T, N), Env, B, L0, L).
leaves(array(T, N), Env, B, L0, L) :-
    integer(N), N > 0, !,
    type_size_align(T, Env, Size, _),
    Last is N - 1, numlist(0, Last, Is),
    foldl(elem_leaves(T, Env, B, Size), Is, L0, L).
leaves(SU, Env, B, L0, L) :-
    su(SU), !,
    SU =.. [_, Id], env_defs(Env, Defs),
    get_assoc(Id, Defs, def(_, Members, _, _)),
    foldl(member_leaves(Env, B), Members, L0, L).
leaves(array(_, _), _, _, L, L) :- !.
leaves(_, _, B, [B-int|L], L).

elem_leaves(T, Env, B, Size, I, L0, L) :-
    B1 is B + I * Size, leaves(T, Env, B1, L0, L).

member_leaves(Env, B, m(_, T, Off), L0, L) :-
    B1 is B + Off, leaves(T, Env, B1, L0, L).
member_leaves(_, B, m(_, _, Off, bits(_, _)), [B1-int|L], L) :- B1 is B + Off.

% copy_object(+Type, +Src, +Dst)//: copy the object of Type at Src to
% Dst, an eightbyte at a time. Two kinds of object are copied by the
% runtime's zmemmove instead (never a memcpy the program defines), which
% checks both whole ranges first and keeps each capability whose word is
% 8-aligned at both ends:
% - one of more than 40 bytes, as filcc copies it (FilPizlonator's
%   InlineMemmoveDstSizeLimit): a word at a time, minizip's 64 KB
%   `*zi = ziinit` was a 16k-word function;
% - one aligned below 8 that holds a pointer (libmbim's, elfutils' and
%   parted's packed structs), which may be at any address: load(p) there
%   would trap, and an eightbyte copied as bytes would lose the
%   capability of a pointer that the address happens to align.
copy_object(Type, Src, Dst) -->
    env(Env),
    { eightbytes(Type, Env, unknown, Ebs) },
    (   { type_size_align(Type, Env, Size, Align),
          (   Size > 40
          ->  true
          ;   Align < 8, ptr_offsets(Type, Env, 0, [_|_], [])
          ) }
    ->  emit(call(void, global(zmemmove), [arg(p, Dst), arg(p, Src), arg(l, const(Size))]))
    ;   copy_ebs(Ebs, Src, Dst)
    ).

copy_ebs([], _, _) --> [].
copy_ebs([eb(Off, N, Class)|Ebs], Src, Dst) -->
    offset(Src, Off, S),
    offset(Dst, Off, D),
    (   { Class == p }
    ->  let(p, load(p), [S], V),
        emit(store(p, V, D))
    ;   { pieces(N, 0, Pieces) },
        copy_pieces(Pieces, S, D)
    ),
    copy_ebs(Ebs, Src, Dst).

% pieces(+N, +Off, -Pieces): Pieces are N bytes from offset Off as
% p(Offset, Bytes, Load, Store), widest first. The cut after the member
% commits to the widest piece that fits.
pieces(0, _, []) :- !.
pieces(N, Off, [p(Off, Bytes, Load, Store)|Pieces]) :-
    member(Bytes-Load-Store, [8-l-l, 4-uw-w, 2-uh-h, 1-ub-b]),
    Bytes =< N,
    !,
    N1 is N - Bytes,
    Off1 is Off + Bytes,
    pieces(N1, Off1, Pieces).

copy_pieces([], _, _) --> [].
copy_pieces([p(Off, _, Load, Store)|Pieces], Src, Dst) -->
    offset(Src, Off, S),
    offset(Dst, Off, D),
    let(l, load(Load), [S], V),
    emit(store(Store, V, D)),
    copy_pieces(Pieces, Src, Dst).

% load_words(+Ebs, +Addr, -Words)//: Words are the words of the value at
% Addr, one per eightbyte.
load_words([], _, []) --> [].
load_words([eb(Off, N, Class)|Ebs], Addr, [W|Words]) -->
    offset(Addr, Off, P),
    (   { memberchk(Class, [p, s, d, x]) } -> let(Class, load(Class), [P], W)
    ;   { pieces(N, 0, Pieces) },
        load_pieces(Pieces, P, none, W)
    ),
    load_words(Ebs, Addr, Words).

% load_pieces(+Pieces, +P, +Acc0, -W)//: W is Acc0 (none at first) or'd
% with each of Pieces loaded from P and shifted into place.
load_pieces([], _, W, W) --> [].
load_pieces([p(Off, _, Load, _)|Pieces], P, Acc0, W) -->
    offset(P, Off, P1),
    let(l, load(Load), [P1], Piece0),
    (   { Off =:= 0 } -> { Piece = Piece0 }
    ;   { Shift is 8 * Off },
        let(l, shl, [Piece0, const(Shift)], Piece)
    ),
    (   { Acc0 == none } -> { Acc = Piece }
    ;   let(l, or, [Acc0, Piece], Acc)
    ),
    load_pieces(Pieces, P, Acc, W).

% store_words(+Ebs, +Words, +Addr)//: store Words, one per eightbyte,
% into the object at Addr.
store_words([], [], _) --> [].
store_words([eb(Off, N, Class)|Ebs], [W|Words], Addr) -->
    offset(Addr, Off, P),
    (   { memberchk(Class, [p, s, d, x]) } -> emit(store(Class, W, P))
    ;   { pieces(N, 0, Pieces) },
        store_pieces(Pieces, W, P)
    ),
    store_words(Ebs, Words, Addr).

% store_pieces(+Pieces, +W, +P)//: store each of Pieces of word W, shifted
% down, at P.
store_pieces([], _, _) --> [].
store_pieces([p(Off, _, _, Store)|Pieces], W, P) -->
    offset(P, Off, P1),
    (   { Off =:= 0 } -> { Piece = W }
    ;   { Shift is 8 * Off },
        let(l, shr, [W, const(Shift)], Piece)
    ),
    emit(store(Store, Piece, P1)),
    store_pieces(Pieces, W, P).

%% Static initializers

/* static_items(+Type, +Init, +Loc, +Env0, -Env, -Items): the data items
   of a global of type Type. Each leaf of Init becomes a chunk
   chunk(Offset, Bytes, Item), a later one replacing an earlier one at
   the same offset, then the gaps are zero-filled. A pointer is
   item(p, sym(S, Off)); string literals in initializers become data of
   their own. The chunks are kept by offset as they are made, so that a
   designator that goes back (each row of tree-sitter's parse tables
   starts with a high index) overrides in time logarithmic in their
   number rather than linear. */
static_items(Type, Init, Loc, Env0, Env, Items) :-
    type_size_align(Type, Env0, Size, _),
    (   Init == none -> Leaves = []
    ;   init_leaves(Type, Init, c(Env0, none, Loc), Leaves)
    ),
    empty_assoc(Chunks0),
    foldl(static_leaf_once(Loc), Leaves, s(Env0, Chunks0, 0)-no, s(Env, Chunks, _)-_),
    assoc_to_values(Chunks, Sorted),
    fill_items(Sorted, 0, Size, Loc, Items).

% fill_items(+Chunks, +Pos, +Size, +Loc, -Items): Items are the items of
% Chunks, sorted by offset, with zero(N) filling the gaps from Pos to
% Size.
fill_items([], Pos, Size, _, Zeros) :-
    (   Pos < Size -> N is Size - Pos, Zeros = [zero(N)]
    ;   Zeros = []
    ).
fill_items([chunk(Off, N, Item)|Chunks], Pos, Size, Loc, Items) :-
    (   Off < Pos -> sema_error(Loc, 'overlapping initializers', [])
    ;   true
    ),
    (   Off > Pos -> Gap is Off - Pos, Items = [zero(Gap), Item|Items1]
    ;   Items = [Item|Items1]
    ),
    Pos1 is Off + N,
    fill_items(Chunks, Pos1, Size, Loc, Items1).

% int_chunk(+Off, +Type, +V, -Chunk): Chunk holds integer V of Type at
% Off.
int_chunk(Off, Type, V, chunk(Off, N, item(Width, const(U)))) :-
    int_info(Type, N, _),
    memberchk(N-Width, [1-b, 2-h, 4-w, 8-l]),
    convert_int(V, Type, U).

% static_leaf_once(+Loc, +Leaf, +S0-Str0, -S-Str): static_leaf/4,
% committed: a choicepoint left per leaf would keep every leaf's state
% alive. Str is yes when the chunks may hold a string's bytes as one
% chunk; a leaf before the end so far (a designator that goes back)
% first splits those into a chunk per byte, so that it overrides only
% the bytes it covers.
static_leaf_once(Loc, Leaf, s(Env, Chunks0, End)-Str0, S-Str) :-
    arg(1, Leaf, Off),
    (   Str0 == yes, Off < End
    ->  split_strs(Chunks0, Chunks1), Str1 = no
    ;   Chunks1 = Chunks0, Str1 = Str0
    ),
    once(static_leaf(Loc, Leaf, s(Env, Chunks1, End), S0)),
    (   Off < End, ( functor(Leaf, val, 3) ; functor(Leaf, expr, 3) ),
        S0 = s(Env1, Chunks2, End1), get_assoc(Off, Chunks2, chunk(_, N, _)), N > 1
    ->  % It overrides the split bytes of a wider table element.
        O1 is Off + 1, Hi is Off + N,
        drop_chunks(O1, Hi, Chunks2, Chunks3),
        S = s(Env1, Chunks3, End1)
    ;   S = S0
    ),
    ( functor(Leaf, vals, 3) -> Str = yes ; Str = Str1 ).

% split_strs(+Chunks0, -Chunks): Chunks is Chunks0 with each string
% chunk split into a chunk per byte. Nothing after a string's bytes
% overrides them before they are split, so they replace only older
% chunks.
split_strs(Chunks0, Chunks) :-
    assoc_to_values(Chunks0, Cs),
    foldl(split_str, Cs, Chunks0, Chunks).

split_str(chunk(Off, _, item(b, str(Cs))), Chunks0, Chunks) :- !,
    foldl(str_byte_chunk, Cs, Off-Chunks0, _-Chunks).
split_str(_, Chunks, Chunks).

str_byte_chunk(C, Off-Chunks0, Off1-Chunks) :-
    char_code(C, N), Off1 is Off + 1,
    put_assoc(Off, Chunks0, chunk(Off, 1, item(b, const(N))), Chunks).

% drop_chunks(+Lo, +Hi, +Chunks0, -Chunks): Chunks is Chunks0 without
% the chunks that start in [Lo, Hi): looked up one offset at a time in
% a short range, else by scanning the offsets that are there.
drop_chunks(Lo, Hi, Chunks0, Chunks) :-
    (   Hi - Lo =< 64
    ->  Top is Hi - 1, numlist(Lo, Top, Offs)
    ;   assoc_to_keys(Chunks0, Keys),
        include(within(Lo, Hi), Keys, Offs)
    ),
    foldl(drop_chunk, Offs, Chunks0, Chunks).

within(Lo, Hi, Off) :- Off >= Lo, Off < Hi.

drop_chunk(Off, Chunks0, Chunks) :-
    (   del_assoc(Off, Chunks0, _, Chunks1) -> Chunks = Chunks1 ; Chunks = Chunks0 ).

% put_chunk(+Chunk, +Chunks0, -Chunks): Chunks maps Chunk's offset to
% Chunk, replacing any earlier one there.
put_chunk(chunk(Off, N, Item), Chunks0, Chunks) :-
    put_assoc(Off, Chunks0, chunk(Off, N, Item), Chunks).

/* static_leaf(+Loc, +Leaf, +S0, -S): S = s(Env, Chunks, End) adds the
   chunk of Leaf to the Chunks of S0, by offset; End is where the chunks
   end so far. A zero leaf drops the chunks it covers, which only a
   designator that goes back can have made. */
static_leaf(_, zero(Off, Type), s(Env, Chunks0, End), s(Env, Chunks, End)) :-
    (   Off >= End
    ->  Chunks = Chunks0
    ;   type_size_align(Type, Env, Size, _),
        Hi is Off + Size,
        drop_chunks(Off, Hi, Chunks0, Chunks)
    ).
static_leaf(_, vals(_, _, []), S, S) :- !.
static_leaf(_, vals(Off, Type, Vs), s(Env, Chunks0, End0),
            s(Env, Chunks, End)) :-
    int_info(Type, Size, _),
    phrase(vals_chars(Vs, Type, Size), Cs),
    length(Cs, N),
    Chunk = chunk(Off, N, item(b, str(Cs))),
    put_chunk(Chunk, Chunks0, Chunks),
    chunk_end(Chunk, End0, End).
static_leaf(_, val(Off, Type, V), s(Env, Chunks0, End0),
            s(Env, Chunks, End)) :-
    int_chunk(Off, Type, V, Chunk),
    put_chunk(Chunk, Chunks0, Chunks),
    chunk_end(Chunk, End0, End).
static_leaf(Loc, expr(Off, Type, Expr), s(Env0, Chunks0, End0),
            s(Env, Chunks, End)) :-
    expr_chunk(Type, Off, Expr, Loc, Env0, Env, Chunk),
    put_chunk(Chunk, Chunks0, Chunks),
    chunk_end(Chunk, End0, End).

static_leaf(Loc, bits(Off, Type, Pos, W, Expr), s(Env, Chunks0, End0),
            s(Env, Chunks, End)) :-
    (   catch(constant_value(Expr, Env, V0, From), not_constant, fail),
        const_convert(V0, From, Type, V), integer(V)
    ->  true
    ;   sema_error(Loc, 'initializer is not a constant', [])
    ),
    Start is 8 * Off + Pos,
    First is Start // 8, Last is (Start + W - 1) // 8,
    numlist(First, Last, Bytes),
    foldl(bitfield_byte(Start, W, V), Bytes, Chunks0, Chunks),
    End is max(End0, Last + 1).

% bitfield_byte(+Start, +W, +V, +Byte, +Chunks0, -Chunks): Chunks maps
% the byte at offset Byte to its bits of the W-bit field V, starting at
% bit Start, merged into the bits an earlier bit-field put there.
bitfield_byte(Start, W, V, Byte, Chunks0, Chunks) :-
    (   get_assoc(Byte, Chunks0, chunk(_, N, Item))
    ->  ( N =:= 1, Item = item(b, const(Old)) -> true ; Old = 0 )
    ;   Old = 0
    ),
    Shift is Start - 8 * Byte,
    Mask is (((1 << W) - 1) << (Shift + 64)) >> 64 /\ 255,
    Bits is ((V /\ ((1 << W) - 1)) << (Shift + 64)) >> 64 /\ 255,
    New is (Old /\ \Mask /\ 255) \/ Bits,
    put_chunk(chunk(Byte, 1, item(b, const(New))), Chunks0, Chunks).

% vals_chars(+Vs, +Type, +Size)//: the bytes of the elements Vs of
% integer Type and Size, little-endian, as characters.
vals_chars([], _, _) --> [].
vals_chars([V|Vs], Type, Size) -->
    { convert_int(V, Type, U) },
    le_chars(Size, U),
    vals_chars(Vs, Type, Size).

le_chars(0, _) --> !.
le_chars(K, U) -->
    { N is U /\ 255, char_code(C, N), U1 is U >> 8, K1 is K - 1 },
    [C],
    le_chars(K1, U1).

chunk_end(chunk(Off, N, _), End0, End) :- End is max(End0, Off + N).

% expr_chunk(+Type, +Off, +Expr, +Loc, +Env0, -Env, -Chunk): Chunk holds
% the constant value of Expr, of scalar Type, at Off.
expr_chunk(Type, Off, Expr, Loc, Env, Env, Chunk) :-
    arithmetic_type(Type),
    !,
    (   catch(constant_value(Expr, Env, V0, From), not_constant, fail),
        const_convert(V0, From, Type, V), integer(V)
    ->  true
    ;   sema_error(Loc, 'initializer is not a constant', [])
    ),
    ( float_type(Type)
    -> type_class(Type, K), width_bytes(K, N),
       Chunk = chunk(Off, N, item(K, const(V)))
    ; int_chunk(Off, Type, V, Chunk)
    ).
expr_chunk(ptr(_), Off, Expr, Loc, Env0, Env, Chunk) :- !,
    (   elaborate(Expr, Env0, Loc, X) -> value(X, XV)
    ;   sema_error(Loc, 'initializer is not an address constant', [])
    ),
    address_constant(XV, Loc, Env0, Env, R),
    (   Off mod 8 =\= 0, ( R = sym(_, _) ; R = int(N0), N0 =\= 0 )  % a packed member; null is fine
    ->  sema_error(Loc, 'Fil-C cannot initialize this object: a pointer in its initializer is not word-aligned', [])
    ;   R = sym(Sym, SymOff)
    ->  Chunk = chunk(Off, 8, item(p, sym(Sym, SymOff)))
    ;   R = int(N)
    ->  Chunk = chunk(Off, 8, item(l, const(N)))
    ;   Chunk = chunk(Off, 8, item(l, const(0)))
    ).
expr_chunk(Type, _, _, Loc, _, _, _) :-
    sema_error(Loc, 'cannot statically initialize a ~w', [Type]).

%! address_constant(+XV, +Loc, +Env0, -Env, -R) is det.
%
%  The value tree XV is an address constant (C11 6.6p9), R =
%  sym(Symbol, Offset), or a null pointer, R = null, or an integer
%  constant cast to a pointer, R = int(Address). It is the address of a
%  static object or a function, perhaps cast, plus or minus an integer
%  constant; string literals and compound literals become data of their
%  own (Env). An address built from an integer constant, as
%  &((T *)0)->m (constant_address/3), is int(Address) or null too: an
%  address with no capability, as clang gives it. Anything else is an
%  error. Static initializers use it.
address_constant(XV, _, Env, Env, R) :-
    constant_address(XV, Env, A),
    !,
    U is A mod (1 << 64),
    ( U =:= 0 -> R = null ; R = int(U) ).
address_constant(val(_, decay(X)), Loc, Env0, Env, R) :- !,
    place_constant(X, Loc, Env0, Env, R).
address_constant(val(_, addr(X)), Loc, Env0, Env, R) :- !,
    place_constant(X, Loc, Env0, Env, R).
address_constant(val(_, cast(TypeName, XV)), Loc, Env0, Env, R) :- !,
    type_name(TypeName, Type, Env0, Loc),
    (   Type = ptr(_), lowered(XV, T), int_type(T), folded(XV, Env0, N), integer(N)
    ->  % 6.6p9: an integer constant cast to a pointer type is an address
        % constant, here an address with no capability, as in clang.
        Env = Env0, U is N mod (1 << 64), ( U =:= 0 -> R = null ; R = int(U) )
    ;   Type = ptr(_) -> address_constant(XV, Loc, Env0, Env, R)
    ;   % A pointer cast to a 64-bit integer, inside a cast back to a
        % pointer (the clause above), is the same address constant with
        % its capability, as filcc keeps it.
        int_type(Type), type_size_align(Type, Env0, 8, _),
        lowered(XV, ptr(_))
    ->  address_constant(XV, Loc, Env0, Env, R)
    ;   sema_error(Loc, 'initializer is not a constant', [])
    ).
address_constant(val(ptr(_), cond(XC, XA, XB)), Loc, Env0, Env, R) :-
    % c ? a : b with an integer constant c is the address constant its
    % chosen arm is, as clang accepts it (6.6p10; nettle's curve tables
    % pick a reduction function by USE_REDC ? f : g).
    lowered(XC, TC), int_type(TC), folded(XC, Env0, C), integer(C),
    !,
    (   C =\= 0 -> address_constant(XA, Loc, Env0, Env, R)
    ;   address_constant(XB, Loc, Env0, Env, R)
    ).
address_constant(val(ptr(_), bin(Op, XA, XB)), Loc, Env0, Env, R) :-
    memberchk(Op, [add, sub]),
    lowered(XA, TA), lowered(XB, TB),
    (   TA = ptr(Elem) -> XP = XA, XK = XB
    ;   TB = ptr(Elem), XP = XB, XK = XA
    ),
    folded(XK, Env0, K), integer(K),
    !,
    address_constant(XP, Loc, Env0, Env, R0),
    offset_const(Op, R0, Elem, K, Env, Loc, R).
address_constant(XV, Loc, Env, Env, null) :-
    (   lowered(XV, T), int_type(T), folded(XV, Env, 0) -> true
    ;   sema_error(Loc, 'initializer is not an address constant', [])
    ).

% offset_const(+Op, +R0, +Elem, +K, +Env, +Loc, -R): R is address
% constant R0 plus (add) or minus (sub) K elements of type Elem.
offset_const(Op, sym(Sym, Off0), Elem, K, Env, Loc, sym(Sym, Off)) :- !,
    catch(arith_size(Elem, Env, Size), bad(Why),
          sema_error(Loc, 'pointer arithmetic on ~w (~w)', [Elem, Why])),
    (   Op == add -> Off is Off0 + K * Size
    ;   Off is Off0 - K * Size
    ).
offset_const(_, _, _, _, _, Loc, _) :-
    sema_error(Loc, 'initializer is not an address constant', []).

% place_constant(+X, +Loc, +Env0, -Env, -R): typed tree X designates a
% static object or a function at R = sym(Symbol, Offset).
place_constant(obj(_, id(Name)), Loc, Env, Env, sym(Sym, 0)) :- !,
    (   lookup_ordinary(Env, Name, gvar(_, Sym, Storage, _))
    ->  (   Storage = thread_local(_)                       % 6.6p9
        ->  sema_error(Loc, 'the address of thread-local ~w is not a constant', [Name])
        ;   true
        )
    ;   sema_error(Loc, '~w is not a global', [Name])
    ).
place_constant(fun(_, id(Name)), _, Env, Env, sym(Sym, 0)) :-
    lookup_ordinary(Env, Name, fn(_, Sym, _)), !.
place_constant(obj(_, str(Bytes)), _, Env0, Env, sym(Sym, 0)) :- !,
    new_literal(Bytes, Sym, Env0, Env).
place_constant(obj(_, predefined(_)), _, Env0, Env, sym(Sym, 0)) :-   % 6.4.2.2p1
    % __func__ is a static array, so its address is a constant in the
    % initializer of a block-scope static (ell's L_DEBUG_SYMBOL).
    lookup_ordinary(Env0, enclosing(function), Func), !,
    func_literal(Func, Sym, Env0, Env).
place_constant(obj(_, predefined(Name)), Loc, _, _, _) :- !,
    sema_error(Loc, '~w outside a function', [Name]).
place_constant(obj(_, wstr(WideType, Values)), _, Env0, Env, sym(Sym, 0)) :- !,
    new_literal(w(WideType, Values), Sym, Env0, Env).
place_constant(obj(_, complit(TypeName, Init)), Loc, Env0, Env, sym(Sym, 0)) :- !,
    type_name(TypeName, Type0, Env0, Loc),
    new_complit(TypeName, Type0, Init, Loc, Sym, Env0, Env).
place_constant(obj(_, deref(XV)), Loc, Env0, Env, R) :- !,
    address_constant(XV, Loc, Env0, Env, R0),
    (   R0 = sym(_, _) -> R = R0
    ;   sema_error(Loc, 'initializer is not an address constant', [])
    ).
place_constant(obj(_, member(obj(T, F), Field)), Loc, Env0, Env, sym(Sym, Off)) :- !,
    place_constant(obj(T, F), Loc, Env0, Env, sym(Sym, Off0)),
    unqualified(T, SUType),
    member_off(SUType, Field, Env, Loc, _, MemberOff),
    Off is Off0 + MemberOff.
place_constant(_, Loc, _, _, _) :-
    sema_error(Loc, 'initializer is not an address constant', []).

% member_off(+SUType, +Field, +Env, +Loc, -Type, -Off): member Field of
% struct or union SUType has Type and offset Off.
member_off(SUType, Field, Env, Loc, Type, Off) :-
    (   ( SUType = struct(_) ; SUType = union(_) ),
        member_type_offset(SUType, Field, Env, Type, Off)
    ->  true
    ;   sema_error(Loc, 'no member named ~w', [Field])
    ).

% runtime_offset(+Path, +Type, +Env, +Ctx, +V0, -V)//: V is V0 plus the
% offset of offsetof's member Path in Type, its indexes evaluated.
runtime_offset([], _, _, _, V, V) --> [].
runtime_offset([field(F)|Path], T, Env, Ctx, V0, V) -->
    { ctx_loc(Ctx, Loc),
      (   member_type_offset(T, F, Env, FT, Off) -> true
      ;   sema_error(Loc, 'bad offsetof', [])
      ) },
    let(l, add, [V0, const(Off)], V1),
    runtime_offset(Path, FT, Env, Ctx, V1, V).
runtime_offset([index(X)|Path], T, Env, Ctx, V0, V) -->
    { ctx_loc(Ctx, Loc),
      (   T = array(ET, _), catch(type_size_align(ET, Env, Size, _), bad(_), fail) -> true
      ;   sema_error(Loc, 'bad offsetof', [])
      ) },
    rval(X, Ctx, XV),
    assign_convert(X, XV, long, Loc, v(I, _)),
    let(l, mul, [I, const(Size)], D),
    let(l, add, [V0, D], V1),
    runtime_offset(Path, ET, Env, Ctx, V1, V).
