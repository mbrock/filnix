/*  The playground's page: what nanofil makes of one C file, as an
    <article> drawn with dterm.

    play_html(+File, +Opt, -Html): Html (a string) holds one <section>
    per view, by id: stages (their times), failure (the stage that
    failed and why), c (the C syntax terms of File's own items), ir (the
    IR terms), data (each data object's bytes), symbols (what the module
    defines and imports), irtext (the IR as text, src/ir_text.pl) and
    asm (the Fil-C amd64 assembly as terms beside the AT&T line each
    prints as).

    Terms are drawn by dterm.pl's term//4 (web/dterm.pl), without source
    positions: IR and assembly terms have no source text and no comments,
    so only dterm's term layer is used. SWI-Prolog only, like dterm; load
    dterm.pl and this file before src/swi/compat.pl, which would make
    their string literals character lists.

    After a compile the page asks about it (worker.js's ask messages),
    and the answers are dicts, which swipl-wasm hands to JavaScript as
    objects:

    play_outline(-Outline): one _{name, kind, from, to, ir} per name the
    file defines at top level, in order, where kind is function, object
    or type, from..to the lines it spans (to runs up to the next item)
    and ir whether the IR has an item of that name (true or false, which
    reach JavaScript as strings).

    play_lines(-Counts): one _{line, n} per unambiguous source line of
    the checked IR, using sidecar site origins (or legacy loc/2), n the
    number of instructions, phis and jumps included.

    play_symbol(+Name, -Info): what the last compile knows of Name: its
    kind, signature, linkage and defining line, and its IR head drawn as
    HTML. Fails for a name it does not know.
*/
:- module(play_view, [play_html/3, play_ir_text/1, play_outline/1, play_lines/1, play_symbol/2, ir_module//3]).
:- set_prolog_flag(double_quotes, codes).

:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(assoc)).
:- use_module(library(readutil)).

play_html(File, Opt, Html) :-
    play:play(File, Opt, Stages),
    remember(File, Stages),
    phrase(article(File, Stages), Cs),
    string_codes(Html, Cs).

%% The last compile, and questions about it.

remember(File, Stages) :-
    (   memberchk(term(syntax, All), Stages) -> play_items(File, All, Items) ; Items = [] ),
    (   memberchk(term(ir, M), Stages) -> true ; M = module([]) ),
    (   memberchk(text(ir, IRCs), Stages) -> string_chars(IRText, IRCs) ; IRText = "" ),
    nb_setval(play_last, last(File, Items, M)),
    nb_setval(play_last_ir, IRText).

play_ir_text(IRText) :-
    (   nb_current(play_last_ir, IRText) -> true ; IRText = "" ).

last_compile(Items, M) :- last_compile(_, Items, M).
last_compile(File, Items, M) :-
    (   nb_current(play_last, last(File, Items, M)) -> true ; File = none, Items = [], M = module([]) ).

play_lines(Counts) :-
    last_compile(File, _, module(IR)),
    findall(L, ( member(func(Name, _, _, _, Bs), IR), function_records(IR, Name, Records),
                 member(B, Bs), block_rows(File, Records, B, Rows),
                 member(_-L, Rows), integer(L) ), Ls),
    msort(Ls, Sorted),
    clumped_pairs(Sorted, Counts).

clumped_pairs([], []).
clumped_pairs([L|Ls], [_{line:L, n:N}|Cs]) :-
    take_same(L, Ls, 1, N, Rest),
    clumped_pairs(Rest, Cs).

take_same(L, [L|Ls], N0, N, Rest) :- !, N1 is N0 + 1, take_same(L, Ls, N1, N, Rest).
take_same(_, Ls, N, N, Ls).

play_outline(Outline) :-
    last_compile(Items, module(IR)),
    findall(N-K-From, ( member(I, Items), item_line(I, From), item_name(I, N, K) ), Ns),
    outline(Ns, IR, Outline).

outline([], _, []).
outline([N-K-From|Ns], IR, [_{name:N, kind:K, from:From, to:To, ir:InIR}|Os]) :-
    (   Ns = [_-_-Next|_], Next > From -> To is Next - 1
    ;   Ns = [_-_-From|_] -> To = From
    ;   To = 1000000
    ),
    (   member(I, IR), executable_item(I), arg(1, I, N) -> InIR = true ; InIR = false ),
    outline(Ns, IR, Os).

item_line(I, L) :- arg(1, I, _:L).

% The names an item declares, by what they are.
item_name(fundef(_, _, D, _), N, function) :- dcl_name(D, N).
item_name(decl(_, Specs, Inits), N, K) :-
    (   memberchk(storage(typedef), Specs) -> K = type
    ;   K = object
    ),
    member(Init, Inits),
    (   Init = init(D, _) -> true ; D = Init ),
    dcl_name(D, N).
item_name(decl(_, Specs, _), N, type) :-
    member(su(_, some(N), _, _), Specs).
item_name(decl(_, Specs, _), N, type) :-
    member(enum(some(N), _), Specs).

dcl_name(dcl(some(N), _, _), N).

play_symbol(Name, Info) :-
    last_compile(Items, module(IR)),
    (   member(I, Items), item_name(I, Name, K), item_line(I, L) -> Def = _{kind:K, line:L}
    ;   Def = _{}
    ),
    (   symbol(Name, IR, Info0) -> Info = Def.put(Info0)
    ;   get_dict(kind, Def, _), Info = Def
    ).

symbol(Name, IR, _{kind:function, sig:Sig, linkage:Ls, blocks:NB, insts:NI, html:H}) :-
    member(func(Name, Linkage, Ret, Params, Blocks), IR), !,
    maplist([param(K, _), K]>>true, Params, Ks), sig(Ret, Ks, Sig0), string_codes(Sig, Sig0),
    linkage(Linkage, Ls),
    length(Blocks, NB),
    foldl([block(_, Ps, Is, _), A0, A]>>(length(Ps, P), exclude([loc(_, _)]>>true, Is, Is1), length(Is1, I), A is A0 + P + I + 1), Blocks, 0, NI),
    function_records(IR, Name, Records),
    value_view(Records, func(Name, Linkage, Ret, Params, Blocks), View),
    named_terms(func(Name, Linkage, Ret, Params, '$VAR'('Blocks')), View, Head),
    html(dterm:compound_(Head, _, ctx(play, head)), H).
symbol(Name, IR, _{kind:object, size:Size, linkage:Ls, html:H}) :-
    member(data(Name, Linkage, Align, Items), IR), !,
    foldl(data_rows, Items, 0-[], Size-_),
    linkage(Linkage, Ls),
    html(dterm:compound_(data(Name, Linkage, Align, '$VAR'('Items')), _, ctx(play, head)), H).
symbol(Name, IR, _{kind:import, sig:Sig, calls:N}) :-
    include(executable_item, IR, Executable),
    sub_term(call(Res, global(Name), Args), Executable), !,
    ( Res = result(_, R) -> true ; R = Res ),
    maplist([arg(K, _), K]>>true, Args, Ks), sig(R, Ks, Sig0), string_codes(Sig, Sig0),
    aggregate_all(count, sub_term(call(_, global(Name), _), Executable), N).

linkage(ro(L), S) :- !, format(string(S), "~w, read-only", [L]).
linkage(L, S) :- format(string(S), "~w", [L]).

html(G, S) :- phrase(G, Cs), string_codes(S, Cs).

% dterm's el//3 calls its body in module dterm, so the elements are
% built here; only escaping and terms come from dterm.
el(T, C, B) --> el(T, C, [], B).
el(T, C, As, B) -->
    "<", dterm:raw(T),
    (   { C == none } -> [] ; " class=\"", dterm:raw(C), "\"" ),
    attrs(As), ">", B, "</", dterm:raw(T), ">".

attrs([]) --> [].
attrs([K=V|As]) --> " ", dterm:raw(K), "=\"", esc(V), "\"", attrs(As).

seq([], _) --> [].
seq([X|Xs], G) --> call(G, X), seq(Xs, G).

% nanofil's text is character lists; dterm escapes codes.
esc([C|Cs]) --> { atom(C) }, !, { atom_chars(A, [C|Cs]) }, dterm:esc(A).
esc(X) --> dterm:esc(X).
term(T) --> dterm:term(T, _, 999, ctx(play, data)).

article(File, Stages) -->
    el(article, "dterm play", (
        stages_(Stages),
        pipeline_(Stages),
        failure_(Stages),
        (   { memberchk(term(syntax, All), Stages) }
        ->  { play_items(File, All, Items) },
            section_(c, seq(Items, item_))
        ;   []
        ),
        (   { memberchk(term(lowered, M0), Stages) }
        ->  ir_(lowered, File, M0)
        ;   []
        ),
        { optimization_steps(Stages, Steps) },
        seq(Steps, optimization_ir_(File, Stages)),
        (   { memberchk(term(ir, M), Stages) }
        ->  ir_(ir, File, M), data_(M), symbols_(M)
        ;   []
        ),
        (   { memberchk(term(checks, R), Stages) }
        ->  ir_(checks, File, R)
        ;   []
        ),
        (   { memberchk(text(ir, IR), Stages) }
        ->  section_(irtext, el(pre, "text", esc(IR)))
        ;   []
        ),
        (   { memberchk(term(asm, Lines), Stages) } -> asm_(Lines) ; [] )
    )).

% The page moves each section into its own place: stages under the
% Compile button, the pipeline into the tab bar, c, lowered, each
% optimization, ir, irtext and asm into tabs, data and symbols beside.
section_(Id, Body) --> el(section, none, [id=Id], Body).

optimization_ir_(File, Stages, _-Slot-_) -->
    (   { memberchk(term(Slot, M), Stages) } -> ir_(Slot, File, M) ; [] ).

%% Stages

stages_(Stages) -->
    { include([S]>>(S = stage(_, _, _)), Stages, Ss),
      foldl([stage(_, T, _), A0, A]>>(A is A0 + T), Ss, 0, Total) },
    section_(stages,
        el(table, "stages", (
            seq(Ss, stage_row),
            el(tr, "total", ( el(td, none, []), el(td, "time", ms(Total)) ))
        ))).

stage_row(stage(Name, T, R)) -->
    { R = ok -> Class = ok ; Class = bad },
    el(tr, Class, (
        el(td, "name", esc(Name)),
        el(td, "time", ms(T))
    )).

ms(T) --> { format(codes(Cs), "~0f ms", [T * 1000]) }, esc(Cs).

% The stage that failed, and why.
failure_(Stages) -->
    (   { member(stage(Name, _, R), Stages), R \== ok, R \== skipped }
    ->  section_(failure, (
            el(span, "name", esc(Name)),
            el(pre, "why", why(R))
        ))
    ;   []
    ).

why(error(E)) --> !,
    { (   E = nanofil_error(Msg) -> true
      ;   message_to_codes(E, Msg)
      ) },
    esc(Msg).
why(R) --> esc(R).

message_to_codes(E, Cs) :-
    catch(( message_to_codes_(E, Cs) ), _, format(codes(Cs), "~q", [E])).
message_to_codes_(E, Cs) :-
    '$messages':translate_message(E, Lines, []),
    with_output_to(codes(Cs), print_message_lines(current_output, '', Lines)).

%% C syntax: the items of the input file, not of its headers.

play_items(File, Items0, Items) :-
    include(item_in(File), Items0, Items).

item_in(File, Item) :-
    compound(Item), arg(1, Item, F:_), F == File.

% String literals are code lists in the syntax tree; draw them as strings.
% Each carries its line (data-line), for the page to link it to the source.
item_(Item0) -->
    { strings(Item0, Item), item_line(Item0, L), format(codes(Ls), "~d", [L]) },
    el(div, "clause item", ['data-line'=Ls], term(Item)).

strings(T0, T) :- var(T0), !, T = T0.
strings(str(Cs), str(S)) :- is_list(Cs), Cs \== [], maplist(integer, Cs), !, string_codes(S, Cs).
strings(T0, T) :- compound(T0), !, T0 =.. [F|As0], maplist(strings, As0, As), T =.. [F|As].
strings(T, T).

%% IR terms: a function is its head over its blocks, a block its label
%% over one instruction per row; a data object its head over its items.
%% Each folds away under its head.

ir_(Slot, File, M) --> section_(Slot, ir_module(Slot, File, M)).

% Shared by the playground and workbench. Context is not an executable
% item: neither drawing nor symbol/import discovery traverses its terms.
ir_module(Slot, File, module(Items)) -->
    { include(executable_item, Items, Executable), source_lines(File, Lines) },
    legend_,
    seq(Executable, ir_item(Slot, File, Items, Lines)).

executable_item(func(_, _, _, _, _)).
executable_item(data(_, _, _, _)).

function_records(Items, Name, Records) :-
    ( memberchk(context(Name, Records0), Items) -> Records = Records0 ; Records = [] ).

source_lines(File, Lines) :-
    (   atom(File), File \== none,
        catch(read_file_to_string(File, Text, [encoding(utf8)]), _, fail)
    ->  split_string(Text, "\n", "\r", Lines)
    ;   Lines = []
    ).

%% The pipeline: each pass's output is a tab, and between them the pass
%% that made it, with its time. Stage names are play.pl's.

pipeline_(Stages) -->
    { optimization_steps(Stages, Optimizations),
      (   memberchk(stage(checks, _, _), Stages)
      ->  Reuse = [checks-checks-"checks shared"]
      ;   Reuse = []
      ),
      append([parse-c-"C syntax", lower-lowered-"IR"|Optimizations],
             [pizlonate-ir-"checked IR"|Reuse], Steps0),
      append(Steps0, [backend-asm-"assembly"], Steps) },
    section_(pipeline, ( seq(Steps, step_(Stages)),
                         el(button, "as-text", ['data-tab'=irtext, title="the checked IR as the text nanofil print reads"], "text") )).

optimization_steps(Stages, Steps) :-
    findall(P-P-Label, ( member(stage(P, _, _), Stages), optimization_output(P, Label) ), Steps).

optimization_output(promote, "promoted IR").
optimization_output(copy, "copies folded").
optimization_output(simplify, "simplified").
optimization_output(local_storage, "local storage").

step_(Stages, Stage-Slot-Label) -->
    { (   memberchk(stage(Stage, T, R), Stages)
      ->  ( R == ok -> C = "pass" ; C = "pass bad" ),
          format(codes(Time), "~0f ms", [T * 1000])
      ;   C = "pass none", Time = ""
      ),
      pass_name(Stage, Name, Title) },
    el(span, C, [title=Title], ( el(span, "arrow", "→"), el(span, "pname", esc(Name)), el(span, "ptime", esc(Time)) )),
    el(button, none, ['data-tab'=Slot], esc(Label)).

pass_name(parse, "parse", "preprocess, lex and parse the C file").
pass_name(lower, "lower", "lower the typed C syntax to IR").
pass_name(promote, "promote", "promote_module/2: replace eligible memory slots with SSA temporaries").
pass_name(copy, "copy", "copy_module/2: substitute copies and simplify trivial phis").
pass_name(simplify, "simplify", "simplify_module/2: fold constants and identities, share pure values, rebase neighbouring addresses, drop dead code and blocks (docs/perf.md item 8)").
pass_name(local_storage, "local_storage", "local_storage_module/2: put eligible remaining objects in exact-sized local storage").
pass_name(pizlonate, "pizlonate", "make Fil-C's checks explicit: a check before every load and store, a pollcheck on every loop").
pass_name(checks, "checks", "checks_module/3 as -O runs it (combined): forward reuse, renewal and half checks, each accepted by its refines check, then valid_module/1 (docs/forward.md, docs/half.md)").
pass_name(backend, "amd64", "compile the checked IR to x86-64 in the Fil-C ABI").


%% Reading the IR: what each word means, for someone who has not read
%% ir.pl. The legend over the IR lists them, by role; play.js gives each
%% word in the IR its entry's colour and hover text, and hides the
%% entries this module does not use.
%
% gloss(Role, Key, Shape, Text): Key is Name/Arity for a compound or a
% jump atom, else Kind:Atom for an atom whose meaning depends on where
% it stands (slot/2). Shape is how the legend writes it.

gloss(class, class:w, "w", "32-bit integer (word)").
gloss(class, class:l, "l", "64-bit integer (long)").
gloss(class, class:p, "p", "pointer: an address with its Fil-C capability, the bounds it may touch").
gloss(class, class:s, "s", "32-bit float (single)").
gloss(class, class:d, "d", "64-bit float (double)").
gloss(class, class:a, "a", "proven address: a pointer a check has cleared, for one access").
gloss(class, class:b, "b", "8 bits (byte), a width of memory").
gloss(class, class:h, "h", "16 bits (halfword), a width of memory").
gloss(class, class:void, "void", "no value").

gloss(value, tmp/1, "name₀ / %tmp", "an SSA value, assigned once; the subscript counts definitions of this source name, including removed ones. &name is its address, part·name an ABI piece; a superscript distinguishes shadowed bindings. Hover for raw identity and types").
gloss(value, const/1, "const(N)", "a constant; for a float, its IEEE bit pattern").
gloss(value, global/1, "global(Symbol)", "the address of a function or data object").

gloss(inst, let/4, "let(Tmp, Class, Op, Args)", "Tmp, of Class, is Op applied to Args").
gloss(inst, phi/3, "phi(Tmp, Class, [From-Value, …])", "Tmp is the Value for the block control came from").
gloss(inst, call/3, "call(Result, Callee, [Arg, …])", "call a function").
gloss(inst, result/2, "result(Tmp, Class)", "where a call puts its return value").
gloss(inst, arg/2, "arg(Class, Value)", "one argument of a call").
gloss(inst, param/2, "param(Class, Tmp)", "a parameter of the function").
gloss(inst, tuple/1, "tuple([…])", "two words returned together (a small struct)").

gloss(op, op:add, "add", "+").
gloss(op, op:sub, "sub", "−").
gloss(op, op:mul, "mul", "×").
gloss(op, op:div, "div", "÷, signed").
gloss(op, op:udiv, "udiv", "÷, unsigned").
gloss(op, op:rem, "rem", "remainder, signed").
gloss(op, op:urem, "urem", "remainder, unsigned").
gloss(op, op:and, "and", "bitwise and").
gloss(op, op:or, "or", "bitwise or").
gloss(op, op:xor, "xor", "bitwise exclusive or").
gloss(op, op:shl, "shl", "shift left").
gloss(op, op:shr, "shr", "shift right, filling with zeros (unsigned)").
gloss(op, op:sar, "sar", "shift right, keeping the sign (signed)").
gloss(op, op:neg, "neg", "negate").
gloss(op, op:copy, "copy", "the value itself; of a global, a pointer to it").
gloss(op, op:select, "select", "the second value if the first, a w, is not 0, else the third").
gloss(op, cmp/2, "cmp(Cond, Class)", "compare two Class values: 1 if Cond holds, else 0").
gloss(op, ext/1, "ext(Type)", "widen a Type value to the result's class").
gloss(op, op:truncd, "truncd", "double to single").
gloss(op, op:sqrt, "sqrt", "the square root, rounded to nearest").
gloss(op, op:stosi, "stosi", "single to signed integer").
gloss(op, op:stoui, "stoui", "single to unsigned integer").
gloss(op, op:dtosi, "dtosi", "double to signed integer").
gloss(op, op:dtoui, "dtoui", "double to unsigned integer").
gloss(op, op:swtof, "swtof", "signed 32-bit integer to float").
gloss(op, op:uwtof, "uwtof", "unsigned 32-bit integer to float").
gloss(op, op:sltof, "sltof", "signed 64-bit integer to float").
gloss(op, op:ultof, "ultof", "unsigned 64-bit integer to float").
gloss(op, op:cast, "cast", "the same bits as the other class (w and s, l and d)").
gloss(op, op:ptoi, "ptoi", "pointer to integer: the address, without its capability").
gloss(op, op:itop, "itop", "integer to pointer, with no capability").
gloss(op, op:va_args, "va_args", "a cursor into the variadic arguments").
gloss(op, op:va_arg, "va_arg", "the next variadic argument, moving the cursor").
gloss(op, setjmp/1, "setjmp(Kind)", "save the context to return to; 0 now, nonzero on longjmp").

gloss(memory, load/1, "load(Type)", "read memory; Fil-C checks the pointer first").
gloss(memory, store/3, "store(Width, Value, Pointer)", "write memory; Fil-C checks the pointer first").
gloss(memory, alloc/1, "alloc(Align)", "a new object for a local variable, as many bytes as its argument, aligned to Align").

gloss(check, check/4, "check(Lo, Hi, Rights, Align)", "stop the program unless the pointer may read or write bytes Lo to Hi past it, aligned; the result is the proven address").
gloss(check, raw_load/2, "raw_load(Type, Offset)", "read at a proven address plus Offset, with no check of its own").
gloss(check, raw_store/4, "raw_store(Width, Offset, Value, Proven)", "write at a proven address plus Offset, with no check of its own").
gloss(check, poll/1, "poll(Label)", "a safepoint on the way to Label: the collector and signal handlers may run").

gloss(control, goto/1, "goto(Label)", "continue at block Label").
gloss(control, branch/3, "branch(Value, Then, Else)", "go to Then if Value is nonzero, else to Else").
gloss(control, ret/1, "ret(Value)", "return Value").
gloss(control, ret/0, "ret", "return").
gloss(control, rets/1, "rets([V1, V2])", "return two words").
gloss(control, unreachable/0, "unreachable", "control never gets here; if it does, the program stops").

gloss(data, func/5, "func(Name, Linkage, Returns, Params, Blocks)", "a function: blocks of instructions, the first one entered").
gloss(data, data/4, "data(Name, Linkage, Align, Items)", "a data object").
gloss(data, item/2, "item(Width, Value)", "Width bytes of a data object").
gloss(data, str/1, "str(Text)", "bytes, one per character").
gloss(data, sym/2, "sym(Symbol, Offset)", "the address of Symbol, plus Offset").
gloss(data, zero/1, "zero(N)", "N zero bytes").
gloss(data, linkage:export, "export", "other files may use it").
gloss(data, linkage:local, "local", "only this file uses it").
gloss(data, ro/1, "ro(Linkage)", "read-only data").

gloss(cond, cond:eq, "eq", "=").
gloss(cond, cond:ne, "ne", "≠").
gloss(cond, cond:slt, "slt", "<, signed").
gloss(cond, cond:sle, "sle", "≤, signed").
gloss(cond, cond:sgt, "sgt", ">, signed").
gloss(cond, cond:sge, "sge", "≥, signed").
gloss(cond, cond:ult, "ult", "<, unsigned").
gloss(cond, cond:ule, "ule", "≤, unsigned").
gloss(cond, cond:ugt, "ugt", ">, unsigned").
gloss(cond, cond:uge, "uge", "≥, unsigned").
gloss(cond, cond:lt, "lt", "<").
gloss(cond, cond:le, "le", "≤").
gloss(cond, cond:gt, "gt", ">").
gloss(cond, cond:ge, "ge", "≥").
gloss(cond, cond:o, "o", "ordered: neither is NaN").
gloss(cond, cond:uo, "uo", "unordered: one is NaN").

gloss(type, type:sb, "sb", "signed byte").
gloss(type, type:ub, "ub", "unsigned byte").
gloss(type, type:sh, "sh", "signed 16 bits").
gloss(type, type:uh, "uh", "unsigned 16 bits").
gloss(type, type:sw, "sw", "signed 32 bits").
gloss(type, type:uw, "uw", "unsigned 32 bits").

% slot(Word, Slots): argument I of Word is an atom of kind Kind, for each
% I-Kind in Slots. A load or ext type may also be a class.
slot(func/5, [2-linkage, 3-class]).
slot(data/4, [2-linkage]).
slot(ro/1, [1-linkage]).
slot(let/4, [2-class, 3-op]).
slot(phi/3, [2-class]).
slot(result/2, [2-class]).
slot(arg/2, [1-class]).
slot(param/2, [1-class]).
slot(call/3, [1-class]).
slot(cmp/2, [1-cond, 2-class]).
slot(ext/1, [1-type]).
slot(load/1, [1-type]).
slot(raw_load/2, [1-type]).
slot(store/3, [1-class]).
slot(raw_store/4, [1-class]).
slot(item/2, [1-class]).

role_title(class, "IR machine classes (not C types)").
role_title(value, "Values").
role_title(inst, "Instructions").
role_title(op, "Operations, in let").
role_title(memory, "Memory").
role_title(check, "Fil-C's safety").
role_title(control, "Jumps: how a block ends").
role_title(data, "Functions and data").
role_title(cond, "Conditions, in cmp").
role_title(type, "Narrow types, in load and ext").

legend_ -->
    el(details, "legend", (
        el(summary, none, ( "How to read the IR",
                            el(span, "hint", "hover a word for its meaning; a temporary, for its uses") )),
        el(div, "roles", seq_roles)
    )).

seq_roles -->
    { findall(R, role_title(R, _), Rs) },
    seq(Rs, role_).

role_(Role) -->
    { role_title(Role, Title), findall(K-S-T, gloss(Role, K, S, T), Es) },
    el(div, "role", ['data-role'=Role], (
        el(h3, none, esc(Title)),
        el(dl, none, seq(Es, entry_(Role)))
    )).

entry_(Role, Key-Shape-Text) -->
    { format(codes(K), "~w", [Key]),
      ( slot(Key, Slots) -> true ; Slots = [] ),
      findall(IK, ( member(I-Kind, Slots), format(atom(IK), "~w:~w", [I, Kind]) ), IKs),
      atomic_list_concat(IKs, ' ', S),
      format(codes(Tip), "~s: ~s", [Shape, Text]),
      format(codes(DtClass), "w-~w", [Role]) },
    el(div, "word", ['data-key'=K, 'data-role'=Role, 'data-slots'=S, 'data-tip'=Tip], (
        el(dt, DtClass, esc(Shape)),
        el(dd, none, esc(Text))
    )).

ir_item(Slot, File, Items, Lines, func(Name, Linkage, Ret, Params, Blocks)) --> !,
    { function_records(Items, Name, Records),
      value_view(Records, func(Name, Linkage, Ret, Params, Blocks), View),
      named_terms(func(Name, Linkage, Ret, Params, '$VAR'('Blocks')), View, Head) },
    folding(Slot, "clause func", Name,
        dterm:compound_(Head, _, ctx(play, head)),
        seq(Blocks, block_(File, Records, View, Lines))).
ir_item(Slot, _, _, _, data(Name, Linkage, Align, Items0)) -->
    { text_runs(Items0, Items), length(Items, N), shown(N, Max) },
    folding(Slot, "clause data", Name,
        dterm:compound_(data(Name, Linkage, Align, '$VAR'('Items')), _, ctx(play, head)),
        ( seq_max(Items, Max, row), more(N, Max) )).

% Allocate serials from the complete value history, not just live defs.
% Passes append records; copy aliases reserve the OLD name, never rename
% their replacement. Counters are per source spelling/role. Binding ids
% stay separate, with a scope qualifier when a spelling is shadowed.
% A displaced value reserves its serial under history(Id), NOT OldTemp:
% executable allocators can legitimately reuse a removed temporary name.
value_view(Records, Function, View) :-
    findall(Raw-Hint, ( member(R, Records), history_value(R, Raw, Hint) ), History),
    empty_assoc(Empty),
    foldl(value_label(Records), History, labels(Empty, Empty), labels(Labels, _)),
    findall(Raw-K, ( sub_term(T, Function), value_class(T, Raw, K) ), Classes0),
    sort(Classes0, Classes), list_to_assoc(Classes, ClassMap),
    findall(Raw, sub_term(tmp(Raw), Function), Raws0), sort(Raws0, Raws),
    maplist(value_entry(Records, Labels, ClassMap), Raws, Entries),
    list_to_assoc(Entries, View).

history_value(value(Raw, Hint, _), Raw, Hint).
history_value(alias(Raw, _, Hint, _), Raw, Hint).
history_value(history(Id, _, Hint, _, _), history(Id), Hint).

value_label(Records, Raw-Hint, labels(V0, C0), labels(V, C)) :-
    (   get_assoc(Raw, V0, _) -> V = V0, C = C0
    ;   Hint = named(Id, Role), memberchk(binding(Id, Name, Type, _), Records)
    ->  Key = Name-Role,
        ( get_assoc(Key, C0, N) -> true ; N = 0 ), N1 is N + 1,
        put_assoc(Key, C0, N1, C),
        binding_scope(Records, Name, Id, Scope),
        put_assoc(Raw, V0, label(Name, N, Role, Scope, Id, Type), V)
    ;   V = V0, C = C0
    ).

binding_scope(Records, Name, Id, Scope) :-
    findall(B, member(binding(B, Name, _, _), Records), Bs0), list_to_set(Bs0, Bs),
    ( Bs = [_,_|_] -> once(nth1(Scope, Bs, Id)) ; Scope = none ).

value_class(param(K, tmp(Raw)), Raw, K).
value_class(let(tmp(Raw), K, _, _), Raw, K).
value_class(local_load(tmp(Raw), K, _, _, _), Raw, K).
value_class(flight(tmp(Raw), _, _, _), Raw, p).
value_class(phi(tmp(Raw), K, _), Raw, K).
value_class(result(tmp(Raw), K), Raw, K).

value_entry(Records, Labels, Classes, Raw, Raw-Value) :-
    (   get_assoc(Raw, Labels, label(Name, Serial, Role, Scope, Id, BindingType)) -> true
    ;   Name = Raw, Serial = none, Role = temporary, Scope = none, Id = none, BindingType = unknown
    ),
    ( get_assoc(Raw, Classes, Class) -> true ; Class = unknown ),
    value_origins(Records, Raw, Ids),
    origin_locations(Records, Ids, Locations),
    findall(D, ( member(O, Ids), memberchk(origin(O, _, D, _), Records) ), Descriptions),
    findall(T, member(typed(_, T, _), Descriptions), Types0), sort(Types0, Types),
    ( Types = [ExprType] -> true ; Types == [] -> ExprType = unknown ; ExprType = Types ),
    format(string(Tip), "tmp(~w) · IR class: ~w · ~w · binding: ~w\nC expression type: ~w · C binding type: ~w\nOrigins: ~w\n~w",
           [Raw, Class, Role, Id, ExprType, BindingType, Locations, Descriptions]),
    Value = '$IR_VALUE'(Raw, Name, Serial, Role, Scope, Id, Tip).

value_origins(Records, Raw, Ids) :-
    ( memberchk(value(Raw, _, Os), Records) -> Ids = Os
    ; memberchk(alias(Raw, _, _, Os), Records) -> Ids = Os
    ; Ids = [] ).

named_terms(tmp(Raw), View, T) :- !,
    ( get_assoc(Raw, View, T) -> true ; T = tmp(Raw) ).
named_terms(T0, View, T) :- compound(T0), !,
    T0 =.. [F|As0], maplist(named_terms_(View), As0, As), T =.. [F|As].
named_terms(T, _, T).
named_terms_(View, T0, T) :- named_terms(T0, View, T).

folding(Slot, Class, Name, Head, Goals) -->
    { format(codes(Id), "~w-~w", [Slot, Name]), atom_codes(Name, Ns) },
    el(details, Class, [id=Id, 'data-name'=Ns, open=""], (
        el(summary, "head", Head),
        el(div, "goals", Goals)
    )).

% A run of byte items that is text draws as the one item(b, str(S)) it
% means: "hello, world\n\0" rather than fourteen item(b, const(N)) rows.
text_runs([], []).
text_runs([item(b, const(C))|Is0], [item(b, str(S))|Is]) :-
    text_byte(C), Is0 = [item(b, const(D))|_], text_byte(D), !,
    take_text(Is0, Cs, Is1),
    string_codes(S, [C|Cs]),
    text_runs(Is1, Is).
text_runs([I|Is0], [I|Is]) :- text_runs(Is0, Is).

take_text([item(b, const(C))|Is0], [C|Cs], Is) :- text_byte(C), !, take_text(Is0, Cs, Is).
take_text(Is, [], Is).

text_byte(C) :- integer(C), ( between(32, 126, C) ; memberchk(C, [0, 9, 10, 13]) ), !.

% Sidecar indexes count every list entry, including legacy loc markers.
% A known site never falls back to a legacy line if its origins are
% ambiguous, missing, or in a header. Legacy loc-only IR still works.
block_rows(File, Records, block(Label, Phis, Insts, Jump), Rows) :-
    (   Insts = [loc(F, L)|_], F == File -> L0 = L ; L0 = none ),
    findall(P-LP, ( member(P, Phis), P = phi(tmp(Raw), _, _),
                    site_line(Records, phi(Raw), File, L0, LP) ), PRows),
    lined(Insts, File, Records, Label, 0, L0, IRows, LJ0),
    site_line(Records, jump(Label), File, LJ0, LJ),
    append(PRows, IRows, Rows0),
    append(Rows0, [Jump-LJ], Rows).

lined([], _, _, _, _, L, [], L).
lined([loc(F, L1)|Is], File, Records, Label, N, _, Rows, LJ) :- !,
    ( F == File -> L = L1 ; L = none ),
    N1 is N + 1, lined(Is, File, Records, Label, N1, L, Rows, LJ).
lined([I|Is], File, Records, Label, N, Legacy, [I-L|Rows], LJ) :-
    site_line(Records, inst(Label, N), File, Legacy, L), N1 is N + 1,
    lined(Is, File, Records, Label, N1, Legacy, Rows, LJ).

site_line(Records, Site, File, Legacy, Line) :-
    (   memberchk(site(Site, Ids), Records)
    ->  origin_locations(Records, Ids, Locations),
        ( Locations = [at(File, L)], integer(L), L > 0 -> Line = L ; Line = none )
    ;   Line = Legacy
    ).

% Resolve every origin in a merged set, not just its first member. An
% origin's own location wins over its enclosing statement/function's;
% generated origins without a location inherit parents. Unresolved ids
% and cycles conservatively prevent a claim of one line.
origin_locations(Records, Ids, Locations) :-
    origin_locations_(Ids, Records, [], Ls), sort(Ls, Locations).

origin_locations_([], _, _, []).
origin_locations_([Id|Ids], Records, Seen, Locations) :-
    (   memberchk(Id, Seen) -> Here = [unknown]
    ;   memberchk(origin(Id, Loc, _, Parents), Records)
    ->  ( Loc = at(_, _) -> Here = [Loc]
        ; Parents == [] -> Here = [unknown]
        ; origin_locations_(Parents, Records, [Id|Seen], Here) )
    ;   Here = [unknown]
    ),
    origin_locations_(Ids, Records, Seen, Rest), append(Here, Rest, Locations).

block_(File, Records, View, Lines, B) -->
    { B = block(Label, Phis, Insts, _), block_rows(File, Records, B, Rows),
      exclude([loc(_, _)]>>true, Insts, Code), length(Code, NI), length(Phis, NP), N is NI + NP + 1 },
    el(div, "block-ir", ['data-block'=Label], (
        el(div, "label", ( el(span, "f pat", esc(Label)), el(span, "neck", ":"),
                           el(span, "block-size", ( esc(N), " ops" )) )),
        el(div, "goals", lined_rows(Rows, View, Lines, none))
    )).

% One quiet source hint per run, not an AST alongside every operation.
% These are statement-line hints, not exact expression spans.
lined_rows([], _, _, _) --> [].
lined_rows([T-L|Rows], View, Lines, Prev) -->
    { goal_class(T, C), named_terms(T, View, Named),
      ( integer(L) -> Attrs = ['data-line'=L] ; Attrs = [] ) },
    (   { integer(L), L \== Prev }
    ->  el(div, "source-hint", ['data-line'=L, title="C context at the enclosing statement line; not an exact expression span"], (
            el(span, "source-line", ( "C · ", esc(L) )),
            (   { nth1(L, Lines, Text), split_string(Text, "", " \t\r", [S]) }
            ->  el(code, none, esc(S))
            ;   [] )
        ))
    ;   []
    ),
    el(div, C, Attrs, term(Named)),
    lined_rows(Rows, View, Lines, L).

row(T) --> { goal_class(T, C) }, el(div, C, term(T)).

% A row pizlonation wrote (a check, a raw access, a jump through a
% pollcheck) is marked.
goal_class(T, "goal pz") :- pizlonated(T), !.
goal_class(_, "goal").

pizlonated(let(_, _, check(_, _, _, _), _)).
pizlonated(let(_, _, raw_load(_, _), _)).
pizlonated(raw_store(_, _, _, _)).
pizlonated(J) :- sub_term(poll(_), J).

shown(N, Max) :- ( N > 80 -> Max = 64 ; Max = N ).

seq_max([], _, _) --> [].
seq_max([X|Xs], N, G) --> ( { N > 0 } -> call(G, X), { N1 is N - 1 }, seq_max(Xs, N1, G) ; [] ).

more(N, Max) -->
    (   { N > Max } -> { K is N - Max }, el(div, "more", ( "… ", esc(K), " more" )) ; [] ).

%% Data: each object's bytes, sixteen to a row, as hex and as text.
%% A pointer item is the symbol it points at; a long run of zeros is
%% one row.

data_(module(Items)) -->
    { include([I]>>(I = data(_, _, _, _)), Items, Ds) },
    (   { Ds == [] } -> [] ; section_(data, seq(Ds, data_object)) ).

data_object(data(Name, _, _, Items)) -->
    { foldl(data_rows, Items, 0-[], Size-Rows0), reverse(Rows0, Rows1),
      lines(Rows1, Rows), length(Rows, N), shown(N, Max) },
    el(details, "object", [open=""], (
        el(summary, none, (
            el(span, "name", esc(Name)),
            el(span, "size", ( esc(Size), " bytes" ))
        )),
        el(table, "hex", ( seq_max(Rows, Max, hex_row), more(N, Max) ))
    )).

% data_rows(+Item, +Off0-Rows0, -Off-Rows): Rows in reverse, each
% bytes(Off, Bytes) | zero(Off, N) | sym(Off, Name, Plus).
data_rows(item(W, sym(S, Plus)), O0-Rs, O-[sym(O0, S, Plus)|Rs]) :- !,
    width(W, K), O is O0 + K.
data_rows(zero(N), O0-Rs, O-[zero(O0, N)|Rs]) :- N > 64, !, O is O0 + N.
data_rows(Item, O0-Rs0, O-Rs) :-
    item_bytes(Item, Bs), length(Bs, K), O is O0 + K,
    (   Rs0 = [bytes(Start, Bs0)|Rs1]
    ->  append(Bs0, Bs, Bs1), Rs = [bytes(Start, Bs1)|Rs1]
    ;   Rs = [bytes(O0, Bs)|Rs0]
    ).

item_bytes(zero(N), Bs) :- length(Bs, N), maplist(=(0), Bs).
item_bytes(item(b, str(Cs)), Bs) :- maplist([C, B]>>(char_code(C, X), B is X /\ 255), Cs, Bs).
item_bytes(item(W, const(N)), Bs) :- width(W, K), le_bytes(K, N, Bs).

width(b, 1). width(h, 2). width(w, 4). width(s, 4). width(l, 8). width(d, 8). width(p, 8).

le_bytes(0, _, []) :- !.
le_bytes(K, N, [B|Bs]) :- B is N /\ 255, N1 is N >> 8, K1 is K - 1, le_bytes(K1, N1, Bs).

% Byte runs break into lines of sixteen.
lines([], []).
lines([bytes(O, Bs)|Rs0], Rs) :- !, chop(O, Bs, Rs, Rs1), lines(Rs0, Rs1).
lines([R|Rs0], [R|Rs]) :- lines(Rs0, Rs).

chop(_, [], Rs, Rs) :- !.
chop(O, Bs, [bytes(O, L)|Rs], Rs0) :-
    length(Bs, N),
    (   N > 16 -> length(L, 16), append(L, More, Bs) ; L = Bs, More = [] ),
    O1 is O + 16,
    chop(O1, More, Rs, Rs0).

hex_row(bytes(O, Bs)) -->
    { foldl([B, A0, A]>>(format(codes(H), "~|~`0t~16r~2+ ", [B]), append(A0, H, A)), Bs, [], Hex0),
      ( append(Hex, " ", Hex0) -> true ; Hex = Hex0 ),
      maplist([B, C]>>( between(32, 126, B) -> C = B ; C = 0'· ), Bs, Text) },
    el(tr, none, ( off(O), el(td, "bytes", esc(Hex)), el(td, "text", esc(Text)) )).
hex_row(zero(O, N)) -->
    el(tr, "zero", ( off(O), el(td, "bytes", ( "00 × ", esc(N) )), el(td, none, []) )).
hex_row(sym(O, S, Plus)) -->
    el(tr, "sym", ( off(O), el(td, "bytes", ( "→ ", sym_ref(S), plus(Plus) )), el(td, none, []) )).

off(O) --> { format(codes(Cs), "~|~`0t~16r~4+", [O]) }, el(td, "off", esc(Cs)).

plus(0) --> !.
plus(N) --> " + ", esc(N).

sym_ref(S) --> { atom_codes(S, Cs), append("#ir-", Cs, H) }, el(a, none, [href=H], esc(S)).

%% Symbols: what the module defines, and what it uses but does not.

symbols_(module(Items)) -->
    { include(executable_item, Items, Executable),
      findall(N, ( member(I, Executable), arg(1, I, N) ), Defined),
      findall(S, sub_term(global(S), Executable), Used0), sort(Used0, Used),
      subtract(Used, Defined, Imports) },
    section_(symbols,
        el(table, "symbols", (
            seq(Executable, symbol_row),
            seq(Imports, import_row(Executable))
        ))).

symbol_row(func(Name, Linkage, Ret, Params, _)) -->
    { maplist([param(K, _), K]>>true, Params, Ks), sig(Ret, Ks, Sig) },
    sym_tr(Name, function, Sig, Linkage).
symbol_row(data(Name, Linkage, _, Items)) -->
    { foldl(data_rows, Items, 0-[], Size-_), format(codes(Cs), "~d bytes", [Size]) },
    sym_tr(Name, object, Cs, Linkage).

% An import called somewhere has the kinds of its first call.
import_row(Items, Name) -->
    (   { sub_term(call(Res, global(Name), Args), Items) }
    ->  { ( Res = result(_, R) -> true ; R = Res ),
          maplist([arg(K, _), K]>>true, Args, Ks), sig(R, Ks, Sig) },
        el(tr, "import", ( el(td, "name", esc(Name)), el(td, none, "function"),
                           el(td, "type", esc(Sig)), el(td, none, "import") ))
    ;   el(tr, "import", ( el(td, "name", esc(Name)), el(td, none, "object"),
                           el(td, none, []), el(td, none, "import") ))
    ).

sym_tr(Name, Kind, Type, Linkage) -->
    { ( Linkage = ro(L) -> format(codes(Ls), "~w, read-only", [L]) ; format(codes(Ls), "~w", [Linkage]) ) },
    el(tr, none, (
        el(td, "name", sym_ref(Name)),
        el(td, none, esc(Kind)),
        el(td, "type", esc(Type)),
        el(td, none, esc(Ls))
    )).

sig(Ret, Ks, Sig) :-
    ( is_list(Ret) -> R = tuple ; Ret = tuple(_) -> R = tuple ; R = Ret ),
    atomic_list_concat(Ks, ', ', A),
    format(codes(Sig), "~w(~w)", [R, A]).

%% Assembly: each line's term beside the text it prints as.

% Drawing a line costs about 0.15 ms natively and 0.4 ms in WebAssembly,
% so a long listing draws its first lines and prints the rest as text.
asm_term_lines(1500).

asm_(Lines) -->
    { length(Lines, N), asm_term_lines(Max) },
    (   { N =< Max }
    ->  section_(asm, el(table, "asm", seq(Lines, asm_row)))
    ;   { length(First, Max), append(First, _, Lines),
          with_output_to(codes(Text), asm:print_asm(Lines)) },
        section_(asm, (
            el(table, "asm", seq(First, asm_row)),
            el(pre, "text", esc(Text))
        ))
    ).

asm_row(L) -->
    { with_output_to(codes(Cs0), asm:print_asm([L])),
      ( append(Cs, [0'\n], Cs0) -> true ; Cs = Cs0 ),
      ( L = label(_) -> Class = "label" ; Class = none ) },
    el(tr, Class, (
        el(td, "term", term(L)),
        el(td, "att", el(code, none, esc(Cs)))
    )).
