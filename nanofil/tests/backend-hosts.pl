/* Frontend-free back-end products for tests/backend-hosts.sh. Run from
   src with bin/nanofil --script; every argument is an IR fixture. */
:- use_module('../src/ir').
:- use_module('../src/ir_text').
:- use_module('../src/opt').
:- use_module('../src/pizlonate').
:- use_module('../src/filc_amd64').
:- use_module('../src/asm').
:- use_module(library(lists)).

:- initialization(main).

main :-
    current_prolog_flag(argv, Args),
    catch(((reserved_temporary_names, maplist(file_products, Args), wide_products) -> Status = 0 ; Status = 1),
          E, (write(user_error, E), nl(user_error), Status = 1)),
    halt(Status).

% A parameter, a phi or an instruction could overwrite the variadic
% pointer, a setjmp buffer or the interpreter's pending trap. Check that
% both hosts reject these names and still accept nearby terms.
reserved_temporary_names :-
    Snapshot = hidden(va_snapshot),
    Buffer = hidden(setjmp_buf(d)),
    Va = let(tmp(cursor), p, va_args, [const(0)]),
    Sj = let(tmp(d), w, setjmp(setjmp), [tmp(p), const(0)]),
    forall(member(F, [
        func(f, export, w, [param(w, tmp(Snapshot))],
             [block(entry, [], [Va], ret(tmp(Snapshot)))]),
        func(f, export, w, [],
             [block(entry, [], [let(tmp(Snapshot), w, copy, [const(123)]), Va],
                    ret(tmp(Snapshot)))]),
        func(f, export, w, [param(p, tmp(p)), param(w, tmp(Buffer))],
             [block(entry, [], [Sj], ret(tmp(Buffer)))]),
        func(f, export, w, [],
             [block(entry, [], [], goto(exit)),
              block(exit, [phi(tmp(hidden(doomed)), w, [entry-const(1)])], [], ret(const(0)))])
    ]), catch((valid_module(module([F])), fail), nanofil_error(Msg),
             sub_atom(Msg, _, _, _, 'reserved temporary'))),
    forall(member(N, [hidden, va_snapshot, doomed, hidden(other), hidden(setjmp_buf),
                      hidden(setjmp_buf(d, e)), hidden(doomed, x), user(hidden(doomed))]),
           valid_module(module([func(f, export, w, [param(w, tmp(N))],
                                     [block(entry, [], [], ret(tmp(N)))])]))).

file_products(Arg) :-
    ( atom(Arg) -> File = Arg ; atom_chars(File, Arg) ),
    format('% ~w~n', [File]),
    read_ir_file(File, M0, _), module_products(M0).

% Forty scalar parameters keep enough homes live for masks wider than
% 64 bits. Pinned Trealla drops the high bits of A /\ \ B when B's
% complement is a negative machine integer; small ABI fixtures miss it.
wide_products :-
    numlist(1, 40, Is),
    findall(param(l, tmp(X)), (member(I, Is), format(atom(X), 'x~w', [I])), Ps),
    findall(let(tmp(R), l, add, [tmp(P), tmp(X)]),
            (member(I, Is), J is I-1, format(atom(X), 'x~w', [I]),
             format(atom(P), 'r~w', [J]), format(atom(R), 'r~w', [I])), Adds),
    module_products(module([func(wide, export, l, [param(p,tmp(p))|Ps], [
        block(start, [], [let(tmp(r0),l,load(l),[tmp(p)])|Adds], ret(tmp(r40)))])])).

module_products(M0) :-
    valid_module(M0),
    optimize(o1(wide, full), M0, M), valid_module(M),
    print_module(M),
    pizlonate_module(M, C), valid_module(C),
    print_module(C),
    forall(member(S, [reference, save]),
           ( setenv('NANOFIL_SLOW_CALLS', S),
             forall(member(R, [stack, temps, pointers]),
                    ( with_output_to(atom(A),
                                     (filc_module_asm(C, emit(R,selected,inline), Ls, _),
                                      print_asm(Ls))),
                      with_output_to(atom(B),
                                     filc_module_emit(C, emit(R,selected,inline), print_asm)),
                      A == B, write(A) )) )),
    setenv('NANOFIL_SLOW_CALLS', reference).
