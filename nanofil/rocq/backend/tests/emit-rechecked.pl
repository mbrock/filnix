/* The Rocq backend lowers renewals to full checks. We ask the Prolog
   stack emitter for the corresponding assembly and give Rocq the
   original optimized module. This compares the two emitters on every
   instruction, including the code that reports a failed renewal. */

:- use_module(library(format)).
:- use_module(library(lists)).
:- use_module('../../../src/filc_amd64', [filc_module_emit/3]).
:- use_module('../../../src/ir', [valid_module/1]).
:- initialization(main).

main :-
    read(module(Items)),
    maplist(recheck_item, Items, Full),
    valid_module(module(Full)),
    filc_module_emit(module(Full), stack, user:print_part),
    halt(0).

print_part(Part) :- format("~k.~n", [Part]).

recheck_item(func(F, Link, R, Ps, Blocks), func(F, Link, R, Ps, Full)) :- !,
    maplist(recheck_block, Blocks, Full).
recheck_item(I, I).

recheck_block(block(L, Ps, Is, J), block(L, Ps, Full, J)) :-
    maplist(recheck, Is, Full).

recheck(let(Q, a, renew(Lo, Hi, R, A), [_, P]), let(Q, a, check(Lo, Hi, R, A), [P])) :- !.
recheck(let(Q, a, renew_hull(Lo, Hi, R, A), [_, _, P]), let(Q, a, check(Lo, Hi, R, A), [P])) :- !.
recheck(I, I).
