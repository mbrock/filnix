:- encoding(utf8).
/* Bash runs a command with a list of words. Dterm draws that list as the
   arguments of a call. Quotes keep words together, command substitutions
   nest calls, and the printer chooses where to break each one. */
:- module(bash_draw, [bash_fence//1]).
:- use_module(library(dcg/basics), [string_without//2, blanks//0]).
:- include(dterm_html).

%! bash_fence(+Lines)// is semidet.
%  Draw a sequence of shell commands. Leave unsupported syntax to the
%  caller rather than drawing a partial command.
bash_fence(Lines) -->
    { atomics_to_string(Lines, "\n", Text), string_codes(Text, Cs),
      phrase(rows(Rows), Cs) },
    el(div, "clause dterm-bash", seq(Rows, row)).

rows(Rows) --> blanks, next_row(Rows).
next_row([], [], []).
next_row([note(C)|Rs]) --> comment(C), !, rows(Rs).
next_row([goal(E, Note)|Rs]) -->
    ( "$ " -> gap ; [] ), expression(E),
    ( comment(C) -> { Note = aside(C) } ; { Note = none } ),
    ( "\n" -> rows(Rs) ; { Rs = [] } ).
comment([0'#|Cs]) --> "#", string_without(`\n`, Cs).
gap --> [C], { memberchk(C, ` \t`) }, !, gap.
gap --> "\\\n", !, gap.
gap --> [].

expression(E) --> pipeline(A), chain(A, E).
chain(A, E) --> connector(Op), !, blanks, pipeline(B), chain(binary(Op, A, B), E).
chain(E, E) --> [].
connector("&&") --> "&&".
connector("||") --> "||".
connector(";") --> ";".

pipeline(E) --> command(A), pipe_rest(A, E).
pipe_rest(A, E) --> "|", \+ "|", !, blanks, command(B), pipe_rest(binary("|", A, B), E).
pipe_rest(E, E) --> [].
command(E) --> "(", !, blanks, expression(A), ")", gap, redirects(group(A), E).
command(E) --> name(N), "=", !, parts(Ps), gap, redirects(binary("=", binding(N), word(Ps)), E).
command(E) --> word(F), gap, arguments(Args), redirects(call(F, Args), E).
arguments([W|Ws]) --> \+ "#", word(W), !, gap, arguments(Ws).
arguments([]) --> [].
redirects(A, E) --> redirect(Op), !, gap, word(W), gap, redirects(binary(Op, A, W), E).
redirects(E, E) --> [].
redirect(">>") --> ">>".
redirect(">") --> ">".
redirect("<") --> "<".

% A hash inside a word belongs to it, including the attribute of a flake.
word(word([P|Ps])) --> part(P), parts(Ps).
parts([P|Ps]) --> part(P), !, parts(Ps).
parts([]) --> [].
part(string(Cs)) --> "'", !, string_without(`'`, Cs), "'".
part(quoted(Ps)) --> "\"", !, quoted_parts(Ps).
part(P) --> expansion(P), !.
part(text(Cs)) --> string_without(` \t\n;|&()<>$'"\\`, Cs), { Cs \= [] }.
quoted_parts([]) --> "\"", !.
quoted_parts([P|Ps]) --> expansion(P), !, quoted_parts(Ps).
quoted_parts([text(Cs)|Ps]) --> string_without(`"$\\`, Cs), { Cs \= [] }, quoted_parts(Ps).
expansion(sub(E)) --> "$(", !, blanks, expression(E), ")".
expansion(braced(N)) --> "${", name(N), "}".
expansion(ref(N)) --> "$", name(N).
expansion(ref([C])) --> "$", [C], { memberchk(C, `0123456789@*#?$!-`) }.
expansion(text([0'\\, C])) --> "\\", [C], { C \= 0'\n }.
name([C|Cs]) --> [C], { code_type(C, csymf) }, name_rest(Cs).
name_rest([C|Cs]) --> [C], { code_type(C, csym) }, !, name_rest(Cs).
name_rest([]) --> [].

row(note(C)) --> el(div, "sh-comment", esc(C)).
row(goal(E, Note)) --> el(div, goal, ( draw(E), ( { Note = aside(C) } -> " ", el(span, "sh-comment", esc(C)) ; [] ) )).

draw(call(F, Args)) -->
    el(span, "sh-command", ['data-d'=args],
       ( el(span, "f def", draw(F)),
         ( { Args == [] } -> [] ; " ", el(span, args, args(Args)) ) )).
draw(binary("=", A, B)) --> !, draw(A), el(span, op, "="), draw(B).
draw(binary(Op, A, B)) -->
    el(span, o, ['data-d'=op],
       ( draw(A), ( { Op == ";" } -> [] ; " " ), el(span, "op wide", [title=Op], esc(Op)), " ", draw(B) )).
draw(group(E)) --> el(span, op, "("), draw(E), el(span, op, ")").
draw(sub(E)) --> el(span, op, "$("), draw(E), el(span, op, ")").
draw(word(Ps)) --> seq(Ps, draw).
draw(binding(N)) --> el(span, v, ['data-v'=N], esc(N)).
draw(ref(N)) --> el(span, v, ['data-v'=N], ( "$", esc(N) )).
draw(braced(N)) --> el(span, v, ['data-v'=N], ( "${", esc(N), "}" )).
draw(string(Cs)) --> el(span, s, ( "'", esc(Cs), "'" )).
draw(quoted(Ps)) --> el(span, s, ( "\"", seq(Ps, draw), "\"" )).
% If the whole flake reference cannot fit, keep the attribute name intact.
draw(text(Cs)) --> { append(Repo, [0'#|Attr], Cs), memberchk(0'/, Repo) }, !,
    esc(Repo), "#<wbr/>", esc(Attr).
draw(text(Cs)) --> esc(Cs).

args([A]) --> !, el(span, arg, argument(A)).
args([A|As]) --> el(span, arg, argument(A)), " ", args(As).
argument(word([text([0'-|Cs])])) --> !, el(span, a, esc([0'-|Cs])).
argument(word([text(Cs)])) --> { maplist(code_type_digit, Cs) }, !, el(span, n, esc(Cs)).
argument(W) --> draw(W).
code_type_digit(C) :- code_type(C, digit).
