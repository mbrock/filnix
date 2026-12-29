:- encoding(utf8).
/* Bash examples keep their spelling so readers can paste a command straight
   into a shell. A hash starts a comment only at the start of a word, so the
   attribute in a flake reference stays part of the argument. */
:- module(bash_draw, [bash_fence//1]).
:- use_module(library(dcg/basics), [string_without//2]).
:- include(dterm_html).

%! bash_fence(+Lines)// is det.
%  Draw commands, options, quoted strings and parameter expansions.
bash_fence(Lines) -->
    { atomics_to_string(Lines, "\n", Text), string_codes(Text, Cs) },
    el(div, "dterm-bash", tokens(Cs, command)).

tokens([], _) --> !.
tokens(Cs, State) -->
    { once(phrase(token(State, Class, Next), Cs, Rest)),
      once(append(Word, Rest, Cs)) },
    ( { Class == plain } -> esc(Word) ; el(span, Class, esc(Word)) ),
    tokens(Rest, Next).

token(quoted, str, word) --> "\"", !.
token(quoted, variable, quoted) --> parameter, !.
token(quoted, str, quoted) --> "\\", [_], !.
token(quoted, str, quoted) --> [_], string_without(`"$\\`, _), !.
token(S, plain, S) --> "\\\n", !.
token(_, operator, command) --> "&&", !.
token(_, operator, command) --> "||", !.
token(_, operator, command) --> [C], { memberchk(C, `\n;|&()`) }, !.
token(_, operator, argument) --> [C], { memberchk(C, `<>`) }, !.
token(S, plain, Next) --> [C], { memberchk(C, ` \t`), ( S == word -> Next = argument ; Next = S ) }, !.
token(S, comment, argument) --> { S \== word }, "#", !, string_without(`\n`, _).
token(command, variable, word) --> name, "=", !.
token(_, operator, command) --> "$(", !.
token(_, variable, word) --> parameter, !.
token(_, str, word) --> "'", string_without(`'`, _), "'", !.
token(_, str, quoted) --> "\"", !.
token(_, str, word) --> "\\", [_], !.
token(S, Class, word) --> [C], string_without(` \t\n;|&()<>$'"\\`, _),
    { ( S == command -> Class = command ; S == argument, C == 0'- -> Class = option ; Class = plain ) }.

parameter --> "${", string_without(`}`, _), "}".
parameter --> "$", name.
parameter --> "$", [C], { memberchk(C, `0123456789@*#?$!-`) }.
name --> [C], { code_type(C, csymf) }, name_rest.
name_rest --> [C], { code_type(C, csym) }, !, name_rest.
name_rest --> [].
