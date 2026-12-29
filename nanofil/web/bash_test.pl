:- encoding(utf8).
/* The shell passes one argument for a quoted word even if it contains
   spaces or operators. Dterm must keep that boundary when it wraps a call. */
:- use_module(bash_draw).
:- use_module(library(plunit)).
:- use_module(library(sgml)).

:- begin_tests(bash_render).

test(shell_words) :-
    once(phrase(bash_fence(["nix run .#tool \\", "  'a && b' # example"]), Codes)),
    string_codes(Html, Codes),
    load_xml(string(Html), [element(div, _, [element(div, _, [Call, ' ', Note])])], [space(preserve)]),
    Call = element(span, Attrs, [_, ' ', element(span, [class=args], Args)]),
    assertion(memberchk('data-d'=args, Attrs)),
    findall(Content, member(element(span, [class=arg], Content), Args), Words),
    assertion(Words = [[run], ['.#tool'], [element(span, [class=s], ['\'a && b\''])]]),
    assertion(Note = element(span, _, ['# example'])).

test(shell_spelling) :-
    Source = "out=$(nix build .#pkg) && echo \"$out\" > result",
    once(phrase(bash_fence([Source]), Codes)),
    string_codes(Html, Codes),
    load_xml(string(Html), [Element], [space(preserve)]),
    xml_text(Element, Text),
    assertion(Text == Source).

xml_text(element(_, _, Children), Text) :- !,
    maplist(xml_text, Children, Parts), atomics_to_string(Parts, Text).
xml_text(Atom, Atom).

:- end_tests(bash_render).
