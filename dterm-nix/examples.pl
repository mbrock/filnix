:- encoding(utf8).
/*  Draw the home page's marked examples after the Nix files, when the
    port helpers and their anchors are known. Only the marked pre elements
    are XML. Leave the surrounding HTML, including the SVG, untouched.
*/
:- use_module(library(sgml), [load_xml/3]).
:- use_module('../nanofil/web/c/c_draw', [c_fence//2]).

draw_home(Root, Path) :-
    directory_file_path(Root, 'nanofil/src', Src),
    nb_setval(c_src_dir, Src),
    read_file_to_string(Path, Page, [encoding(utf8)]),
    write_page(Path, home_examples(Page, 1)).

home_examples(Page, N) -->
    { sub_string(Page, At, _, _, "<pre data-draw=") }, !,
    { sub_string(Page, 0, At, _, Before), sub_string(Page, At, _, 0, Rest),
      once(sub_string(Rest, _, _, After, "</pre>")),
      sub_string(Rest, 0, _, After, Markup), sub_string(Rest, _, After, 0, Tail),
      load_xml(string(Markup), [element(pre, ['data-draw'=Lang], [Source])], []),
      atom_string(Source, Text), ( Lang == nix -> Label = 'Nix' ; Label = 'C' ),
      ( once(phrase(example(Lang, N, Text), Drawing)) -> true
      ; format(user_error, "Cannot draw ~w example ~d: ~s~n", [Lang, N, Text]), halt(1) ),
      Next is N + 1 },
    raw(Before),
    el(div, "code-example",
       ( el(details, none, ( el(summary, none, (esc(Label), " source")), el(pre, none, esc(Text)) )),
         el(div, "drawing dterm", raw(Drawing)) )),
    home_examples(Tail, Next).
home_examples(Page, _) --> raw(Page).

example(c, _, Text) -->
    { split_string(Text, "\n", "", Lines) },
    c_fence([no_play], Lines).
example(nix, N, Text) -->
    { string_codes(Text, Cs), nix_parse_codes(Cs, E, Notes),
      line_starts(Text, Lines), maplist(comment_kind(Text, Lines), Notes, Cms),
      nb_setval(nix_example, N),
      prepare_source(page('index.html', Text, Lines, E, Cms), Head, _),
      note_groups(Head, Groups) },
    el(div, "clause nix nix-root", ( seq(Groups, lede_group), blk(E), rest_notes )),
    { nb_delete(nix_example) }.
