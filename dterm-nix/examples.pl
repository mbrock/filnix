:- encoding(utf8).
/*  The site draws examples after the Nix files so it can link to port
    helpers. The XML reader sees only the marked pre elements. The rest
    of the page, including its SVG, passes through unchanged.
*/
:- use_module(library(sgml), [load_xml/3]).
:- use_module(library(filesex), [directory_member/3]).
:- use_module('../nanofil/web/amd64_draw', [amd64_fence//1]).
:- use_module('../nanofil/web/bash_draw', [bash_fence//1]).
:- use_module('../nanofil/web/c/c_draw', [c_fence//2]).
:- use_module('../nanofil/web/rocq/rocq_draw', [rocq_fence//1]).

draw_examples(Root, Site) :-
    directory_file_path(Root, 'nanofil/src', Src),
    nb_setval(c_src_dir, Src),
    directory_file_path(Root, pages, Pages),
    forall(directory_member(Pages, File, [recursive(true), extensions([html])]),
           ( directory_file_path(Pages, Rel, File), directory_file_path(Site, Rel, Path),
             draw_page_examples(Path, Rel) )).

draw_page_examples(Path, Rel) :-
    read_file_to_string(Path, Page, [encoding(utf8)]),
    ( sub_string(Page, _, _, _, "<pre data-draw=") ->
      atomic_list_concat(Parts, '/', Rel), append(Dirs, [_], Parts),
      findall('../', member(_, Dirs), Ups), atomic_list_concat(Ups, Prefix),
      nb_setval(example_root, Prefix),
      write_page(Path, examples_page(Page, Prefix))
    ; true ).

examples_page(Page, Prefix) -->
    { sub_string(Page, At, _, _, "</head>"), sub_string(Page, 0, At, _, Head),
      sub_string(Page, At, _, 0, Body) },
    raw(Head),
    assets(Prefix, "nanofil/dterm"),
    ( { sub_string(Body, _, _, _, "data-draw=\"nix\"") } ->
      assets(Prefix, "nix/dterm-nix") ; [] ),
    ( { sub_string(Body, _, _, _, "data-draw=\"rocq\"") } ->
      assets(Prefix, "nanofil/rocq/dterm-rocq") ; [] ),
    assets(Prefix, "examples"),
    examples(Body, 1).

assets(Prefix, Name) -->
    "<link rel=\"stylesheet\" href=\"", raw(Prefix), raw(Name), ".css\">\n",
    "<script defer src=\"", raw(Prefix), raw(Name), ".js\"></script>\n".

examples(Page, N) -->
    { sub_string(Page, At, _, _, "<pre data-draw=") }, !,
    { sub_string(Page, 0, At, _, Before), sub_string(Page, At, _, 0, Rest),
      once(sub_string(Rest, _, _, After, "</pre>")),
      sub_string(Rest, 0, _, After, Markup), sub_string(Rest, _, After, 0, Tail),
      load_xml(string(Markup), [element(pre, ['data-draw'=Lang], [Source])], []),
      atom_string(Source, Text),
      memberchk(Lang-Label, [amd64-'AMD64', bash-'Bash', c-'C', nix-'Nix', rocq-'Rocq']),
      ( once(phrase(example(Lang, N, Text), Drawing)) -> true
      ; format(user_error, "Cannot draw ~w example ~d: ~s~n", [Lang, N, Text]), halt(1) ),
      Next is N + 1 },
    raw(Before),
    el(div, "code-example",
       ( el(details, none, ( el(summary, none, (esc(Label), " source")), el(pre, none, esc(Text)) )),
         el(div, "drawing dterm", raw(Drawing)) )),
    examples(Tail, Next).
examples(Page, _) --> raw(Page).

example(amd64, _, Text) --> amd64_fence([Text]).
example(bash, _, Text) --> bash_fence([Text]).
example(rocq, _, Text) -->
    { split_string(Text, "\n", "", Lines) }, rocq_fence(Lines).
example(c, _, Text) -->
    { split_string(Text, "\n", "", Lines) },
    c_fence([no_play], Lines).
example(nix, N, Source) -->
    { string_codes(Source, Cs),
      ( nix_parse_codes(Cs, E, Notes) -> Text = Source
      ; atomics_to_string(["{\n", Source, "\n}"], Text),
        string_codes(Text, Wrapped), nix_parse_codes(Wrapped, E, Notes) ),
      line_starts(Text, Lines), maplist(comment_kind(Text, Lines), Notes, Cms),
      nb_setval(nix_example, N),
      prepare_source(page('index.html', Text, Lines, E, Cms), Head, _),
      note_groups(Head, Groups) },
    el(div, "clause nix nix-root", ( seq(Groups, lede_group), blk(E), rest_notes )),
    { nb_delete(nix_example) }.
