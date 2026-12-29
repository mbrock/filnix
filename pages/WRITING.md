# Writing pages for filnix.org

A page on filnix.org is an engineer explaining one thing to another engineer.
Models left to themselves write reference catalogs instead: six bands of cards,
every flag and symbol named up front, and the same facts repeated in three
layouts. This guide says how to write a page that reads like a person talking,
modeled on [fil-c.org](https://fil-c.org/), in particular its
[extern fil](https://fil-c.org/extern_fil) and [how it works](https://fil-c.org/how)
pages.

## Opening with the problem

Before naming versions, directory paths, or compiler flags, say why this thing
exists. Good technical writing opens with a tension the reader already
understands: why an obvious approach is not enough, or what question drove the
work.

Look at how `fil-c.org/extern_fil` starts. It admits why interoperability was
put off for years, then asks three plain questions about why other languages
need to interoperate, what makes it hard, and what a solution looks like. Once
the reader shares the question, the rest of the page has somewhere to go.

## One narrative thread

Each section should answer the question the previous section raised. A reader
should be able to read the page straight through in three to five minutes and
come away with a coherent mental model.

Avoid stacking unrelated grids of cards such as a feature grid, a package grid,
and a summary grid. Card grids break the narrative and invite repetition. When
you need to explain three or four related ideas, write two or three clear
paragraphs instead, and let each sentence build on the last.

## Explaining why before how

Explain what goes wrong in plain English before you introduce an internal name,
header layout, or flag. If a program stores a pointer to a stack variable in a
heap stream, say that first, and only then explain how the compiler handles it.

Do not force a reader to memorize internal plumbing just to try the project.
Show the cleanest working command right where the reader wants it, and link to
the README or source file for low-level flags, struct layouts, and symbol
tables.

## What to leave out

A page is an explanation, not a status spreadsheet or a commit log. Pick two or
three vivid examples that prove the point instead of listing every package,
every wrapper, or every benchmark row.

If a detail only matters to someone modifying the implementation, put it in a
README or a stream block and link to it. Before you ship a draft, ask whether
cutting a third of the page would make it clearer. Usually it does.

## Tradeoffs and rough edges

Readers trust an engineer who states the cost plainly. Say where the tool is
slow, what it does not support yet, and which parts are still experimental.
Hiding caveats in a footnote or dressing up a prototype like a product launch
makes the whole page feel less honest.

## House style and checking

Pages follow the site rules in [`AGENTS.md`](../AGENTS.md). Use Public Sans and
DM Mono, write complete subject-verb-object sentences, and omit verbless
slogans, eyebrow labels, call-to-action arrows, and em dashes.

Run `scripts/prose-check` on every page or guide you edit. Then render the page
and inspect it on both desktop and phone widths before shipping.
