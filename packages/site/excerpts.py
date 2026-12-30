#!/usr/bin/env python3
"""excerpts.py SITE SRC: fill drawn code and concept links in articles.

A page asks for definitions and concepts by name, so that
what it shows is what the repository has:

- <div data-rocq="PAGE" data-names="a b"></div> gets the declarations a and
  b as dterm-rocq drew them in SITE/nanofil/rocq/PAGE.html, each theorem
  with its proof folded under it;
- <a data-concept="ID">text</a> becomes a link to the concept's page with
  its first paragraph in a card, as dterm draws one.

A name that is not there fails the build.
"""
import html
import itertools
import os
import posixpath
import re
import sys

ROCQ = re.compile(r'(<div\b[^>]*\bdata-rocq="([^"]+)"[^>]*\bdata-names="([^"]+)"[^>]*>)\s*(</div>)')
CONCEPT = re.compile(r'<a data-concept="([^"]+)">(.*?)</a>', re.S)
HREF = re.compile(r'(\shref=")([^"]*)(")')
ID = re.compile(r'\sid="[^"]*"')
KINDS = {"Fil-C": "filc", "nanofil": "nanofil", "Iris": "iris", "Logic": "logic"}


def element(text, start):
    """The end of the element that starts at text[start]."""
    tag = re.match(r"<(\w+)", text[start:]).group(1)
    depth = 0
    for m in re.finditer(rf"<(/?){tag}\b[^>]*>", text[start:]):
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return start + m.end()
    sys.exit(f"excerpts: unclosed <{tag}>")


def declaration(site, page, name):
    path = os.path.join(site, "nanofil", "rocq", page + ".html")
    text = open(path, encoding="utf-8").read()
    m = re.search(rf'<div class="clause rq-[^"]*" id="{re.escape(name)}">', text)
    if not m:
        sys.exit(f"excerpts: nanofil/rocq/{page}.html draws no {name}")
    end = element(text, m.start())
    if text.startswith('<details class="rq-proof">', end):
        end = element(text, end)
    return text[m.start():end]


def drawn(site, rel, page, names):
    here = posixpath.dirname(rel)
    source = f"nanofil/rocq/{page}.html"

    def link(m):
        href = html.unescape(m.group(2))
        if re.match(r"[a-z]+:", href):
            return m.group(0)
        path, _, frag = href.partition("#")
        target = posixpath.normpath(posixpath.join("nanofil/rocq", path)) if path else source
        return m.group(1) + html.escape(
            posixpath.relpath(target, here) + (f"#{frag}" if frag else "")) + m.group(3)

    parts = []
    for name in names.split():
        text = declaration(site, page, name)
        parts.append(f'<div class="excerpt" data-name="{name}">'
                     + HREF.sub(link, ID.sub("", text)) + "</div>")
    return "".join(parts)


def plain(md):
    md = re.sub(r"\[\[([^\]|]*)\|([^\]]*)\]\]", r"\2", md)
    md = re.sub(r"\[\[([^\]]*)\]\]", r"\1", md)
    md = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", md)
    return re.sub(r"[*`]", "", md)


def concept(src, rel, cid, shown):
    path = os.path.join(src, "nanofil", "docs", "concepts", cid + ".md")
    if not os.path.exists(path):
        sys.exit(f"excerpts: {rel} names no concept: {cid}")
    blocks = [b.strip() for b in open(path, encoding="utf-8").read().split("\n\n") if b.strip()]
    title = blocks[0].removeprefix("# ").split(" / ")[0]
    kind = re.match(r"\*\*([^*]+)\*\*", blocks[1]).group(1)
    href = posixpath.relpath(f"nanofil/concept-{cid}.html", posixpath.dirname(rel))
    return (f'<span class="pref cref"><a class="concept" href="{href}">{shown}</a>'
            f'<span class="sigcard concept-card" aria-hidden="true"><span class="card-mod">{html.escape(title)} '
            f'<span class="kind kind-{KINDS[kind]}">{kind}</span></span>'
            f'<span class="card-text">{html.escape(plain(blocks[2]))}</span></span></span>')


def main(site, src):
    n = 0
    roots = (os.path.join(site, name) for name in ("course", "certified-c"))
    for dirpath, _, files in itertools.chain.from_iterable(map(os.walk, roots)):
        for f in files:
            if not f.endswith(".html"):
                continue
            path = os.path.join(dirpath, f)
            rel = os.path.relpath(path, site)
            text = open(path, encoding="utf-8").read()
            text = ROCQ.sub(lambda m: m.group(1) + drawn(site, rel, m.group(2), m.group(3)) + m.group(4), text)
            text = CONCEPT.sub(lambda m: concept(src, rel, m.group(1), m.group(2)), text)
            for left in ("data-concept=",):
                if left in text:
                    sys.exit(f"excerpts: {rel}: a {left} link was not understood")
            if len(re.findall(r"\bdata-rocq=", text)) != len(re.findall(r'\bdata-rocq="[^"]+"[^>]*><div class="excerpt"', text)):
                sys.exit(f"excerpts: {rel}: a data-rocq block was not understood")
            os.chmod(path, 0o644)
            open(path, "w", encoding="utf-8").write(text)
            n += 1
    print(f"excerpts: filled {n} pages", file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
