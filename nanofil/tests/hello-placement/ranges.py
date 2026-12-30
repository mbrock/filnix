"""Generate FoldRanges.v from the aligned image, unit manifest and normalized layout."""
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path


def ranges(root, objects, layout):
    # The manifest that generates HelloOffsets.units also decides who wins a tie.
    names = [f.split('-', 1)[1].removesuffix('.terms') for f in objects.read_text().splitlines()]
    if not names or len(set(names)) != len(names):
        raise ValueError('expected distinct input objects')
    tables = {name: [] for name in names}
    with layout.open() as source:
        for name, pc, x, q in csv.reader(source, delimiter='\t'):
            rows = tables[name]
            if int(pc) != len(rows) or int(x) <= 0:
                raise ValueError(f'invalid layout row {name}:{pc}')
            rows.append((int(x), int(q)))

    owner = {}
    pending = set()
    copies = defaultdict(list)
    for i, (name, rows) in enumerate(tables.items()):
        lines = [s.strip() for s in (root / 'asm' / (name + '.s')).read_text().splitlines() if s.strip()]
        if not rows or len(rows) != len(lines):
            raise ValueError(f'{name}: listing and table lengths differ')
        weak = set()
        starts = {}
        local = {}
        for p, ((x, q), line) in enumerate(zip(rows, lines)):
            if not 0 <= q < len(rows) or rows[q] != (x, q) or local.setdefault(x, q) != q:
                raise ValueError(f'{name}:{p}: inconsistent inverse at {x}')
            if p == q and owner.setdefault(x, (i, p)) != (i, p):
                pending.add((i, p))
            if line.startswith('.weak '):
                weak.add(line.split()[1])
            elif line.endswith(':') and line[:-1] in weak:
                starts[line[:-1]] = p + 1
            elif line.startswith('.size '):
                sym = line.split()[1].rstrip(',')
                if sym in starts:
                    a = starts.pop(sym)
                    if a >= p or not re.fullmatch(r'[.\w$]+', sym):
                        raise ValueError(f'{name}: invalid thunk {sym}')
                    copies[sym, rows[a][0]].append((i, a, p-a))
        if starts:
            raise ValueError(f'{name}: missing .size for {list(starts)}')

    result = []
    for (sym, _), group in copies.items():
        (j, b, size), *others = group
        for i, a, n in others:
            if i <= j or n != size:
                raise ValueError(f'{sym}: inconsistent copies')
            for k in range(n):
                x, q = tables[names[i]][a+k]
                if tables[names[j]][b+k][0] != x:
                    raise ValueError(f'{sym}: offset mismatch at {k}')
                if q == a+k:
                    if owner[x] != (j, b+k) or (i, q) not in pending:
                        raise ValueError(f'{sym}: wrong landing at {k}')
                    pending.remove((i, q))
            result.append((i, a, j, b, n, sym))
    if pending:
        raise ValueError(f'no shared thunk for unit and PC {min(pending)}')
    return sorted(result)


if __name__ == '__main__':
    root, objects, layout = map(Path, sys.argv[1:])
    if len(objects.read_text().splitlines()) != 38:
        raise ValueError('expected 38 Hello objects')
    rows = ranges(root, objects, layout)
    print('(** The linker shares these thunk bodies. Do not edit. *)')
    print('From Stdlib Require Import List String. Import ListNotations. Local Open Scope string_scope.')
    print('Definition pairs : list (nat * nat * nat * nat * nat * string) := [')
    print(';\n'.join(f'({i},{a},{j},{b},{n},"{s}")' for i,a,j,b,n,s in rows) + '].')
