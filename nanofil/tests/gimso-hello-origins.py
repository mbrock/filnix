"""Read Hello's origin words and counts from the pinned ELF64 image."""
from pathlib import Path
import re
import sys

from hello_elf import relro, require


def observe(image, labels):
    read, writes = relro(image)

    def count(a):
        require(all(x not in writes for x in range(a, a + 4)), 'relocated count')
        return read(a, 4)

    rows = []
    for line in labels.splitlines():
        owner = re.match(r'Definition local_(\d+)_\d+ ', line)
        if not owner:
            continue
        for n, k, x in re.findall(r'\("\.L([\w.$]+)\.\.origin_([cn])",0x([0-9a-f]+)\)', line):
            o = int(x, 16)
            a = read(o, 8)
            require(writes.get(o) == (o, 8, a), f'wrong origin relocation at {o:#x}')
            rows.append((int(owner[1]), n, k, o, a, count(a + 16), count(a + 36), count(a + 40)))
    require(len(rows) == len({r[:3] for r in rows}) == len({r[3] for r in rows}) == 252, 'unexpected origin set')
    spans = {x for _, _, _, o, a, *_ in rows for start, size in ((o, 8), (a + 16, 4), (a + 36, 8))
             for x in range(start, start + size)}
    require(len(spans) == 20 * len(rows), 'overlapping origin fields')
    return rows


if __name__ == '__main__':
    exe, labels = map(Path, sys.argv[1:])
    rows = observe(exe.read_bytes(), labels.read_text())
    print('(** Do not edit. These rows come from Hello’s origin relocations and companion records. *)')
    print('From Stdlib Require Import List String ZArith. Import ListNotations. Local Open Scope string_scope. Local Open Scope Z_scope.')
    print('Definition observed := [')
    print(';\n'.join(f'({i}%nat,"{n}","{k}",{o},{a},{x},{y},{z})' for i, n, k, o, a, x, y, z in rows) + '].')
