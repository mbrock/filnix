"""Project file counts from the independent checks in a direct-image report.

Each projection removes only the indicated refusals. It says nothing about
new obligations a wider checker might introduce. Rule names match the
campaign table: a generic image provider, b getter, c indirect selection,
d unpinned import, e local variadic binding and selection, f local objects.
"""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys


rules = {'image-variadic': 'a', 'getter': 'b', 'indirect': 'c', 'unpinned': 'd',
         'variadic': 'e', 'locals': 'f', 'borrowed': 'f'}
common = {'build', 'resolve', 'place', 'provided', 'inventory'}

for report in map(Path, sys.argv[1:]):
    checks = defaultdict(dict)
    sites = defaultdict(set)
    for line in report.read_text().splitlines():
        if line.startswith('refusal\t'):
            _, check, obj, fn, pos, stage, kind, target = line.split('\t')
            sites[obj, check].add(rules.get(kind, kind))
        elif line.startswith('file '):
            _, check, obj, reason = line.split(maxsplit=3)
            checks[obj][check] = reason
        elif line.startswith('summary '):
            program = line.split()[1]

    # Older reports only measured the stricter check for pinned imports.
    entry = 'flat' if any('flat' in row for row in checks.values()) else 'narrow'
    blockers = {}
    for obj, row in checks.items():
        for check in ('getter', 'library', entry):
            if bool(sites[obj, check]) != (row[check] != 'pass'):
                raise ValueError(f'{obj}: incomplete {check} diagnostics')
        blocked = {k for k in common if row[k] != 'pass'}
        blockers[obj] = blocked | sites[obj, 'getter'] | sites[obj, entry]
        if blockers[obj]:
            print('blocked', program, obj, ','.join(sorted(blockers[obj])))

    for size in range(7):
        for change in combinations('abcdef', size):
            count = sum(b <= set(change) for b in blockers.values())
            print('cover', program, ''.join(change) or '-', count, len(blockers))
