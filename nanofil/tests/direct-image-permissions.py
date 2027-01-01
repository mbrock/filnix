"""Prepare portable replay: python3 direct-image-permissions.py CAPTURE.json >DIR/permissions.

The snapshot records readable bytes. Keep writable ranges here too so
that replay can reject overlapping claims about the same byte. These
permissions describe entry only, not what the runtime preserves later.
"""
import json
from pathlib import Path
import re
import sys


capture = json.loads(Path(sys.argv[1]).read_text())
regs = capture['regs']
rows = []
end = 0
for line in capture['maps']:
    bounds, perms, *_ = line.split()
    lo, hi = (int(x, 16) for x in bounds.split('-'))
    if not end <= lo < hi <= 2**64 or not re.fullmatch(r'[r-][w-][x-][ps]', perms):
        sys.exit('invalid or overlapping capture mapping')
    end = hi
    if perms[0] == 'r':
        rows.append(('rw' if perms[1] == 'w' else 'ro', lo, hi))

print('entry', regs['rsp'], regs['rdi'], regs['rsi'])
for row in rows:
    print(*row)
