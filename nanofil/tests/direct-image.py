"""Record image-relative addresses. Model each DSO in its own 4 GiB slot."""
from pathlib import Path
import re
import struct
import subprocess
import sys

from hello_elf import relro, require


root, out = map(Path, sys.argv[1:])
exe = root / 'bin' / out.name
read, writes = relro(exe.read_bytes())


def output(*args):
    return subprocess.check_output(args, text=True)


def symbols(path, *args):
    return {s: int(x, 16) for x, s in re.findall(r'^([0-9a-f]+) \w (\S+?)(?:@@\S+)?$',
                                               output('nm', *args, path), re.M)}


def relative(a):
    x = read(a, 8)
    require(writes[a] == (a, 8, x), f'expected relative word at {a:#x}')
    return x


def constant(a, width):
    require(all(x not in writes for x in range(a, a + width)), 'relocated count or signature')
    return read(a, width)


def library(path, bias, needed):
    # The getter returns either a fixed function payload or the two words
    # of a data cache. Read its RIP-relative operands in the providing DSO.
    public = symbols(path, '-D', '--defined-only')
    keys = needed & public.keys()
    if not keys:
        return
    syms = symbols(path)
    relocations = output('readelf', '-rW', path)
    data = path.read_bytes()
    ph = struct.unpack_from('<Q', data, 32)[0]
    count = struct.unpack_from('<H', data, 56)[0]
    segments = list(struct.iter_unpack('<IIQQQQQQ', data[ph:ph + count * 56]))

    def chunk(a, size):
        off, = [p + a - v for t, _, p, v, _, n, _, _ in segments if t == 1 and v <= a and a + size <= v + n]
        return data[off:off + size]

    def rip(a, width):
        return a + width + struct.unpack('<i', chunk(a + width - 4, 4))[0]

    for s in sorted(keys):
        k = s.removeprefix('pizlonated_')
        a = public[s]
        if chunk(a, 1) == b'\xe9':
            a = rip(a, 5)
        if chunk(a, 3) == b'\x48\x8d\x05':
            b = rip(a, 7)
            require(chunk(a + 7, 4) == b'\x48\x89\xc2\xc3', f'unknown getter {k}')
            require(struct.unpack('<QQ', chunk(b - 16, 16)) == (b, b + (131 << 48)), f'bad header {k}')
            sig = int.from_bytes(chunk(b + 16, 8), 'little')
            # A tag-zero object supplies its generic entry in the second word.
            slot = b if sig else b + 8
            dest = int.from_bytes(chunk(slot, 8), 'little')
            if not sig:
                require(dest and re.search(rf'^0*{slot:x}\s+\S+\s+R_X86_64_RELATIVE\s+0*{dest:x}$',
                                           relocations, re.M), f'bad generic relocation {k}')
                require(any(n.startswith(('pizlonatedFI0_', 'native_thunk_')) and x == dest
                            for n, x in syms.items()), f'unknown generic entry {k}')
            print('function', -1, k, bias + b, sig, bias + dest)
        else:
            require(chunk(a, 3) in (b'\x48\x8b\x15', b'\x48\x8b\x05') and
                    abs(rip(a, 7) - rip(a + 7, 7)) == 8, f'unknown data getter {k}')
            gp = min(rip(a, 7), rip(a + 7, 7))
            # A weak alias can have a different name from the data object.
            headers = {v + 16 for n, v in syms.items() if n.startswith('pizlonatedDO_')}
            payload, = {rip(a + m.start(), 7) for m in re.finditer(b'\x48\x8d\x05', chunk(a, 64))
                        if rip(a + m.start(), 7) in headers}
            print('data', -1, k, bias + gp, bias + payload)
        needed.remove(s)


syms = symbols(exe)
needed = set(re.findall(r' U (pizlonated_\S+)', output('nm', '-u', exe)))
dynamic = output('readelf', '-dW', exe)
path, = re.findall(r'\(RUNPATH\).*?\[(.*?)\]', dynamic)
for slot, lib in enumerate(re.findall(r'\(NEEDED\).*?\[(.*?)\]', dynamic), 1):
    library(next(Path(d) / lib for d in path.split(':') if (Path(d) / lib).is_file()), slot << 32, needed)
require(not needed, f'missing providers {needed}')

objects = [s.split('-', 1)[1].removesuffix('.terms') for s in (out / 'objects').read_text().splitlines()]
supplied = set()
with (out / 'layout.tsv').open() as layout:
    for i, obj in enumerate(objects):
        labels = {}
        lines = (root / 'asm' / (obj + '.s')).read_text().splitlines()
        for p, line in enumerate(lines):
            f, j, x, _ = next(layout).split()
            require((f, int(j)) == (obj, p), 'listing order')
            if line.endswith(':') and not line[:-1].isdigit():
                labels[line[:-1]] = int(x)
            if line.startswith('\t.weak '):
                s = line.split()[1]
                print('patch', i, s, syms[s])
        for s, x in labels.items():
            m = re.fullmatch(r'\.L(.+)\.\.origin_([cn])', s)
            if m:
                a = relative(x)
                print('origin', i, *m.groups(), x, a, *(constant(a + d, 4) for d in (16, 36, 40)))
            if s.startswith('pizlonatedFO_'):
                k = s.removeprefix('pizlonatedFO_')
                b = x + 16
                require(relative(x) == b, f'wrong function object {s}')
                sig = constant(b + 16, 8)
                print('function', i, k, b, sig, relative(b if sig else b + 8))
                supplied.add(s)
            if s.startswith('pizlonatedDO_'):
                k = s.removeprefix('pizlonatedDO_')
                print('data', i, k, labels['.LpizlonatedGP_' + k], x + 16)
    require(not layout.readline(), 'trailing rows')

# Startup objects linked outside the checked files can also supply getters.
for s, x in syms.items():
    if s.startswith('pizlonatedFO_') and s not in supplied:
        print('function', -1, s.removeprefix('pizlonatedFO_'), x + 16, constant(x + 32, 8), relative(x + 16))
