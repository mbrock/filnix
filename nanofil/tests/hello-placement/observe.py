"""Read linked line offsets, instruction widths and direct call targets for Hello."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path


root, manifest, out = map(Path, sys.argv[1:4])
program = sys.argv[4] if len(sys.argv) > 4 else 'hello'
tools = (root / 'bin/as').resolve().parent
exe = root / 'bin' / program
sections = {(obj, sec): (int(base, 16), int(size, 16)) for sec, base, size, obj in re.findall(
    r'^ (\.\S+) +(0x\w+) +(0x\w+) (?:src/|obj/|lib/libhello\.a\()(\S+?\.o)\)?$',
    (root / (program + '.map')).read_text(), re.M)}
if len(sys.argv) > 4:
    terms = {p.name.split('-', 1)[1].removesuffix('.terms'): p.name for p in (root / 'terms').glob('*.terms')}
    manifest.write_text(''.join(terms[obj] + '\n' for obj, sec in sections if sec == '.text'))
objects = [f.split('-', 1)[1].removesuffix('.terms') for f in manifest.read_text().splitlines()]


def run(tool, *args):
    return subprocess.check_output([tools / tool, *args], text=True)


def symbols(obj):
    return [(n, int(x, 16), k) for x, k, n in re.findall(r'^([0-9a-f]+) (\w) (\S+)$', run('nm', obj), re.M)]


def instructions(obj):
    return {int(pc, 16): (len(raw.split()), op, args) for pc, raw, op, args in re.findall(
        r'^\s*([0-9a-f]+):\t([0-9a-f ]+)\t(\S+)([^\n]*)$', run('objdump', '-dzw', '-j', '.text', obj), re.M)}


def text(obj):
    off, size = re.search(r' \.text +PROGBITS +\w+ +(\w+) +(\w+)', run('readelf', '-WS', obj)).groups()
    return obj.read_bytes()[int(off, 16):][:int(size, 16)]


def markers(lines, obj):
    # The assembler chooses branch sizes. A zero-width label before every
    # listing line lets us read those choices without estimating any sizes.
    with tempfile.TemporaryDirectory() as tmp:
        marked = Path(tmp) / obj.name
        source = ''.join(f'__nf_pc_{p}:\n{line}\n' for p, line in enumerate(lines))
        subprocess.run([tools / 'as', '-o', marked], input=source, text=True, check=True)
        if text(marked) != text(obj):
            raise ValueError(f'{obj}: line markers changed the instructions')
        elf = run('readelf', '-WSs', marked)
    names = dict(re.findall(r'^ *\[ *(\d+)\] (\.\S+)', elf, re.M))
    return {int(p): (names[s], int(x, 16)) for x, s, p in re.findall(
        r'^ *\d+: (\w+) +\d+ NOTYPE +LOCAL +DEFAULT +(\d+) __nf_pc_(\d+)$', elf, re.M)}


linked = instructions(exe)
addresses = {n: x for n, x, _ in symbols(exe)}
inputs = {Path(f).name: root / 'obj' / f for f in (root / 'compiled').read_text().splitlines()}
# An archive override changes the call destination but leaves the local
# thunk in place. Only a weak body retained from these inputs can move.
retained = {n for f in objects for n, x, k in symbols(inputs[f])
            if k == 'W' and addresses[n] == sections[f, '.text'][0] + x}


def observe(f):
    lines = [s.strip() for s in (root / 'asm' / (f + '.s')).read_text().splitlines()]
    marks = markers(lines, inputs[f])
    original = instructions(inputs[f])
    # Mirror Amd64File.taken. Rocq independently checks that every entry
    # and every return address maps back to the required listing line.
    taken = set()
    for line in lines:
        if line.startswith(('.globl ', '.quad ', '.long ', '.int ', '.short ', '.byte ', 'lea ', 'leaq ')) or (
                line.startswith('.type ') and line.endswith('@function')):
            taken.update(re.findall(r'[.\w$]+', line.split(maxsplit=1)[1]))
    weak, anchors, ins, calls = set(), set(), set(), []
    offsets = {}
    encodings = ['None'] * len(lines)
    shift = 0
    for p, line in enumerate(lines):
        section, off = marks[p]
        base, size = sections.get((f, section), (None, 0))
        if line.startswith('.weak '):
            weak.add(line.split()[1])
        if line.startswith('.size '):
            shift = 0
        if line.endswith(':'):
            name = line[:-1]
            if name in weak and name in retained:
                shift = addresses[name] - (base + off)
            if name in taken:
                anchors.add(p + 1)
            continue
        if line.startswith('.'):
            if section != '.text' and off < size:
                offsets[p] = base + off
            continue
        pc = base + off + shift
        offsets[p] = pc
        ins.add(p)
        width, op, _ = original[off]
        if (section != '.text' or marks[p+1] != (section, off + width) or
                linked[pc][:2] != (width, op) or linked[base+off][:2] != (width, op)):
            raise ValueError(f'{f}:{p}: instruction disagrees with linked bytes')
        # Rocq checks the reported call ends against the line table. It
        # trusts objdump for the width, including at the shared address.
        encodings[p] = f'Some ({pc:#x},{linked[pc][0]})'
        if op in ('call', 'callq'):
            anchors.add(p + 1)
            operand = line.split()[1]
            if operand.startswith('*'):
                continue
            name = operand.removesuffix('@PLT')
            if not re.fullmatch(r'[.\w$]+', name) or width != 5:
                raise ValueError(f'{f}:{p}: unsupported direct call')
            # Read both relative calls after linking, not their zero-filled
            # displacement fields in the input objects.
            dest = int(linked[pc][2].split()[0], 16)
            if dest != int(linked[base+off][2].split()[0], 16):
                raise ValueError(f'{f}:{p}: shared copies call different addresses')
            calls.append((p, name, dest))

    # Directives with no bytes inherit a nearby address. A label always
    # denotes the following line, even in a run of consecutive labels.
    last = offsets[min(offsets)]
    for p, line in enumerate(lines):
        if not line.endswith(':'):
            last = offsets.setdefault(p, last)
    labels = []
    for p in reversed(range(len(lines))):
        if lines[p].endswith(':'):
            offsets[p] = offsets[p+1]
            if lines[p].startswith('pizlonated_'):
                labels.append((lines[p][:-1], offsets[p], p + 1))
    inverse = {offsets[p]: p for p in anchors}
    if len(inverse) != len(anchors):
        raise ValueError(f'{f}: two required entries share an address')
    for p in sorted(ins):
        inverse.setdefault(offsets[p], p)
        if lines[p].startswith('call ') and offsets[p+1] != offsets[p] + linked[offsets[p]][0]:
            raise ValueError(f'{f}:{p}: invalid return address')
    return [(offsets[p], inverse.setdefault(offsets[p], p)) for p in range(len(lines))], calls, encodings, labels


if len(sys.argv) > 4:
    from ranges import ranges
    with (out / 'layout.tsv').open('w') as layout, (out / 'calls').open('w') as dest:
        for i, f in enumerate(objects):
            rows, calls, _, _ = observe(f)
            for p, (x, q) in enumerate(rows):
                print(f, p, x, q, sep='\t', file=layout)
            for p, s, x in calls:
                print(i, p, s, x, file=dest)
    with (out / 'pairs').open('w') as dest:
        for pair in ranges(root, manifest, out / 'layout.tsv'):
            print(*pair, file=dest)
    sys.exit(0)

names, observations, placed, targets = [], [], set(), set()
providers = {}
with (out / 'layout.tsv').open('w') as layout:
    for i, f in enumerate(objects):
        name = f.removeprefix('libhello_a-').removesuffix('.o').replace('-', '')
        names.append(name)
        rows, calls, encodings, labels = observe(f)
        for s, x, q in labels:
            if (s, x) in providers:
                raise ValueError(f'{f}:{q}: ambiguous getter {s} at {x:#x}')
            providers[s, x] = (i, q)
        with (out / f'Bytes{name}.v').open('w') as dst:
            print('(** The reader reports each linked instruction start and width. Do not edit. *)', file=dst)
            print('From Stdlib Require Import List ZArith. Import ListNotations. Local Open Scope positive_scope.', file=dst)
            print('From Backend Require ImageBytes.', file=dst)
            chunks = []
            for j in range(0, len(encodings), 128):
                chunks.append(f'chunk_{j}')
                print(f'Definition chunk_{j} : ImageBytes.observations := [' + ';'.join(encodings[j:j+128]) + '].', file=dst)
            print('Definition observations := concat [' + ';'.join(chunks) + '].', file=dst)
        observations.append(calls)
        targets.update(x for _, _, x in calls)
        marks = []
        for p, (x, q) in enumerate(rows):
            placed.add(x)
            print(f, p, x, q, sep='\t', file=layout)
            marks.append(f'({x:#x},{str(p == q).lower()})')
        with (out / f'Offsets{name}.v').open('w') as dst:
            print('(** We record the byte offset and landing bit of each line. Do not edit. *)', file=dst)
            print('From Stdlib Require Import List ZArith. Import ListNotations. Local Open Scope positive_scope.', file=dst)
            chunks = []
            for j in range(0, len(marks), 128):
                chunks.append(f'points_{j}')
                print(f'Definition points_{j} := [' + ';'.join(marks[j:j+128]) + '].', file=dst)
            print('Definition points := concat [' + ';'.join(chunks) + '].', file=dst)

with (out / 'Widths.v').open('w') as dst:
    print('(** The tables follow the order of the linked units. Do not edit. *)', file=dst)
    print('From Stdlib Require Import List. Import ListNotations. From Backend Require ImageBytes.', file=dst)
    print('Require ' + ' '.join('Bytes'+n for n in names) + '.', file=dst)
    print('Definition encodings (i:nat) : ImageBytes.observations := List.nth i [' +
          ';'.join(f'Bytes{n}.observations' for n in names) + '] [].', file=dst)

with (out / 'Certificates.v').open('w') as dst:
    print('(** These certificates follow the order of the linked units. Do not edit. *)', file=dst)
    print('From Stdlib Require Import List Lia.', file=dst)
    print('From Backend Require Import LocatedAllocation Amd64Compiled Gimso.', file=dst)
    print('From Hello Require Import HelloOffsets. Require Import Observed.', file=dst)
    print('From Hello Require ' + ' '.join('In'+n for n in names) + '.', file=dst)
    print(f'Lemma certified i : i < {len(names)} -> let md := snd (nth i units (O,nil)) in', file=dst)
    print(r'  validated md /\ (plain_module md /\ no_dropped_reads md) /\ compiles_to_amd64 md (listing i).', file=dst)
    print('Proof. intro B.', file=dst)
    for n in names:
        print(f'  destruct i as [|i]; [exact (conj In{n}.valid (conj In{n}.plain In{n}.compiled))|].', file=dst)
    print('  lia. Qed.', file=dst)

with (out / 'Observed.v').open('w') as dst:
    print('(** These observations record the first hop of each direct call. Do not edit. *)', file=dst)
    print('From Stdlib Require Import List String ZArith. Import ListNotations. Local Open Scope string_scope.', file=dst)
    print('From Backend Require Import Asm ImageLines.', file=dst)
    print('From Hello Require ' + ' '.join('In'+n for n in names) + '.', file=dst)
    print('Require ' + ' '.join('Offsets'+n for n in names) + '.', file=dst)
    for i, calls in enumerate(observations):
        rows = [f'({p}%nat,"{s}",{x:#x}%positive)' for p, s, x in calls]
        print(f'Definition calls{i} : list (nat * string * positive) := [\n' + ';\n'.join(rows) + '].', file=dst)
    for key, fmt, typ in [('seen', 'calls{}', 'list (nat * string * positive)'),
                          ('listing', 'In{}.listing', 'list line'), ('points', 'Offsets{}.points', 'ImageLines.rows')]:
        rows = [fmt.format(i if key == 'seen' else n) for i, n in enumerate(names)]
        print(f'Definition {key} (i:nat) : {typ} := List.nth i [' + ';'.join(rows) + '] [].', file=dst)
    print('Definition targets : list positive := [' + ';'.join(f'{x:#x}%positive' for x in sorted(targets - placed)) + '].', file=dst)
print(len(objects), 'files,', len(placed), 'distinct offsets,', sum(map(len, observations)),
      'direct calls,', len(targets - placed), 'outside destinations')

# A getter call names its provider only when the linked address agrees
# with the label. HelloTargets checks coverage against the original IR.
getters = []
for i, calls in enumerate(observations):
    for p, s, x in calls:
        if (s, x) in providers:
            j, q = providers[s, x]
            if i != j:
                getters.append(f'({i},{p},"{s}",{x}%positive,{j},{q})')
with (out / 'GetterData.v').open('w') as dst:
    print('(** These observations join getter calls to the labels of their providers. Do not edit. *)', file=dst)
    print('From Stdlib Require Import List String ZArith. Import ListNotations. Local Open Scope string_scope.', file=dst)
    print('Definition getters : list (nat * nat * string * positive * nat * nat) := [\n' + ';\n'.join(getters) + '].', file=dst)
print(len(getters), 'cross-file getter calls')
