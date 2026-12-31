"""Generate HelloOffsets.v from the decoded input order and linked getters."""

from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from hello_elf import library_entries, relro


def symbols(path):
    text = subprocess.check_output(['nm', '-n', path], text=True)
    return [(int(a, 16), k, n) for a, k, n in re.findall(r'^([0-9a-f]+) (\w) (\S+)$', text, re.M)]


def one(values):
    value, = values
    return value


terms, root, out = map(Path, sys.argv[1:])
files = (out / 'objects').read_text().splitlines()
if len(files) != 38 or len(set(files)) != 38:
    raise ValueError('expected 38 different object files')
objects = defaultdict(list)
for path in (root / 'compiled').read_text().splitlines():
    objects[Path(path).name].append(root / 'obj' / path)
exe = root / 'bin/hello'
addresses = defaultdict(list)
exports = set()
for addr, kind, name in symbols(exe):
    addresses[name].append(addr)
    if kind == 'T':
        exports.add(name)
dis = subprocess.check_output(['objdump', '-d', exe], text=True)
targets = {int(a, 16): int(b, 16) for a, b in re.findall(r'^\s*([0-9a-f]+):[^\n]*# ([0-9a-f]+) ', dis, re.M)}

# A direct import needs the function object's address even when the
# caller never copies it. The free thunk also needs the library object.
# An empty extern(variadic) declaration keeps the call thunk local.
# It defines no data getter. The call below still records the import.
scan = r'''current_prolog_flag(argv,Files),forall(nth0(I,Files,F),(
    read_file_to_terms(F,[module(Is)],[]),
    forall((member(data(N,L,_,Items),Is), (L,Items)\=(extern(variadic),[])),
           format('~w data ~w ~w~n',[I,N,L])),
    forall(member(func(N,L,_,_,_),Is),format('~w fn ~w ~w~n',[I,N,L])),
    forall((sub_term(call(_,global(K),_),Is),K\=zgc_free),format('~w call ~w~n',[I,K])),
    forall(sub_term(let(_,p,copy,[global(K)]),Is),format('~w copy ~w~n',[I,K]))))'''
inventory = subprocess.check_output(['swipl', '-q', '-g', scan, '-t', 'halt', '--',
                                     *(terms / f for f in files)], text=True, stdin=subprocess.DEVNULL)
data = {}
functions = {}
calls = set()
uses = set()
names = []
basenames = []
retained = set()
thunks = {}
sections = {(obj, section): (int(start, 16), int(size, 16))
            for section, start, size, obj in re.findall(
                r'^ (\.\S+) +(0x\w+) +(0x\w+) (?:src/|lib/libhello\.a\()(\S+?\.o)\)?$',
                (root / 'hello.map').read_text(), re.M)}
for i, f in enumerate(files):
    obj = f.split('-', 1)[1].removesuffix('.terms')
    basenames.append(obj)
    name = 'In' + obj.removeprefix('libhello_a-').removesuffix('.o').replace('-', '')
    if not re.fullmatch(r'In\w+', name) or name in names:
        raise ValueError(f'bad module name: {name}')
    names.append(name)
    sy = symbols(one(objects[obj]))
    # All exported getters must give the same text contribution. Local
    # names alone cannot distinguish the three occurrences of str.54.
    base = one({one(addresses[n]) - a for a, k, n in sy if k == 'T' and n.startswith('pizlonated_')})
    if base != sections[obj, '.text'][0]:
        raise ValueError(f'conflicting text base: {obj}')
    # Preserve each caller's copy even when calls bind to a strong alias.
    for a, k, n in sy:
        if k == 'W':
            thunks[obj, n] = base + a
    retained.update(n for a, k, n in sy if k == 'W' and one(addresses[n]) == base + a)
    for line in inventory.splitlines():
        if not line.startswith(f'{i} '):
            continue
        _, kind, key, *flags = line.split()
        if not re.fullmatch(r'[\w.]+', key):
            raise ValueError(f'unsupported object name: {key}')
        if kind == 'copy':
            uses.add((i, key))
            continue
        if kind == 'fn':
            functions[i, key] = one(flags)
            continue
        if kind == 'call':
            calls.add((i, key))
            continue
        get = base + one(a for a, k, n in sy if n == 'pizlonated_' + key)
        # The first two loads read the pair. The slow path takes the
        # addresses of the same cache and its object header with lea.
        gp, header = targets[get], targets[get + 36]
        if (targets[get + 7] != gp + 8 or targets[get + 29] != gp or
                header not in addresses['pizlonatedDO_' + key] or (i, key) in data):
            raise ValueError(f'inconsistent getter for {obj}: {key}')
        data[i, key] = gp, header + 16, one(flags)

readers = defaultdict(list)
for i, key in sorted((uses | calls) - data.keys() - functions.keys()):
    providers = [j for (j, n), (_, _, flag) in data.items() if n == key and 'export' in flag]
    providers.extend(j for (j, n), flag in functions.items() if n == key and flag == 'export')
    # The linker supplied atexit outside the decoded input files.
    if not providers and addresses['pizlonated_' + key] and key != 'atexit':
        raise ValueError(f'unclassified linked getter: {key}')
    readers[one(providers) if providers else None, key].append(i)


def row(i, key, value):
    provider = 'None' if i is None else f'(Some {i}%nat)'
    rs = ';'.join(f'{j}%nat' for j in readers.get((i, key), []))
    return f'Row (TAtom "{key}") {provider} [{rs}] ({value})'


rows = [row(i, key, f'Data (Cache {gp:#x} {b:#x}) {str(flag.startswith("ro")).lower()}')
        for (i, key), (gp, b, flag) in data.items()]
fast = []
generic = []
read, writes = relro(exe.read_bytes())
headers = {}
# The loader supplies the helpers and fast entries. The weak FI1065_free
# thunk stays in the image and calls the getter supplied by the free row.
outside = [
    'filc_free_singleton', 'filc_current_marking_state',
    'filc_allocate', 'filc_allocate_with_alignment',
    'filc_cc_args_check_failure', 'filc_cc_rets_check_failure',
    'filc_check_function_call_fail', 'filc_error',
    'filc_execute_constant_relocations', 'filc_get_next_ptr_bytes_for_va_arg',
    'filc_global_initialization_end', 'filc_global_initialization_start',
    'filc_object_ensure_aux_ptr_outline', 'filc_optimized_access_check_fail',
    'filc_optimized_stack_access_check_fail', 'filc_pollcheck_slow',
    'filc_promote_args_to_heap', 'filc_store_barrier_for_lower_slow',
    'pizlonatedFIP1066_atexit',
]
imports = {k for _, k in calls if (None, k) in readers} - {'atexit'}
entries = library_entries(exe, imports)
if entries['free'][2] != 1065:
    raise ValueError('unexpected free signature')
observations = []
for k, (lib, payload, tag, target) in sorted(entries.items()):
    label = f'pizlonatedFIP{tag}_{k}'
    if addresses[label] or label in outside:
        raise ValueError(f'conflicting implementation: {label}')
    outside.append(label)
    observations.append(f'(TAtom "{k}",("{lib}",{payload:#x},{tag},{target:#x}))')
for i, k in readers:
    if i is None:
        outside.append('pizlonated_' + k)
        # Relocation replaces these placeholders with the loader's values.
        if any(n == k for _, n in calls):
            rows.append(row(i, k, 'Function 16'))
            headers['pizlonatedFO_' + k] = None
        else:
            rows.append(row(i, k, 'Data (Cache 0 16) false'))
            headers['pizlonatedDO_' + k] = headers['.LpizlonatedGP_' + k] = None
    elif (i, k) in functions:
        base = one(addresses['pizlonatedFO_' + k]) + 16
        headers['pizlonatedFO_' + k] = base - 16
        rows.append(row(i, k, f'Function {base:#x}'))
        # A caller needs the adapter's implementation name even though
        # only the public alias is exported. It has no fast signature.
        adapter = 'pizlonatedFIP0_' + k
        if addresses[adapter]:
            target = one(addresses[adapter])
            alias = 'pizlonatedFI0_' + k
            if alias not in exports or one(addresses[alias]) != target:
                raise ValueError(f'conflicting generic alias: {k}')
            # The loader must write exactly one R_X86_64_RELATIVE word.
            if any(writes.get(a) != (base + 8, 8, target) for a in range(base + 8, base + 16)):
                raise ValueError(f'conflicting generic relocation: {k}')
            if read(base + 16, 8) or any(a in writes for a in range(base + 16, base + 24)):
                raise ValueError(f'nonzero or relocated generic signature: {k}')
            generic.append((adapter, target))
            continue
        for n in sorted(exports):
            match = re.fullmatch(r'pizlonatedFIP(\d+)_' + re.escape(k), n)
            if match:
                fast.append((k, int(match[1]), one(addresses[n])))
if len({k for k, _, _ in fast}) != len(fast):
    raise ValueError('ambiguous fast entry')
getters = [('pizlonated_' + k, one(addresses['pizlonated_' + k])) for i, k in readers if i is not None]
getters.extend((f'pizlonatedFIP{sig}_{k}', a) for k, sig, a in fast)
getters.extend(generic)
getters.extend((s, 0) for s in outside)

# The executable no longer names private branches. Keep them when assembling
# the same listing, then add each input section's offset from the link map.
definitions = []
branches = []
for i, obj in enumerate(basenames):
    asm = root / 'asm' / (obj + '.s')
    with tempfile.TemporaryDirectory() as tmp:
        kept = Path(tmp) / obj
        subprocess.run([root / 'bin/as', '-L', '-o', kept, asm], check=True)
        elf = subprocess.check_output(['readelf', '-WSs', kept], text=True)
    section_names = dict(re.findall(r'^ *\[ *(\d+)\] (\.\S+)', elf, re.M))
    positions = defaultdict(list)
    for value, index, name in re.findall(r'^ *\d+: (\w+) +\d+ \w+ +\w+ +\w+ +(\d+) (\S+)$', elf, re.M):
        positions[name].append((section_names[index], int(value, 16)))

    # Mirror labels_of and library_labels. Never turn an external placeholder
    # into a local address, or merge two different names at the same address.
    known = dict(getters) | headers
    for (j, key), (gp, b, _) in data.items():
        s = key if i == j or i in readers.get((j, key), []) else f'reserve.{j}.{key}'
        known['.LpizlonatedGP_' + s] = gp
        known['pizlonatedDO_' + s] = b - 16
    pairs = []
    shift = 0
    for line in asm.read_text().splitlines():
        if line.startswith('\t.size '):
            shift = 0
        if not line.endswith(':'):
            continue
        name = line[:-1]
        section, offset = one(positions.pop(name))
        start, size = sections[obj, section]
        if offset >= size or not re.fullmatch(r'[.\w$]+', name):
            raise ValueError(f'invalid listing label: {obj}: {name}')
        # Move the entire weak body only if the linker chose a copy from
        # these files. An archive override redirects calls, not local labels.
        if name in retained:
            shift = one(addresses[name]) - (start + offset)
        x = start + offset + shift
        if name in known:
            if name in outside or known[name] != x:
                raise ValueError(f'conflicting label: {obj}: {name}')
        else:
            pairs.append(f'("{name}",{x:#x})')
    chunks = []
    for p in range(0, len(pairs), 100):
        chunk = f'local_{i}_{p}'
        definitions.append(f'Definition {chunk} : list (string * Z) := [' + ';'.join(pairs[p:p+100]) + '].')
        chunks.append(chunk)
    branches.append(f'  | {i}%nat => List.concat [' + ';'.join(chunks) + ']')

private = [(i, gp, b) for (i, k), (gp, b, _) in data.items() if k == 'str.54']
if len({b for _, _, b in private}) != 3:
    raise ValueError('expected three private str.54 payloads')

# Compare the placement examples with symbols and PLT entries, independently
# of the call destinations and line offsets that observe.py reads.
def plt(name):
    return int(one(re.findall(r'^([0-9a-f]+) <' + re.escape(name) + r'@plt>:', dis, re.M)), 16)


examples = {
    'archive_entry': one(addresses['pizlonatedFIP1066_atexit']),
    'archive_payload': one(addresses['pizlonatedFO_atexit']) + 16,
    'local_atexit': thunks['hello.o', 'pizlonatedFI1066_atexit'],
    'local_xmemdup': thunks['libhello_a-quotearg.o', 'pizlonatedFI2536_xmemdup'],
    'xmemdup_entry': one(addresses['pizlonatedFIP2536_xmemdup']),
    'ctype_entry': one(addresses['pizlonatedFI2___ctype_get_mb_cur_max']),
    'version_adapter': one(addresses['pizlonatedFIP0_version_etc']),
    'stderr_plt': plt('pizlonated_stderr'),
    'free_plt': plt('pizlonated_free'),
    'strlen_entry': entries['strlen'][3],
    'fprintf_entry': entries['fprintf'][3],
    'zmemmove_payload': entries['zmemmove'][1],
}
template = Path(__file__).with_suffix('.v.in').read_text()
text = (template.replace('@IMPORTS@', ' '.join(names))
        .replace('@EXAMPLES@', '\n'.join(f'Definition {k} : Z := {v:#x}.' for k, v in examples.items()))
        .replace('@UNITS@', ';\n  '.join(f'({i}%nat,{n}.source)' for i, n in enumerate(names)))
        .replace('@ROWS@', ';\n  '.join(rows))
        .replace('@LIBRARIES@', ';\n  '.join(observations))
        .replace('@LOCAL_DEFINITIONS@', '\n'.join(definitions))
        .replace('@LOCAL_BRANCHES@', '\n'.join(branches))
        .replace('@GETTERS@', ';'.join(f'("{n}",{x:#x})' if x else f'("{n}",0)' for n, x in getters))
        .replace('@OUTSIDE@', ';'.join(f'"{s}"' for s in outside))
        .replace('@FAST@', ';'.join(f'(TAtom "{k}",({sig},{a:#x}))' for k, sig, a in fast))
        .replace('@PRIVATE@', ' /\\\n  '.join(f'cache_at offsets {i} (TAtom "str.54") = Some (Cache {gp:#x} {b:#x},true)'
                                            for i, gp, b in private)))
(out / 'HelloOffsets.v').write_text(text)
