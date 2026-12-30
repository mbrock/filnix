"""Generate HelloOffsets.v from the decoded input order and linked getters."""

from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys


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
scan = r'''current_prolog_flag(argv,Files),forall(nth0(I,Files,F),(
    read_file_to_terms(F,[module(Is)],[]),
    forall(member(data(N,L,_,_),Is),format('~w data ~w ~w~n',[I,N,L])),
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
for i, f in enumerate(files):
    obj = f.split('-', 1)[1].removesuffix('.terms')
    name = 'In' + obj.removeprefix('libhello_a-').removesuffix('.o').replace('-', '')
    if not re.fullmatch(r'In\w+', name) or name in names:
        raise ValueError(f'bad module name: {name}')
    names.append(name)
    sy = symbols(one(objects[obj]))
    # All exported getters must give the same text contribution. Local
    # names alone cannot distinguish the three occurrences of str.54.
    base = one({one(addresses[n]) - a for a, k, n in sy if k == 'T' and n.startswith('pizlonated_')})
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
    'pizlonatedFIP1066_atexit', 'pizlonatedFIP1065_free',
]
for i, k in readers:
    if i is None:
        outside.append('pizlonated_' + k)
        # Relocation replaces these placeholders with the loader's values.
        rows.append(row(i, k, 'Function 16' if any(n == k for _, n in calls) else 'Data (Cache 0 16) false'))
    elif (i, k) in functions:
        base = one(addresses['pizlonatedFO_' + k]) + 16
        rows.append(row(i, k, f'Function {base:#x}'))
        # A private generic entry marks a variadic body. Its public
        # adapter does not certify a fixed fast signature.
        if addresses['pizlonatedFIP0_' + k]:
            continue
        for n in sorted(exports):
            match = re.fullmatch(r'pizlonatedFIP(\d+)_' + re.escape(k), n)
            if match:
                fast.append((k, int(match[1]), one(addresses[n])))
if len({k for k, _, _ in fast}) != len(fast):
    raise ValueError('ambiguous fast entry')
getters = [f'("pizlonated_{k}",{one(addresses["pizlonated_" + k]):#x})' for i, k in readers if i is not None]
getters.extend(f'("pizlonatedFIP{sig}_{k}",{a:#x})' for k, sig, a in fast)
getters.extend(f'("{s}",0)' for s in outside)
private = [(i, gp, b) for (i, k), (gp, b, _) in data.items() if k == 'str.54']
if len({b for _, _, b in private}) != 3:
    raise ValueError('expected three private str.54 payloads')
template = Path(__file__).with_suffix('.v.in').read_text()
text = (template.replace('@IMPORTS@', ' '.join(names))
        .replace('@UNITS@', ';\n  '.join(f'({i}%nat,{n}.source)' for i, n in enumerate(names)))
        .replace('@ROWS@', ';\n  '.join(rows))
        .replace('@GETTERS@', ';'.join(getters))
        .replace('@OUTSIDE@', ';'.join(f'"{s}"' for s in outside))
        .replace('@FAST@', ';'.join(f'(TAtom "{k}",({sig},{a:#x}))' for k, sig, a in fast))
        .replace('@PRIVATE@', ' /\\\n  '.join(f'cache_at offsets {i} (TAtom "str.54") = Some (Cache {gp:#x} {b:#x},true)'
                                            for i, gp, b in private)))
(out / 'HelloOffsets.v').write_text(text)
