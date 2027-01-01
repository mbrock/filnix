"""Run python3 ../scripts/pointer-catalog.py > PointerCatalog.v from rocq/backend.

The names come from the pinned function inventory. Only the provider's
headers and symbol versions determine the declarations.
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

cc = '/nix/store/0g4gm9r1k7gw6wsn0kzkawi2kq1rp3qr-filc-cc-wrapper-/bin/clang'
lib = Path('/nix/store/4dx832p6j00ix1rk5pf0mljdcdgvckxz-filc-glibc-2.44/lib/libc.so.6666')
names = '''__ctype_b_loc __errno_location calloc close exit fchmod fchown fclose fdopen ferror fflush
fgetc fileno fopen fopen64 fprintf fread free fwrite getenv isatty lstat64 malloc
memchr memcpy memmove memset open64 perror remove
rewind signal stat64 strcat strcmp strcpy strerror strlen strncmp strncpy strrchr strstr ungetc utime'''.split()
named = set(re.findall(r'^  \("(\w+)"', Path('Catalog.v').read_text(), re.M))
headers = 'fcntl sys/stat unistd stdio ctype errno stdlib signal string utime'.split()
src = '#define _GNU_SOURCE\n' + ''.join(f'#include <{h}.h>\n' for h in headers)
ast = subprocess.run([cc, '-x', 'c', '-', '-H', '-fsyntax-only', '-Xclang', '-ast-dump=json'],
                     input=src, text=True, capture_output=True, check=True)
assert all(Path(h).is_relative_to(lib.parents[1] / 'include') for h in re.findall(r'^\. (\S+)', ast.stderr, re.M))
nodes = json.loads(ast.stdout)['inner']
aliases = {v['name']: v['type']['qualType'] for v in nodes if v['kind'] == 'TypedefDecl'}
exports = subprocess.check_output(['nm', '-D', '--defined-only', lib], text=True)


def cls(t):
    t = aliases.get(t, t)
    if re.fullmatch(r'[\w ]+\*+(?:restrict)?', t) or t == 'void (*)(int)':
        return 'P'
    return {'int': 'W', 'unsigned int': 'W', 'long': 'L', 'unsigned long': 'L', 'void': 'void'}[t]


rows = []
for name in sorted(set(names) - named):
    version, = re.findall(r'^\w+ [TW] pizlonated_' + re.escape(name) + r'@@(\S+)$', exports, re.M)
    signatures = set()
    for f in nodes:
        if f.get('mangledName') != name or f['kind'] != 'FunctionDecl':
            continue
        ret = cls(f['type']['qualType'].split('(', 1)[0].strip())
        args = (p['type'] for p in f.get('inner', []) if p['kind'] == 'ParmVarDecl')
        params = ';'.join(cls(t.get('desugaredQualType', t['qualType'])) for t in args)
        signatures.add((ret, params, f.get('variadic', False)))
    (ret, params, var), = signatures
    result = 'RVoid' if ret == 'void' else 'RClass ' + ret
    rows.append(f'  ("{name}", ({result}, [{params}], {str(var).lower()}, "{version}"))')

digest = hashlib.sha256(src.encode())
for h in sorted(set(re.findall(r'^\.+ (\S+)', ast.stderr, re.M))):
    digest.update(h.encode() + b'\0' + hashlib.sha256(Path(h).read_bytes()).digest())
print(f'''(** Do not edit. Indirect calls can reach additional functions in the pinned libc.
    The header closure has SHA256 {digest.hexdigest()}.
    The DSO has SHA256 {hashlib.sha256(lib.read_bytes()).hexdigest()}. *)
From Stdlib Require Import String List.
From Nanofil Require Import Term Syntax.
Import ListNotations.
Local Open Scope string_scope.
Definition extra : list (string * (ret_type * list class * bool * string)) := [''')
print(';\n'.join(rows) + '].')
