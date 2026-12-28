"""Compare the extracted scalar XMM rules with the host's AMD64 instructions.

Run with `nix build --impure --no-link -L -f nanofil/tests/xmm-hardware.nix`.
Pass only integer bit patterns across the ABI so even signalling NaNs survive.
"""

import ctypes as ct
import itertools
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def instructions():
    for mov, reg in [('movq', 'rax'), ('movd', 'eax')]:
        yield mov, '', reg, 'xmm0'
        yield mov, '', 'xmm1', reg
    for lane, other in [('sd', 'ss'), ('ss', 'sd')]:
        yield 'ucomi' + lane, '', 'xmm1', 'xmm0'
        for op in ['add', 'mul', 'div', 'sub']:
            yield op, lane, 'xmm1', 'xmm0'
        for z, reg in [('q', 'rax'), ('l', 'eax')]:
            yield 'cvtsi2' + lane, z, reg, 'xmm0'
            yield 'cvtt' + lane + '2si', z, 'xmm1', reg
        for src in ['xmm1', 'xmm0']:
            yield 'cvt' + other + '2' + lane, '', src, 'xmm0'
            yield 'sqrt' + lane, '', src, 'xmm0'


def patterns():
    for width, frac, fmt in [(64, 52, 'd'), (32, 23, 'f')]:
        inf = (1 << (width - 1)) - (1 << frac)
        for sign in [0, 1 << (width - 1)]:
            # Include both subnormal endpoints, distinct quiet and signalling
            # payloads and the nearest patterns on each side of each boundary.
            values = [0, 1, (1 << frac) - 1, 1 << frac, inf - 1, inf,
                      inf + 1, inf + 0x12345, inf + (1 << (frac - 1)) + 0x789]
            for x in [1, 1.5, 3, 2**31, 2**63]:
                bits = int.from_bytes(struct.pack('<' + fmt, x), 'little')
                values.extend([bits - 1, bits, bits + 1])
            for v in values:
                yield sign | v | (0xa5aacafe00000000 if width == 32 else 0)
    for n in [24, 31, 32, 53, 63, 64]:
        for delta in [-1, 0, 1, 3]:
            yield (2**n + delta) % 2**64


def native(i, op, suffix, src, dst):
    # The call supplies the old destination in RDI and the source in RSI.
    # Seed the six status flags before the instruction and save them before
    # doing any arithmetic. Restore the caller's MXCSR on every return.
    initial = 'rsi' if src in ('eax', 'rax') else 'rdi'
    return f'''
    .globl run{i}
run{i}:
    stmxcsr -4(%rsp)
    movl $0x1f80, -8(%rsp)
    ldmxcsr -8(%rsp)
    movq %rdi, %xmm0
    movq %rsi, %xmm1
    movq %{initial}, %rax
    cmpq %rax, %rax
    {op}{suffix} %{src}, %{dst}
    movq %rax, (%rdx)
    movq %xmm0, 8(%rdx)
    ldmxcsr -4(%rsp)
    pushfq
    popq %rax
    andl $0x8d5, %eax
    movq %rax, 16(%rdx)
    ret
'''


def check(tmp, model):
    ops = list(instructions())
    asm = ''.join(native(i, *op) for i, op in enumerate(ops))
    lib = Path(tmp) / 'native.so'
    subprocess.run(['cc', '-shared', '-x', 'assembler', '-Wl,-z,noexecstack', '-o', lib, '-'],
                   input=asm, text=True, check=True)
    host = ct.CDLL(str(lib))
    words = sorted(set(patterns()))
    out = (ct.c_uint64 * 3)()
    errors = total = 0
    for i, (op, suffix, src, dst) in enumerate(ops):
        run = getattr(host, f'run{i}')
        run.argtypes = [ct.c_uint64, ct.c_uint64, ct.POINTER(ct.c_uint64)]
        run.restype = None
        pairs = (list(itertools.product(words, repeat=2)) if op.startswith('ucomi') or suffix in ('ss', 'sd')
                 else list(zip(words, reversed(words))))
        data = ''.join(f'{a} {b}\n' for a, b in pairs)
        result = subprocess.run([model, op, suffix, src, dst], text=True, input=data,
                                stdout=subprocess.PIPE, check=True)
        for (a, b), row in zip(pairs, result.stdout.splitlines(), strict=True):
            run(a, b, out)
            expected = list(map(int, row.split()))
            if list(out) != expected:
                if errors < 10:
                    print(op + suffix, src, dst, hex(a), hex(b), 'host', list(out), 'model', expected)
                errors += 1
            total += 1
    print(f'{len(ops)} register forms, {total} cases, {errors} mismatches')
    return int(errors != 0)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        sys.exit(check(tmp, sys.argv[1]))
