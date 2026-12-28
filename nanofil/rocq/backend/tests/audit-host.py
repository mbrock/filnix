#!/usr/bin/env python3
"""Compare the Rocq procedure runner with the host's integer instructions.

Run this optional test on Linux x86-64 with Python 3, a GNU-compatible C
compiler and the project's Rocq environment. Build rocq/backend first or
pass --rq to have rq prepare the imports. From the repository root, run

    python3 nanofil/tests/watch.py --label "AMD64 host" --timeout 600 -- \
        python3 nanofil/rocq/backend/tests/audit-host.py --rq

Each probe returns the accumulator and the arithmetic flags. Rocq checks
the observed result and every defined flag. We run the model with both
choices for undefined flags, since a particular CPU can give those flags
repeatable values. This test samples the instruction model independently
of the proofs that the checker preserves memory.
"""

import argparse
import ctypes
import os
from pathlib import Path
import platform
import random
import shlex
import subprocess
import tempfile


BACKEND = Path(__file__).resolve().parents[1]
ROCQ = BACKEND.parent
RQ = ROCQ / "scripts" / "glibc-tools" / "rq" / "rq"
CF, PF, AF, ZF, SF, OF = (1 << n for n in (0, 2, 4, 6, 7, 11))
ALL = CF | PF | AF | ZF | SF | OF
MASK = (1 << 64) - 1
PRODUCTS = (-2147483648, -65536, -257, -129, -128, -3, -1, 0,
            1, 2, 3, 8, 127, 128, 255, 2147483647)
VALUES = (0, 1, 2, 3, 7, 128, 255, (1 << 31) - 1, 1 << 31,
          (1 << 31) + 1, (1 << 32) - 1, 1 << 32, (1 << 63) - 1,
          1 << 63, (1 << 63) + 1, MASK - 1, MASK, 0xDEADBEEF8899AABB)


def instructions():
    """Pair each assembly instruction with its backend line and defined flags."""
    for bits, suffix, src, dst in [(32, "l", "ecx", "eax"), (64, "q", "rcx", "rax")]:
        for op in ("shl", "shr", "sar"):
            for n in range(256):
                count = n % bits
                defined = ALL if count == 0 else CF | PF | ZF | SF
                if count == 1:
                    defined |= OF
                yield (f"{op}{suffix} ${n}, %{dst}",
                       f'ins "{op}" "{suffix}" [imm {n}; reg "{dst}"]', defined)
        yield (f"imul{suffix} %{src}, %{dst}",
               f'ins "imul" "{suffix}" [reg "{src}"; reg "{dst}"]', CF | OF)
        for op in ("neg", "not"):
            yield f"{op}{suffix} %{dst}", f'ins "{op}" "{suffix}" [reg "{dst}"]', ALL
        factors = PRODUCTS + ((2147483648, 4294967295) if bits == 32 else ())
        for n in factors:
            yield (f"imul{suffix} ${n}, %{src}, %{dst}",
                   f'ins "imul" "{suffix}" [imm ({n}); reg "{src}"; reg "{dst}"]', CF | OF)
        for op in ("add", "sub", "and", "or", "xor", "imul"):
            flags = {"add": ALL, "sub": ALL, "imul": CF | OF}.get(op, ALL ^ AF)
            yield (f"{op}{suffix} -16(%rsp), %{dst}",
                   f'ins "{op}" "{suffix}" [mem (-16) "rsp"; reg "{dst}"]', flags)
        for n in factors:
            yield (f"imul{suffix} ${n}, -16(%rsp), %{dst}",
                   f'ins "imul" "{suffix}" [imm ({n}); mem (-16) "rsp"; reg "{dst}"]', CF | OF)
    for n in (-2147483648, -128, -1, 0, 1, 127, 2147483647):
        yield (f"leal {n}(%rcx), %eax", f'ins "lea" "l" [mem ({n}) "rcx"; reg "eax"]', ALL)
        yield (f"leal {n}(%rcx,%rcx), %eax",
               f'ins "lea" "l" [OMemIndex (LInt ({n})) "rcx" "rcx"; reg "eax"]', ALL)
    yield "cmovneq %rcx, %rax", 'ins "cmovne" "q" [reg "rcx"; reg "rax"]', ALL
    for cc in "l le b e ne a be ae ge g s ns o no p np".split():
        yield f"set{cc} %al", f'ins0 "set{cc}" [reg "al"]', ALL


class Result(ctypes.Structure):
    """The System V ABI returns this pair in %rax and %rdx."""

    _fields_ = [("accumulator", ctypes.c_uint64), ("flags", ctypes.c_uint64)]


def assemble(directory, probes):
    # Distinct inputs expose an accidental swap of source and destination.
    # The red zone below the flags scratch word holds a spilled operand.
    # Only arithmetic flags and the reserved second bit are set on entry.
    source = directory / "Host.S"
    library = directory / "Host.so"
    with source.open("w") as out:
        print(".text", file=out)
        for index, (asm, _, _) in enumerate(probes):
            print(f""".globl probe_{index}
probe_{index}:
    movq %rdi, %rax
    movq %rdi, %rcx
    notq %rcx
    movq %rcx, -16(%rsp)
    pushq %rsi
    popfq
    {asm}
    pushfq
    popq %rdx
    ret""", file=out)
        print('.section .note.GNU-stack,"",@progbits', file=out)
    cc = shlex.split(os.environ.get("CC", "cc"))
    subprocess.run([*cc, "-shared", "-fPIC", source, "-o", library], check=True)
    return ctypes.CDLL(str(library))


PRELUDE = """From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition read_flag bits (f : flag) :=
  Z.testbit bits (match f with CF=>0 | PF=>2 | AF=>4 | ZF=>6 | SF=>7 | OF=>11 end).

Definition matches (l : line) mask (a : Z*Z*Z*Z) :=
  let '(x,fin,observed,fout) := a in
  let source := 2^64-1-x in
  let registers r := match r with RAX => x | RCX => source | RSP => 4096 | _ => 0 end in
  let memory := write_at S64 (fun _ => 0) 4080 source in
  let s := mkMachine registers (read_flag fin) memory (fun a => (4080 <=? a) && (a <? 4088)) in
  let run h :=
    match procedure_step (mkLinkage (fun _ => None) (fun _ _ => None)) (fun _ => h) l s with
    | Some (Continue None,t) =>
      (get_reg S64 RAX t =? observed) &&
      forallb (fun f => Bool.eqb (flags t f) (if read_flag mask f then read_flag fout f else h))
        [CF;PF;AF;ZF;SF;OF]
    | _ => false
    end in
  match audit_decode l with
  | Some (Ordinary _) => run false && run true
  | _ => false
  end.
"""


def generate(directory):
    probes = list(instructions())
    lib = assemble(directory, probes)
    source = directory / "IntegerHost.v"
    rng = random.Random(2026)
    count = 0
    with source.open("w") as out:
        print(PRELUDE, file=out)
        for index, (asm, line, defined) in enumerate(probes):
            host = getattr(lib, f"probe_{index}")
            host.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
            host.restype = Result
            inputs = VALUES + tuple(rng.getrandbits(64) for _ in range(6))
            rows = []
            for j, x in enumerate(inputs):
                before = rng.getrandbits(12) & ALL
                if j < 2:
                    before = 0 if j == 0 else ALL
                result = host(x, 2 | before)
                rows.append(f"({x},{before},{result.accumulator},{result.flags & ALL})")
            print(f"(* {asm} *)", file=out)
            print(f"Example probe_{index} : forallb (matches ({line}) {defined}) [", file=out)
            print(";\n".join(rows) + "] = true. Proof. vm_compute. reflexivity. Qed.", file=out)
            count += len(rows)
    print(f"Checking {count} observations for {len(probes)} instructions.", flush=True)
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--rq", action="store_true", help="use rq verify to build imports and check the probes")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("these assembly probes use the Linux x86-64 calling convention")
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp).resolve()
        source = generate(directory)
        paths = ["-R", BACKEND, "Backend", "-R", ROCQ / "theories", "Nanofil",
                 "-R", directory, "Differential"]
        check = [RQ, "verify"] if args.rq else ["rocq", "compile"]
        subprocess.run([*check, *paths, source], check=True)
    print("Every observed result and defined flag matched the procedure runner.")


if __name__ == "__main__":
    main()
