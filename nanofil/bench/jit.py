#!/usr/bin/env python3
"""Time tiny unsigned functions compiled to ELF by an existing Fil-C libnanofil.

    python3 nanofil/bench/jit.py /path/to/libnanofil.so --mode both

Set FILCC to the matching Fil-C clang (default /tmp/filcc/bin/clang).
The default mode is allocated. With both, trials alternate which mode runs
first. For k = 1000, 1001, ... the functions compute 3*x + k (affine)
and x < k ? x + k : x - k (guard), modulo 2^32.

Each trial measures the first call in a new process, then warm calls in
that process. Generation formats IR, compilation runs nanofil_compile_ir,
and loading includes dlsym. Process startup and execution checks are untimed.
"""
import argparse
import math
import os
from pathlib import Path
import statistics
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("library", type=Path)
    parser.add_argument("--mode", choices=("allocated", "combined", "both"), default="allocated")
    parser.add_argument("--trials", type=int, default=40, help="fresh processes per case and mode (default 40)")
    parser.add_argument("--warm", type=int, default=10, help="warm calls per process (default 10)")
    args = parser.parse_args()
    if args.trials < 1 or args.warm < 1:
        parser.error("--trials and --warm must be positive")
    lib = args.library.resolve(strict=True)
    cc = os.environ.get("FILCC", "/tmp/filcc/bin/clang")
    here = Path(__file__).resolve().parent
    modes = ("allocated", "combined") if args.mode == "both" else (args.mode,)
    with tempfile.TemporaryDirectory() as work:
        driver = Path(work) / "jit"
        subprocess.run([cc, "-O2", "-Wall", "-I", here.parent / "anf/lib", here / "jit.c",
                        lib, f"-Wl,-rpath,{lib.parent}", "-o", driver], check=True)
        print(f"{lib} with {cc}")
        print("µs (median / p95)                  generate IR       compile to ELF       load + lookup", flush=True)
        for case in ("affine", "guard"):
            samples = {mode: {"cold": [], "warm": []} for mode in modes}
            for trial in range(args.trials):
                for mode in (reversed(modes) if trial % 2 else modes):
                    run = subprocess.run([driver, mode, case, str(args.warm)], stdout=subprocess.PIPE, text=True)
                    rows = run.stdout.splitlines()
                    if run.returncode or len(rows) != args.warm + 1:
                        raise SystemExit(f"{mode}/{case} trial {trial + 1} failed (exit {run.returncode})")
                    for i, row in enumerate(rows):
                        samples[mode]["warm" if i else "cold"].append([int(ns) / 1000 for ns in row.split()])
            for mode, phases in samples.items():
                for phase, rows in phases.items():
                    print(f"{mode:9} {case:6} {phase} n={len(rows):4}", end="")
                    for times in zip(*rows):
                        p95 = sorted(times)[math.ceil(0.95 * len(times)) - 1]
                        print(f" {statistics.median(times):8.2f} / {p95:8.2f}", end="")
                    print()


if __name__ == "__main__":
    main()
