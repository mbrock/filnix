#!/usr/bin/env python3
"""Compare source certificates, replay and ordinary lowering.

Use --emit N to reproduce a generated module. Add --mixed-widths to
exercise 1, 2, 4 and 8 byte operands together. Add --returns to
vary result types and branch on literals as well as temporaries. Add
--arguments to vary argument counts and widths. These inputs deliberately
exercise the supported instructions on different graphs. The audit corpus
is a separate sample of actual IR tests and includes invalid inputs.
"""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODES = "reference reuse renew guard hoist schedule half forward combined hull getter extended".split()


def generate(seed, mixed_widths=False, returns=False, arguments=False):
    rng = random.Random(277192 + seed)

    def function(index):
        result = rng.choice(("w", "l", "void")) if returns else "void"
        inputs = [("l", "tmp(n)")]
        if arguments:
            inputs = [(rng.choice(("l", "w")), f"tmp(n{i})") for i in range(rng.randrange(3))]
        params = ["param(p, tmp(p))"] + [f"param({k}, {x})" for k, x in inputs]
        count = rng.randint(2, 15)
        labels = [f"bb{i}" for i in range(count)]
        # Entry never has predecessors. Targets can include a block
        # itself, another loop or a previously unreachable block.
        targets = labels[1:]
        blocks = []
        for i, name in enumerate(labels):
            values = [x for k, x in inputs]
            longs = [x for k, x in inputs if k == "l"]
            lines = []
            for j in range(rng.randint(0, 7) if i else rng.randint(1, 3)):
                x = f"tmp(z{i}z{j})"
                ins = rng.randrange(8)
                if ins < 3:
                    load = rng.choice(("l", "sb", "ub", "sh", "uh", "sw", "uw")) if mixed_widths else "l"
                    kind = "l" if load == "l" else rng.choice(("w", "l"))
                    lines.append(f"let({x}, {kind}, load({load}), [tmp(p)])")
                    values.append(x)
                    if kind == "l":
                        longs.append(x)
                elif ins < 7:
                    width = rng.choice(("b", "h", "w", "l")) if mixed_widths else "l"
                    operands = longs if width == "l" else values
                    v = rng.choice(operands + [f"const({rng.randint(-2**62, 2**62 - 1)})"])
                    lines.append(f"store({width}, {v}, tmp(p))")
                else:
                    rights = rng.choice(["write", "read"])
                    size = rng.choice((1, 2, 4, 8, 16, 24, 64))
                    align = rng.choice((1, 2, 4, 8))
                    lines.append(f"access({rights}, tmp(p), {size}, {align})")
            if i == count - 1:
                jump = "ret"
                if result != "void":
                    literals = [f"const({rng.randint(-2**63, 2**63 - 1)})"]
                    options = longs if result == "l" else values
                    jump = f"ret({rng.choice(options + literals)})"
            elif rng.choice((True, True, False)) and len(targets) > 1:
                lhs, rhs = rng.sample(targets, 2)
                if returns or not values:
                    values.append(f"const({rng.randint(-2**63, 2**63 - 1)})")
                jump = f"branch({rng.choice(values)}, {lhs}, {rhs})"
            else:
                jump = f"goto({rng.choice(targets)})"
            blocks.append(f"block({name}, [], [{', '.join(lines)}], {jump})")
        signature = f"func(entry{index}, export, {result}, [{', '.join(params)}], "
        return signature + "[\n    " + ",\n    ".join(blocks) + "\n]).\n"

    return "".join(function(i) for i in range(rng.choice((1, 1, 1, 1, 2, 3)))).encode()


def compare(backend, label, mode, text):
    def run(command, *args):
        return subprocess.run([backend, command, *args, "--checks=" + mode, "-"],
                              input=text, capture_output=True, timeout=60)

    ordinary = run("compile-allocated")
    checked = run("compile-certified")
    replay = run("compile-certified", "--recheck")
    report = run("certify-report")

    def require(ok, message):
        if not ok:
            raise SystemExit(f"{label} {mode}: {message}\n{checked.stderr[:400]!r}")

    require(ordinary.returncode in (0, 1, 3), "unexpected ordinary compiler status")
    require((replay.returncode, replay.stdout, replay.stderr) ==
            (checked.returncode, checked.stdout, checked.stderr), "replay disagrees")
    require(report.returncode == checked.returncode, "report disagrees")
    info = json.loads(report.stdout)
    require(info["accepted"] is (checked.returncode == 0), "inconsistent report")
    if info["accepted"]:
        require(ordinary.returncode == 0 and checked.stdout == ordinary.stdout, "assembly changed")
        return "accepted"
    require(checked.returncode in (1, 3, 4) and not checked.stdout, "refusal emitted code")
    require(info["reason"] != "certificate-mismatch", "replay rejected a certified file")
    return info["reason"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default=os.environ.get("BACKEND", HERE.parent / "nanofil-backend"))
    parser.add_argument("--emit", type=int, help="print one generated file and stop")
    parser.add_argument("--mixed-widths", action="store_true", help="mix all integer memory operand sizes")
    parser.add_argument("--returns", action="store_true", help="mix integer returns and literal branches")
    parser.add_argument("--arguments", action="store_true", help="vary integer argument counts and widths")
    parser.add_argument("--count", type=int, default=64)
    parser.add_argument("--mode", choices=MODES, action="append")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.emit is not None:
        sys.stdout.buffer.write(generate(args.emit, args.mixed_widths, args.returns, args.arguments))
        return
    if args.count < 1:
        parser.error("--count must be positive")
    samples = {f"seed {seed}": generate(seed, args.mixed_widths, args.returns, args.arguments) for seed in range(args.count)}
    paths = (HERE / "audit-corpus.txt").read_text().splitlines()
    corpus = {name: (HERE.parents[2] / name).read_bytes() for name in paths}
    results = {}
    for suite, files in [("generated", samples), ("fixtures", corpus)]:
        results[suite] = {}
        for mode in args.mode or MODES:
            rows = {name: compare(args.backend, name, mode, text) for name, text in files.items()}
            results[suite][mode] = rows
            counts = Counter(rows.values())
            print(f"{suite:10} {mode:10} {counts.pop('accepted', 0):3}/{len(rows)} accepted",
                  *(f"{why}={n}" for why, n in counts.most_common()), flush=True)
    if args.json:
        args.json.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
