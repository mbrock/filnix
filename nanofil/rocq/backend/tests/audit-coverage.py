#!/usr/bin/env python3
"""Measure whole-module acceptance of the optional AMD64 procedure audit.

Run from a full checkout with the extracted backend. For example, use
    BACKEND=/path/to/nanofil-backend python3 audit-coverage.py --json results.json
    python3 audit-coverage.py --compare results.json --timings 5

The manifest fixes the set of IR inputs. We keep invalid and unsupported files
in the totals, and compare assembly only for matching check modes. A refusal
reports the first problem in a module. It cannot count all unsupported sites.
Programs are accepted files with at least one typed entry. The byte counts
sum identical assembly for all accepted files, including data-only modules.
Optional wall times include process startup and exclude the JSON report.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
NANOFIL = HERE.parents[2]
MODES = {"reference": [], "combined": ["--checks=combined"]}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def corpus():
    paths = (HERE / "audit-corpus.txt").read_text().splitlines()
    if not paths or paths != sorted(set(paths)):
        raise SystemExit("Expected a sorted manifest of distinct IR paths")
    hashes = {path: digest((NANOFIL / path).read_bytes()) for path in paths}
    return paths, digest(json.dumps(hashes, sort_keys=True).encode())


def measure(backend, path, mode, repetitions, audit):
    def run(command):
        options = [audit] if audit else []
        extra = [] if command == "compile-allocated" else options
        try:
            return subprocess.run([backend, command, *MODES[mode], *extra, path], cwd=NANOFIL,
                                  capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        except (OSError, subprocess.TimeoutExpired) as error:
            raise SystemExit(f"{mode} {path}: {command} failed: {error}") from error

    def require(ok, message):
        if not ok:
            raise SystemExit(f"{mode} {path}: {message}")

    commands = ["compile-allocated", "compile-audited"]
    results = {command: run(command) for command in commands}
    plain = results["compile-allocated"]
    checked = results["compile-audited"]
    report = run("audit-report")
    require(plain.returncode in (0, 1, 3), f"unexpected allocator exit {plain.returncode}")
    expected = (0, 4) if plain.returncode == 0 else (plain.returncode,)
    require(checked.returncode in expected,
            f"allocator exit {plain.returncode}, audit exit {checked.returncode}: {checked.stderr!r}")
    require(report.returncode == checked.returncode, "audit-report disagrees on exit status")
    try:
        info = json.loads(report.stdout)
    except ValueError as error:
        raise SystemExit(f"{mode} {path}: invalid audit-report JSON: {error}") from error
    require(info["accepted"] is (checked.returncode == 0), "audit-report disagrees on acceptance")
    row = dict(path=path, allocated=plain.returncode, audited=checked.returncode)
    if checked.returncode == 0:
        require(plain.stdout == checked.stdout, "audited assembly differs from ordinary assembly")
        row.update(assembly_sha256=digest(checked.stdout), bytes=len(checked.stdout),
                   entries=[entry["entry"] for entry in info["entries"]],
                   accesses=Counter(site["reason"] for site in info["accesses"]))
        if audit == "--ir-hints":
            row["hinted_items"] = info["hinted_items"]
            indices = [entry["item"] for entry in info["entries"]]
            require(row["hinted_items"] == [i for i in indices if i in row["hinted_items"]],
                    "hinted items are not a subsequence of the procedure indices")
        if audit == "--calls":
            require(info["scope"] == "direct-calls", "expected a direct call report")
            depths = [entry["stack_bytes"] for entry in info["entries"]]
            require(info["call_stride"] == max([24, *depths]), "unexpected stack reservation")
            row.update(call_stride=info["call_stride"], returns_lower=info["returns_lower"])
        if audit == "--contracts":
            row["contracts"] = [entry["contract"] for entry in info["entries"]]
    else:
        require(not checked.stdout, "audit refusal emitted partial assembly")
        first = checked.stderr.decode(errors="replace").partition("\n")[0]
        require(first.startswith(f'nanofil-backend: audit [{info["reason"]}] '),
                f"diagnostic disagrees with audit-report: {first}")
        row.update(reason=info["reason"], message=info["message"])
        if plain.returncode and plain.stdout:
            row["allocator_partial_bytes"] = len(plain.stdout)

    if info.get("allocation_entries"):
        require(audit == "--contracts", "unexpected allocation evidence")
        certified = {(e["item"], e["entry"]) for e in info["allocation_entries"]}
        sites = info["allocation_witnesses"]
        require(all((w["item"], w["entry"]) in certified for w in sites),
                "allocation witness belongs to another function")
        row.update(allocation_entries=info["allocation_entries"], allocation_witnesses=sites)

    # The untimed checks above warm both commands. Alternate their order.
    if repetitions:
        samples = {command: [] for command in commands}
        for i in range(repetitions):
            for command in commands if i % 2 == 0 else reversed(commands):
                start = perf_counter_ns()
                again = run(command)
                samples[command].append(perf_counter_ns() - start)
                first = results[command]
                require((again.returncode, again.stdout) == (first.returncode, first.stdout),
                        f"{command} changed result on repetition {i + 1}")
        row["median_ns"] = {cmd: median(values) for cmd, values in samples.items()}
    return row


def summarize(rows):
    passed = [r for r in rows if r["audited"] == 0]
    refused = [r for r in rows if r["audited"] == 4]
    ops = Counter()
    for r in refused:
        at = re.search(r', pc [0-9]+ "([^ "]+)', r["message"])
        if at:
            ops[at[1]] += 1
    return dict(inputs=len(rows), invalid=sum(r["allocated"] == 1 for r in rows),
                outside=sum(r["allocated"] == 3 for r in rows),
                allocated=sum(r["allocated"] == 0 for r in rows),
                refused=len(refused), accepted=len(passed),
                with_functions=sum(bool(r["entries"]) for r in passed),
                with_accesses=sum(bool(r["accesses"]) for r in passed),
                functions=sum(len(r["entries"]) for r in passed),
                identical_bytes=sum(r["bytes"] for r in passed),
                contracts=Counter(c for r in passed for c in r.get("contracts", [])),
                access_reasons=sum((Counter(r["accesses"]) for r in passed), Counter()),
                first_refusals=Counter(r["reason"] for r in refused),
                first_instructions=ops)


def compare(old, new):
    if old["corpus_sha256"] != new["corpus_sha256"]:
        raise SystemExit("Cannot compare surveys with different input contents or paths")
    if any(old.get(k, False) != new[k] for k in ("contracts", "calls")):
        raise SystemExit("Cannot compare surveys with different caller contracts")
    losses = 0
    for mode in MODES:
        for field in ("allocated", "audited"):
            prev, curr = ({row["path"] for row in data["cases"][mode] if row[field] == 0}
                          for data in (old, new))
            print(mode, field, "gained", sorted(curr - prev), "lost", sorted(prev - curr))
            losses += len(prev - curr)
    if losses:
        raise SystemExit("Previously successful compilations failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--backend", type=Path, default=os.getenv("BACKEND", HERE.parent / "nanofil-backend"))
    parser.add_argument("--json", type=Path, help="write the summaries and per-file evidence")
    parser.add_argument("--compare", type=Path, help="fail if a previous success no longer compiles")
    audit = parser.add_mutually_exclusive_group()
    for flag, text in [("--ir-hints", "check the IR range hints on refusal"),
                       ("--contracts", "allow the extra caller contracts"),
                       ("--calls", "check the direct call contract")]:
        audit.add_argument(flag, dest="audit", action="store_const", const=flag, help=text)
    parser.add_argument("--timings", type=int, default=0, metavar="N",
                        help="also measure N fresh CLI processes per file and command")
    args = parser.parse_args()
    if args.timings < 0:
        parser.error("--timings must be nonnegative")
    if args.compare and args.json and args.compare.resolve() == args.json.resolve():
        parser.error("preserve the baseline by using a different output path")
    old = json.loads(args.compare.read_text()) if args.compare else None
    backend = args.backend.resolve(strict=True)
    paths, fingerprint = corpus()
    print(f"IR files {len(paths)}  corpus SHA256 {fingerprint}", flush=True)
    data = dict(corpus_sha256=fingerprint, backend_sha256=digest(backend.read_bytes()),
                contracts=args.audit == "--contracts", ir_hints=args.audit == "--ir-hints",
                calls=args.audit == "--calls", repetitions=args.timings, summary={}, cases={})
    print("mode       suite          files invalid outside allocated refused accepted programs entries bytes")
    for mode in MODES:
        rows = [measure(backend, path, mode, args.timings, args.audit) for path in paths]
        data["cases"][mode] = rows
        summary = data["summary"][mode] = {}
        for suite, prefix in [("nanofil/tests", "tests/"), ("backend/tests", "rocq/"), ("all", "")]:
            stats = summary[suite] = summarize([r for r in rows if r["path"].startswith(prefix)])
            print(f"{mode:10} {suite:14} {stats['inputs']:5} {stats['invalid']:7} {stats['outside']:7}"
                  f" {stats['allocated']:9} {stats['refused']:7} {stats['accepted']:8}"
                  f" {stats['with_functions']:8} {stats['functions']:7} {stats['identical_bytes']:5}")
        print("  accepted_files", *[row["path"] for row in rows if row["audited"] == 0])
        for key in ("first_refusals", "first_instructions", "access_reasons"):
            print(f"  {key}", *[f"{k}={v}" for k, v in summary["all"][key].most_common()])
        if data["ir_hints"]:
            print("  hinted_items", *[(r["path"], r["hinted_items"]) for r in rows if r.get("hinted_items")])
        if data["contracts"]:
            for row in rows:
                if row.get("allocation_entries"):
                    print("  allocation_entries", row["path"], row["allocation_entries"])
            print("  contracts", *[f"{k}={v}" for k, v in summary["all"]["contracts"].most_common()])
        if args.timings:
            for status, label in [(0, "accepted"), (4, "refused")]:
                group = [r for r in rows if r["audited"] == status]
                print(f"  {label} sum of median CLI wall times in ms", *[
                    f"{cmd}={sum(r['median_ns'][cmd] for r in group) / 1e6:.2f}"
                    for cmd in ("compile-allocated", "compile-audited")])
    for field in ("allocated", "audited"):
        ref, combined = ({r["path"] for r in data["cases"][mode] if r[field] == 0} for mode in MODES)
        print(f"{field} in reference only", sorted(ref - combined))
        print(f"{field} in combined only", sorted(combined - ref))
    if args.json:
        args.json.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    if old is not None:
        compare(old, data)


if __name__ == "__main__":
    main()
