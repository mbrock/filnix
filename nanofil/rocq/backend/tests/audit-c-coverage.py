#!/usr/bin/env python3
"""Measure C audit coverage with the extracted frontend and backend.

The manifest fixes all top-level tests/c/*.c, all web/play/examples/*.c
and the additional C programs in backend.nix's quickAbi at 65b7b3e700a9.
We count entire translation units, including every refusal. The direct C
result and the standalone IR result are separate measurements. The latter
repeats promotion and copy propagation on the optimized IR, excludes plain
modules and cannot see assembly directives the C frontend appends.

Set NANOFIL_FRONTEND, BACKEND and FILCC to matching binaries. Run with
--json FILE for per-file outcomes or --replay-only for an older frontend
without --audited. The C commands use -O --allocated, whose default check
mode is combined. The IR commands explicitly select the same mode.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
NANOFIL = HERE.parents[2]
FRONT = ["-O", "--allocated"]
REPLAY = ["--checks=combined", "-"]
POLICIES = ("registers", "contracts", "calls")
CONTRACTS = {"registers", "stack", "shadow", "follow", "store", "local", "allocation"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def executable(name):
    found = shutil.which(name)
    if found is None:
        raise SystemExit(f"Cannot find {name}")
    return str(Path(found).absolute())


def measure(path, frontend, backend, direct):
    def require(ok, message):
        if not ok:
            raise SystemExit(f"{path}: {message}")

    def run(program, *args, data=b""):
        try:
            return subprocess.run([program, *args], cwd=NANOFIL, input=data,
                                  capture_output=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired) as error:
            raise SystemExit(f"{path}: {args}: {error}") from error

    def outcome(result):
        detail = dict(exit=result.returncode, bytes=len(result.stdout),
                      sha256=digest(result.stdout))
        if result.returncode:
            detail["message"] = result.stderr.decode(errors="replace").strip()[:300]
        return detail

    def audit(ordinary, command, policy, *, replay):
        option = [] if policy == "registers" else ["--" + policy]
        compiled = command(False, option)
        report = command(True, option)
        status = compiled.returncode
        require(status in (0, 1, 3, 4), f"unexpected audit exit {status}: {compiled.stderr[:200]!r}")
        require(status == report.returncode, "audit report disagrees on exit status")
        require(status != 0 or ordinary.returncode == 0, "accepted after ordinary emission failed")
        if replay:
            expected = (0, 4) if ordinary.returncode == 0 else (ordinary.returncode,)
            require(status in expected, f"allocator exit {ordinary.returncode}, audit exit {status}")
        if status:
            require(not compiled.stdout, "audit refusal emitted partial assembly")
            require(compiled.stderr, "audit refusal has no diagnostic")
            if not replay and status == 1 and not report.stdout and report.stderr:
                return dict(exit=status, reason="frontend-error", message=outcome(compiled)["message"])
        try:
            issue = json.loads(report.stdout)
        except ValueError as error:
            raise SystemExit(f"{path}: invalid audit JSON: {error}") from error
        require(issue.get("accepted") is (status == 0), "audit report disagrees on acceptance")
        if status:
            require(issue.get("reason") and issue.get("message"), "empty audit diagnostic")
            if replay:
                require(f'[{issue["reason"]}] {issue["message"]}'.encode() in compiled.stderr,
                        "audit command and report disagree on the diagnostic")
            return dict(exit=status, reason=issue["reason"], message=issue["message"])
        require(ordinary.stdout == compiled.stdout, "audit changed the emitted bytes")
        entries, sites = issue["entries"], issue["accesses"]
        require(all((e["entry"] + ":\n").encode() in compiled.stdout for e in entries),
                "reported typed entry is missing from assembly")
        if policy == "calls":
            require(issue["scope"] == "direct-calls" and issue["call_stride"] >= 0,
                    "missing direct-call scope")
            require(set(issue["returns_lower"]) <= {e["entry"] for e in entries},
                    "unknown entry returning a capability")
        if policy == "contracts":
            require(all(e.get("contract") in CONTRACTS for e in entries),
                    "missing caller contract")
        return dict(exit=0, entries=entries, accesses=Counter(a["reason"] for a in sites))

    def compare(ordinary, command, *, replay):
        results = {key: audit(ordinary, command, key, replay=replay) for key in POLICIES}
        if results["registers"]["exit"] == 0:
            require(results["contracts"]["exit"] == 0, "contracts lost an accepted file")
            require(all(e["contract"] == "registers" for e in results["contracts"]["entries"]),
                    "unnecessary caller contract")
        return results

    ir = run(frontend, *FRONT, "pp-cc-ir", path)
    asm = run(frontend, *FRONT, "pp-cc-asm", path)
    require(ir.returncode in (0, 1) and asm.returncode in (0, 1, 3),
            f"unexpected frontend exit {ir.returncode}, {asm.returncode}")
    result = dict(path=path, source_sha256=digest((NANOFIL / path).read_bytes()),
                  ir=outcome(ir), assembly=outcome(asm))
    if direct:
        def from_c(report, options):
            return run(frontend, *FRONT, "--audit-report" if report else "--audited",
                       *options, "pp-cc-asm", path)
        result["direct"] = compare(asm, from_c, replay=False)
    if ir.returncode == 0:
        # Keep every context record and declaration exactly as printed.
        result["ir"]["items"] = Counter(m.decode() for m in
            re.findall(rb"^([a-z_]+)\(", ir.stdout, re.MULTILINE))
        ordinary = run(backend, "compile-allocated", *REPLAY, data=ir.stdout)
        require(ordinary.returncode in (0, 1, 3), f"unexpected allocator exit {ordinary.returncode}")

        def from_ir(report, options):
            return run(backend, "audit-report" if report else "compile-audited",
                       *options, *REPLAY, data=ir.stdout)
        result["allocated"] = outcome(ordinary)
        result["replay"] = compare(ordinary, from_ir, replay=True)
        if not asm.returncode and not ordinary.returncode:
            result["same_assembly"] = asm.stdout == ordinary.stdout
    return result


def summarize(rows, route, policy):
    results = [r[route][policy] for r in rows if route in r]
    passed = [r for r in results if r["exit"] == 0]
    operations = Counter()
    for r in results:
        match = re.search(r', pc [0-9]+ "([^ "]+)', r.get("message", ""))
        if match:
            operations[match[1]] += 1
    return dict(attempted=len(results), accepted=len(passed),
                with_entries=sum(bool(r["entries"]) for r in passed),
                with_accesses=sum(bool(r["accesses"]) for r in passed),
                entries=sum(len(r["entries"]) for r in passed),
                contracts=Counter(e["contract"] for r in passed for e in r["entries"]
                                  if "contract" in e),
                raw_sites=sum(sum(r["accesses"].values()) for r in passed),
                first_refusals=Counter(r["reason"] for r in results if r["exit"]),
                first_instructions=operations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--replay-only", action="store_true")
    args = parser.parse_args()
    paths = (HERE / "audit-c-corpus.txt").read_text().splitlines()
    if not paths or paths != sorted(set(paths)) or any(not p.endswith(".c") for p in paths):
        parser.error("Expected a sorted manifest of distinct C paths")
    default = HERE.parents[1] / "frontend/nanofil-frontend"
    frontend = executable(os.getenv("NANOFIL_FRONTEND", str(default)))
    backend = executable(os.getenv("BACKEND", str(HERE.parent / "nanofil-backend")))
    clang = executable(os.getenv("FILCC", "clang"))
    os.environ["FILCC"] = clang
    tools = {name: dict(path=p, sha256=digest(Path(p).read_bytes()))
             for name, p in (("frontend", frontend), ("backend", backend), ("clang", clang))}
    keys = ("NANOFIL_VECTORS", "NANOFIL_STD", "NANOFIL_COMMON", "NANOFIL_MATH_ERRNO")
    options = {k: os.getenv(k) for k in keys}
    rows = []
    for path in paths:
        row = measure(path, frontend, backend, not args.replay_only)
        rows.append(row)
        labels = [f"{route}/{policy}=" + result.get("reason", "accepted")
                  for route in ("direct", "replay") if route in row
                  for policy, result in row[route].items()]
        print(path, *labels, flush=True)
    manifest = digest(json.dumps({r["path"]: r["source_sha256"] for r in rows},
                                 sort_keys=True).encode())
    summary = dict(inputs=len(rows), ir=sum(r["ir"]["exit"] == 0 for r in rows),
                   assembly=sum(r["assembly"]["exit"] == 0 for r in rows),
                   allocated=sum(r.get("allocated", {}).get("exit") == 0 for r in rows),
                   same=sum(r.get("same_assembly") is True for r in rows),
                   different=sum(r.get("same_assembly") is False for r in rows))
    for route in (["replay"] if args.replay_only else ["direct", "replay"]):
        summary[route] = {p: summarize(rows, route, p) for p in POLICIES}
    print(json.dumps(summary, indent=2, sort_keys=True))
    if args.json:
        data = dict(manifest_sha256=manifest, tools=tools, options=options, summary=summary, rows=rows)
        args.json.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
