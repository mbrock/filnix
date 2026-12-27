#!/usr/bin/env python3
"""Compare rq verify and reload on batches in the last Iris proof of GetoptClamp.v.

Source glibc-tools/env.sh first. The harness warms the import cache, opens the
original file once and alternates an erroneous batch with a valid one. Both
batches change the first edited sentence so reload must replay the whole suffix.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

SCRIPTS = Path(__file__).resolve().parent
RQ = SCRIPTS / "glibc-tools/rq/rq"


def variants(source):
    start = source.index("  destruct (Z.eqb_spec o 1)", source.index("Lemma wp_getopt_clamp "))
    end = source.index("Qed.", start)
    branch = source[start:end]
    changes = [
        ("as [-> | Ho1]; close_br.", "as [-> | Hnotperm].\n  all: close_br."),
        ("[_ HK]", "[_ Htest]"), ('("HK" $!', '("Htest" $!'),
        ("[HK _]", "[Hskip _]"), ("Hs [HK]", "Hs [Hskip]"),
        ('("HK" with', '("Hskip" with'),
        ("split; [done|]. split; [eapply keeps_trans; [|exact Hk']; xkeep|]. "
         "split; [done|]. split; [lia|]. split; assumption.",
         "split; [exact Hp|].\n  split; [eapply keeps_trans; [|exact Hk']; xkeep|].\n"
         "  split; [reflexivity|].\n  split; [lia|].\n  split; assumption."),
    ]
    for old, new in changes:
        if branch.count(old) != 1:
            raise ValueError(f"Expected one occurrence of {old!r} in the last branch")
        branch = branch.replace(old, new)
    good = source[:start] + branch + source[end:]
    # The second continuation expects the original argv, not the permuted one.
    bad = good.replace("Hnotperm", "Hneq").replace("[Hskip _]", "[_ Hskip]")
    return {"error": bad, "valid": good}, 1 + bad[:bad.index('iApply ("Hskip"')].count("\n")


def measure(env, argv, error_line=None):
    t = time.monotonic_ns()
    run = subprocess.run([RQ, "--json", *argv], env=env, capture_output=True, text=True)
    wall = (time.monotonic_ns() - t) / 1e9
    if not run.stdout or run.returncode not in (0, 1):
        raise RuntimeError(run.stderr)
    reply = json.loads(run.stdout)
    expected = "error" if error_line else "done"
    failure = "iSpecialize: cannot instantiate"
    if argv[0] == "verify":
        if (run.returncode != int(bool(error_line)) or reply["ok"] != (expected == "done")
                or error_line and (f"line {error_line}," not in run.stderr or failure not in run.stderr)):
            raise RuntimeError(run.stderr or reply)
        return {"wall": wall, "kind": expected}, None
    stop = reply["stop"]
    if (stop["kind"] != expected or "restarted_for" in reply
            or error_line and (stop["range"]["line"] != error_line or failure not in stop["message"])
            or not error_line and reply.get("goals")):
        raise RuntimeError(stop)
    return {"wall": wall, "kind": stop["kind"], "reused": reply["reused"],
            "ran": len(reply["committed"])}, reply.get("session")


def direct(meta, file, error_line=None):
    """Use the exact flags and interface mirror of the session in a separate pass."""
    tree = Path(meta["tree"])
    mirror = Path(meta["flags"][-2]) / file.relative_to(tree)
    if mirror.resolve() != file.resolve():
        raise ValueError(f"{mirror} is not the expected source")
    with tempfile.TemporaryDirectory() as output:
        marker = Path(output) / file.with_suffix(".vok").name
        cmd = ["rocq", "c", "-vok", *meta["flags"], "-o", marker, mirror]
        t = time.monotonic_ns()
        run = subprocess.run(cmd, cwd=tree, capture_output=True, text=True)
        wall = (time.monotonic_ns() - t) / 1e9
    if (run.returncode != int(bool(error_line)) or error_line and (
            f"line {error_line}," not in run.stderr or "iSpecialize: cannot instantiate" not in run.stderr)):
        raise RuntimeError(run.stderr)
    return {"wall": wall, "kind": "error" if error_line else "done"}


def benchmark(work, model, rounds):
    tree = work / "glibc"
    shutil.copytree(SCRIPTS.parent / "glibc", tree)
    file = tree / "getopt/GetoptClamp.v"
    versions, line = variants(file.read_text())
    env = dict(os.environ, RQ_DIR=str(work / "sessions"), RQ_CACHE=str(work / "cache"))
    target = [file, "-R", model, "Nanofil", "-R", tree, "Glibc"]
    measure(env, ["verify", *target])  # Build interfaces before timing either path.
    results = {"trials": [], "source": hashlib.sha256(file.read_bytes()).hexdigest(),
               "rocq": subprocess.check_output(["rocq", "--version"], text=True).strip()}
    try:
        results["open"], sid = measure(env, ["open", *target])
        meta = json.loads((work / "sessions" / sid / "meta.json").read_text())
        for i in range(rounds):
            for j, (case, text) in enumerate(versions.items()):
                file.write_text(text)
                order = [["verify", *target], ["reload", sid]]
                if (i + j) % 2:
                    order.reverse()
                row = {"round": i, "case": case, "first": order[0][0]}
                for argv in order:
                    row[argv[0]], _ = measure(env, argv, line if case == "error" else None)
                if row["reload"]["ran"] < 10 or row["reload"]["reused"] < 1:
                    raise RuntimeError(f"Expected a batch after a reused prefix, got {row}")
                results["trials"].append(row)
                print(f"round {i} {case}: verify {row['verify']['wall']:.3f}s "
                      f"reload {row['reload']['wall']:.3f}s", flush=True)
    finally:
        # This temporary session directory is private even if open failed.
        subprocess.run([RQ, "stop", "all"], env=env, capture_output=True, check=True)
    for row in results["trials"]:
        case = row["case"]
        file.write_text(versions[case])
        row["direct"] = direct(meta, file, line if case == "error" else None)
        print(f"round {row['round']} {case}: direct {row['direct']['wall']:.3f}s", flush=True)
    for case in versions:
        group = [r for r in results["trials"] if r["case"] == case]
        print(case, "median wall seconds (direct, verify, reload)")
        print("  ", *(f"{statistics.median(r[k]['wall'] for r in group):.4f}"
                      for k in ("direct", "verify", "reload")))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", default=6, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    if not os.environ.get("PE_MODEL"):
        parser.error("Source nanofil/rocq/scripts/glibc-tools/env.sh first")
    with tempfile.TemporaryDirectory(prefix="rqiris-") as work:
        data = benchmark(Path(work), Path(os.environ["PE_MODEL"]).resolve(), args.rounds)
    args.output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
