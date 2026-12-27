#!/usr/bin/env python3
"""Compare incremental checking with fresh Rocq processes on identical saved edits."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

RQ = Path(__file__).resolve().parent / "glibc-tools/rq/rq"
# Rename an introduction to force replay of a real batch of tactics. Replace
# the last step with an ill-typed term, then repair just that step.
CASES = {
    "Amd64Checks": ("Stay", "  specialize (Good Half)."),
    "Amd64Compiled": ("Entry", "  exact (validated_guards"),
    "Amd64ReusedFunction": ("Lower", "    exact (allocated_reused_pointer_load_correct"),
}
HISTORY = ("Amd64ProcedureGuard", "Amd64ProcedureCompiled")


def edits(text, binder, last, early):
    before, proof, body = text.rpartition("\nProof.\n")
    if not proof or not body.rstrip().endswith("Qed.") or binder not in body.splitlines()[0]:
        raise ValueError(f"Could not find introduction of {binder} in the last proof")
    renamed = re.sub(rf"\b{binder}\b", binder + "Again", body)
    if renamed == body or renamed.count(last) != 1:
        raise ValueError(f"Expected a unique last step beginning with {last!r}")
    if early:
        # Force a replay from sentence one without changing the imports.
        before = "Local Definition rq_bench_prefix : True := I.\n" + before
    prefix = before + proof + renamed[:renamed.index(last)]
    broken = prefix + "  exact I.\nQed.\n"
    return [("open", text, None), ("batch_error", broken, 1 + prefix.count("\n")),
            ("repair", before + proof + renamed, None)]


def history(name, text):
    """Reconstruct consecutive saved edits to the two trace proofs, including mistakes."""
    def through(n):
        part = "".join(text.splitlines(keepends=True)[:n])
        if not part.endswith("Qed.\n"):
            raise ValueError(f"{name} no longer ends a proof on line {n}")
        return part

    if name == "Amd64ProcedureCompiled":
        site = through(75)
        return [("open", site.replace(" Amd64IR Amd64Flow", " Amd64Flow"), 51),
                ("import", site, None), ("compile", text, None)]

    trace = through(145)
    missing = (trace.replace("apply (earlier_silent 0);", "apply earlier_silent;")
               .replace("tail Split Unnamed. apply", "tail Split. apply")
               .replace("Next _ _ Split Unnamed).", "Next _ _ Split)."))
    before = missing.replace("tail Split _ j t Member.", "tail Split j t Member.")
    scope = text.replace("unfold first in Range. destruct (Jump initial tail Eq NoLabel j t InTr);",
                         "destruct (Jump initial tail Eq NoLabel j t InTr); fold first in *;")
    return [("open", through(75), None), ("trace", before, 118), ("binder", missing, 123),
            ("arguments", trace, None), ("scope", scope, 166), ("range", text, None)]


def timed(argv, env, cwd):
    t = time.perf_counter_ns()
    run = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True)
    wall = (time.perf_counter_ns() - t) / 1e9
    return run, wall


def series(engine, env, trial, paths, versions, early):
    result = {}
    sid = None
    try:
        for i, (state, source, bad_line) in enumerate(versions):
            trial.write_text(source)
            if engine == "fresh":
                cmd = ["rocq", "c", "-vok", "-q", "-w", "-rewrite-rw", *paths, trial]
            elif i == 0:
                cmd = [RQ, "open", "--vo", "--json", *paths, trial]
            else:
                cmd = [RQ, "reload", sid, "--json"]
            run, seconds = timed(cmd, env, trial.parent)
            row = {"wall": seconds}
            if engine == "fresh":
                outcome = run.returncode == 0
                if not outcome and f"line {bad_line}," not in run.stderr:
                    raise RuntimeError(run.stderr)
            else:
                if not run.stdout or run.returncode != 0:
                    raise RuntimeError(run.stderr)
                reply = json.loads(run.stdout)
                if i == 0:
                    sid = reply["session"]
                stop = reply["stop"]
                outcome = stop["kind"] == "done"
                if not outcome and (stop["kind"] != "error" or stop["range"]["line"] != bad_line
                                    or state == "batch_error" and stop["text"].strip() != "exact I."):
                    raise RuntimeError(stop)
                row.update(worker=reply["seconds"], reused=reply["reused"], ran=len(reply["committed"]))
                if state == "batch_error" and (row["ran"] < 5 or (row["reused"] == 0) != early):
                    raise RuntimeError(f"Unexpected replay for early={early}, got {row}")
                if state == "repair" and (row["ran"] < 2 or row["reused"] <= result["batch_error"]["reused"]):
                    raise RuntimeError(f"Expected the repaired proof to reuse the batch, got {row}")
            if outcome != (bad_line is None):
                raise RuntimeError(f"{engine} disagreed on {state}: {run.stderr}")
            result[state] = row
    finally:
        if sid:
            stopped, seconds = timed([RQ, "stop", sid], env, trial.parent)
            stopped.check_returncode()
            result["stop"] = {"wall": seconds}
    result["total"] = {"wall": sum(s["wall"] for s in result.values())}
    return result


def summarize(rows):
    for name in dict.fromkeys(r["module"] for r in rows):
        group = [r for r in rows if r["module"] == name]
        print(name, "median wall seconds (fresh, rq, ratio)", flush=True)
        for key in group[0]["fresh"]:
            fresh, warm = [statistics.median(r[e][key]["wall"] for r in group) for e in ("fresh", "rq")]
            print(f"  {key:14} {fresh:.4f}  {warm:.4f}  {fresh/warm:.2f}x", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend_build", type=Path, help="Nix nanofil-backend.backendBuild output")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--history", action="store_true", help="replay the saved AMD64 trace proof edits")
    mode.add_argument("--early", action="store_true", help="also change sentence one in the failing edit")
    parser.add_argument("--rounds", default=8, type=int)
    parser.add_argument("--output", required=True, type=Path, help="JSON file of all paired observations")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    root = args.backend_build.resolve() / "tree/rocq"
    observations = []
    data = {"rocq": subprocess.check_output(["rocq", "--version"], text=True).strip(),
            "backend": str(root), "early": args.early, "history": args.history,
            "sources": {}, "observations": observations}
    with tempfile.TemporaryDirectory(prefix="rqbench-") as work:
        trial = Path(work) / "Trial.v"
        env = dict(os.environ, RQ_DIR=str(Path(work) / "sessions"))
        paths = ["-R", root / "theories", "Nanofil", "-R", root / "backend", "Backend",
                 "-R", work, "Bench"]
        cases = {}
        for name in (HISTORY if args.history else CASES):
            source = (root / "backend" / (name + ".v")).read_text()
            data["sources"][name] = hashlib.sha256(source.encode()).hexdigest()
            cases[name] = (history(name, source) if args.history else edits(source, *CASES[name], args.early))
        if args.history:
            data["edits"] = {
                name: [{"phase": phase, "sha256": hashlib.sha256(text.encode()).hexdigest(),
                        "error_line": error} for phase, text, error in versions]
                for name, versions in cases.items()
            }
        # One untimed pair for each module warms executable and filesystem caches.
        for r in range(-1, args.rounds):
            names = list(cases)
            for k in range(len(names)):
                name = names[(k + r) % len(names)]
                order = ["fresh", "rq"] if (r + names.index(name) + int(args.history)) % 2 == 0 else ["rq", "fresh"]
                row = {"round": r, "module": name, "first": order[0]}
                for engine in order:
                    row[engine] = series(engine, env, trial, paths, cases[name], args.early)
                print(f"round {r:2}  {name}  fresh {row['fresh']['total']['wall']:.3f}s  "
                      f"rq {row['rq']['total']['wall']:.3f}s", flush=True)
                if r >= 0:
                    observations.append(row)
                    args.output.write_text(json.dumps(data, indent=2) + "\n")
    summarize(observations)


if __name__ == "__main__":
    main()
