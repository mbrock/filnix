#!/usr/bin/env python3
"""Replay the batches submitted by agents with both fresh Rocq and a persistent worker."""
import argparse
from collections import defaultdict
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

RQ = Path(__file__).resolve().parent / "glibc-tools/rq/rq"
FIELDS = ("round task condition attempt fresh_first verdict sha256 "
          "fresh_s rq_s stop_s reused committed fresh_line rq_line").split()


def task_source(case, backend):
    name = case["module"]
    initial = (backend / (name + ".v")).read_text() if name else ""
    return initial + "".join(case["task"])


def versions(case, backend, arm):
    """Apply the line replacements in order. Never time a different source by mistake."""
    lines = task_source(case, backend).splitlines(keepends=True)
    for edit in case[arm]:
        lines = lines[:edit["keep"]] + edit["append"] + lines[len(lines) - edit["tail"]:]
        source = "".join(lines)
        actual = hashlib.sha256(source.encode()).hexdigest()
        if actual != edit["sha256"]:
            raise ValueError(f"Different source for {case['module']}, got {actual}")
        yield source, edit["outcome"], actual


def timed(command, work, env, limit, cancel=None):
    start = time.perf_counter_ns()
    capped = False
    with subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as p:
        try:
            stdout, stderr = p.communicate(timeout=limit)
        except subprocess.TimeoutExpired:
            capped = True
            if cancel is None:
                p.send_signal(signal.SIGINT)
            else:
                subprocess.run([RQ, "cancel", cancel], cwd=work, env=env, check=True,
                               capture_output=True, timeout=10)
            try:
                stdout, stderr = p.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.communicate()
                raise
    seconds = (time.perf_counter_ns() - start) / 1e9
    return p.returncode, stdout, stderr, seconds, capped


def series(engine, root, inputs, rows, limit):
    with tempfile.TemporaryDirectory(prefix="rq-agents-") as directory:
        work = Path(directory)
        env = dict(os.environ, RQ_DIR=str(work / "workers"))
        paths = ["-R", root / "theories", "Nanofil", "-R", root / "backend", "Backend",
                 "-R", work, "Bench"]
        trial = work / "Trial.v"
        sid = "R1"
        try:
            for i, ((source, expected, _), row) in enumerate(zip(inputs, rows)):
                trial.write_text(source)
                if engine == "fresh":
                    cmd = ["rocq", "c", "-vok", "-q", "-w", "-rewrite-rw", *paths, trial]
                    rc, _, err, seconds, capped = timed(cmd, work, env, limit)
                    verdict = "interrupted" if capped else "error" if rc else "ok"
                    if rc:
                        match = re.search(r'File "[^"]*Trial.v", line (\d+),', err)
                        if match:
                            row["fresh_line"] = int(match[1])
                        elif not capped:
                            raise RuntimeError(err)
                    row["fresh_s"] = seconds
                else:
                    cmd = ([RQ, "reload", sid, "--json"] if i else
                           [RQ, "open", "--vo", "--json", *paths, trial])
                    rc, out, err, seconds, capped = timed(cmd, work, env, limit, sid)
                    if rc:
                        raise RuntimeError(err)
                    reply = json.loads(out)
                    sid = reply.get("session", sid)
                    stop = reply["stop"]
                    verdict = stop["kind"]
                    if verdict == "done":
                        verdict = "open" if reply["goals"] else "ok"
                    elif "range" in stop:
                        row["rq_line"] = stop["range"]["line"]
                    row.update(rq_s=seconds, committed=len(reply["committed"]), reused=reply["reused"])
                if verdict != expected or capped != (expected == "interrupted"):
                    raise RuntimeError(f"{engine} check {i + 1} expected {expected}, got {verdict}. {err}")
        finally:
            if engine == "rq":
                rc, _, err, seconds, capped = timed([RQ, "stop", sid], work, env, limit)
                if rc or capped:
                    raise RuntimeError(err)
                rows[-1]["stop_s"] = seconds


def summarize(trials, replay):
    """Compare whole sessions, retaining failed attempts and cancellation time."""
    expected = defaultdict(list)
    with trials.open() as stream:
        for row in csv.DictReader(stream):
            key = row["task"], row["condition"]
            steps = expected[key]
            if int(row["attempt"]) != len(steps) + 1 or (steps and steps[-1][0] == "ok"):
                raise ValueError(f"Bad attempt order for {key}")
            steps.append((row["verdict"], row["sha256"]))
    if not expected or any(steps[-1][0] != "ok" for steps in expected.values()):
        raise ValueError("Expected complete agent histories")
    for arm in ("reuse", "restart"):
        counts = [len(v) for (_, a), v in expected.items() if a == arm]
        print(f"{arm}: {len(counts)} solved, {counts.count(1)} first try, {sum(counts)} checks")

    runs = defaultdict(list)
    with replay.open() as stream:
        for row in csv.DictReader(stream):
            key = row["task"], row["condition"]
            rows = runs[int(row["round"]), key]
            if int(row["attempt"]) != len(rows) + 1:
                raise ValueError(f"Bad replay order for {key}")
            if row["verdict"] != "ok" and (not row["fresh_line"] or row["fresh_line"] != row["rq_line"]):
                raise ValueError(f"Different or missing error locations for {key}")
            if bool(row["stop_s"]) != (row["verdict"] == "ok"):
                raise ValueError(f"Missing or misplaced shutdown for {key}")
            rows.append(row)
    rounds = {r for r, _ in runs}
    if not rounds or set(runs) != {(r, k) for r in rounds for k in expected}:
        raise ValueError("Expected a complete set of replays in each round")
    totals = defaultdict(list)
    for (_, key), rows in runs.items():
        if [(row["verdict"], row["sha256"]) for row in rows] != expected[key]:
            raise ValueError(f"Replay differs from live checks for {key}")
        fresh = sum(float(row["fresh_s"]) for row in rows)
        rq = sum(float(row["rq_s"]) for row in rows) + float(rows[-1]["stop_s"])
        if not all(math.isfinite(x) and x > 0 for x in (fresh, rq)):
            raise ValueError(f"Invalid times for {key}")
        for group in ("one check" if len(rows) == 1 else "multiple checks", "all"):
            totals[group].append((fresh, rq))
    for group, pairs in totals.items():
        fresh, rq = map(sum, zip(*pairs))
        wins = sum(r < f for f, r in pairs)
        print(f"{group}: {fresh:.2f} s fresh, {rq:.2f} s rq, "
              f"{1 - rq / fresh:.1%} saved, rq faster in {wins}/{len(pairs)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    if sys.argv[1:2] == ["--summary"]:
        parser.add_argument("--summary", nargs=2, type=Path, metavar=("AGENTS_CSV", "REPLAY_CSV"))
        summarize(*parser.parse_args().summary)
        return
    parser.epilog = "Use --summary agents.csv replay.csv to check and summarize existing timings."
    parser.add_argument("build", type=Path, help="Nix backendBuild with full .vo files")
    parser.add_argument("edits", type=Path, help="trusted attempts.json from the Filnix experiment")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.rounds < 1 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("Use a positive number of rounds and a positive timeout")
    root = args.build.resolve() / "tree/rocq"
    data = json.loads(args.edits.read_text())
    histories = [(task, arm, list(versions(case, root / "backend", arm)))
                 for task, case in data.items() for arm in ("reuse", "restart")]
    with args.output.open("w") as stream:
        writer = csv.DictWriter(stream, FIELDS, lineterminator="\n")
        writer.writeheader()
        for r in range(args.rounds + 1):
            order = histories if r % 2 else list(reversed(histories))
            for task, arm, inputs in order:
                fresh = (r % 2 == 1) == (arm == "reuse")
                rows = [dict(round=r, task=task, condition=arm, attempt=i, fresh_first=int(fresh),
                             verdict=outcome, sha256=digest)
                        for i, (_, outcome, digest) in enumerate(inputs, 1)]
                for engine in (("fresh", "rq") if fresh else ("rq", "fresh")):
                    series(engine, root, inputs, rows, args.timeout)
                for row in rows:
                    if row["verdict"] == "error" and row.get("fresh_line") != row.get("rq_line"):
                        raise RuntimeError(f"Different diagnostics for {row}")
                print(r, task, arm, len(rows), file=sys.stderr, flush=True)
                if r:
                    writer.writerows(rows)
                    stream.flush()


if __name__ == "__main__":
    main()
