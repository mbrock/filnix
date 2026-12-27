#!/usr/bin/env python3
"""Write a CSV of wall seconds from the three benchmark runs or a proof history replay."""
import argparse
import csv
import json
from pathlib import Path
import sys


def history_csv(out, data):
    out.writerow("run module fresh_first edit ok sha256 fresh rq committed reused worker "
                 "stop error_line stop_line".split())
    for r in data["observations"]:
        versions = data["edits"][r["module"]]
        for i, version in enumerate(versions):
            phase = version["phase"]
            fresh, rq = r["fresh"][phase], r["rq"][phase]
            stop = r["rq"]["stop"]["wall"] if i == len(versions) - 1 else ""
            # The runner has checked both diagnostics against this source line.
            error = version["error_line"]
            out.writerow((r["round"], r["module"], r["first"] == "fresh", i, int(error is None),
                          version["sha256"], fresh["wall"], rq["wall"], rq["ran"], rq["reused"],
                          rq["worker"], stop, error, error))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path, help="late early iris, or one history replay")
    args = parser.parse_args()
    runs = [json.loads(p.read_text()) for p in args.files]
    out = csv.writer(sys.stdout, lineterminator="\n")
    if len(runs) == 1 and runs[0].get("history"):
        history_csv(out, runs[0])
        return
    if len(runs) != 3 or any(r.get("history") for r in runs):
        parser.error("Use a history replay on its own or the late, early and Iris runs together")
    late, early, iris = runs
    if late.get("early", False) or not early["early"] or late["sources"] != early["sources"]:
        parser.error("Use a late and then an early run of the same backend")
    if len({r["rocq"] for r in (late, early, iris)}) != 1:
        parser.error("Use the same Rocq version for all runs")
    out.writerow(("edit", "file", "trial", "first", "phase", "direct_s", "session_s",
                  "verify_s", "reused", "committed"))
    for edit, run in (("late", late), ("early", early)):
        for r in run["observations"]:
            for phase in ("open", "batch_error", "repair", "stop"):
                fresh = r["fresh"].get(phase, {})
                session = r["rq"][phase]
                out.writerow((edit, r["module"], 1 + r["round"], r["first"], phase,
                              fresh.get("wall", ""), session["wall"], "",
                              session.get("reused", ""), session.get("ran", "")))
    first = iris["open"]
    out.writerow(("iris", "GetoptClamp", 0, "rq", "open", "", first["wall"], "",
                  first["reused"], first["ran"]))
    for r in iris["trials"]:
        reload = r["reload"]
        out.writerow(("iris", "GetoptClamp", 1 + r["round"], r["first"], r["case"],
                      r["direct"]["wall"], reload["wall"], r["verify"]["wall"],
                      reload["reused"], reload["ran"]))


if __name__ == "__main__":
    main()
