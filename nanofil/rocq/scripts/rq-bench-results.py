#!/usr/bin/env python3
"""Combine the two backend runs and the Iris run into a CSV of wall seconds."""
import argparse
import csv
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("late", "early", "iris"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    late, early, iris = (json.loads(p.read_text()) for p in (args.late, args.early, args.iris))
    if late.get("early", False) or not early["early"] or late["sources"] != early["sources"]:
        parser.error("Use a late and then an early run of the same backend")
    if len({r["rocq"] for r in (late, early, iris)}) != 1:
        parser.error("Use the same Rocq version for all runs")
    out = csv.writer(sys.stdout, lineterminator="\n")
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
