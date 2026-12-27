#!/usr/bin/env python3
"""Regenerate the checked-access explainer with the repository's rq tool.

Run this script in the proof shell. Pass --check to compare the saved
traces with Rocq without writing anything. Each step is an observation
of run_flow on a prefix. The browser only chooses a run and a step.
"""
import argparse
import ast
from itertools import product
import json
from pathlib import Path
import subprocess

ROCQ = Path(__file__).resolve().parents[1]
RQ = ROCQ / "scripts/glibc-tools/rq/rq"
SOURCE = ROCQ / "backend/Amd64Walkthrough.v"
OUTPUT = ROCQ.parents[1] / "pages/checked-access/traces.js"
CASES = ["InBounds", "PastEnd", "Misaligned", "NoLower", "ReadOnly", "AfterFree"]


def rq(*args, source=None):
    cmd = [RQ, *args, "--json"]
    result = subprocess.run(cmd, input=source, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout or f"rq {args[0]} failed")
    return json.loads(result.stdout)


def compute():
    # Keep one session. We ask the actual assembly printer for the lines
    # and the prefix evaluator for the states of the same fragment.
    session = rq("open", SOURCE)["session"]
    try:
        queries = [
            "Set Printing Width 200000.",
            "Set Printing Depth 10000.",
            'Eval vm_compute in (map (fun l => String.concat "" (line_parts l [])) walkthrough_code).',
        ]
        for where, present, marking in product(CASES, ("false", "true"), ("false", "true")):
            args = f"{where} {present} {marking}"
            queries.append(f"""Eval vm_compute in (
              let b := bytes (example_input {args}) in
              let word := read_at S64 b in
              ([word 4088; word 4032; word 8176; read_at S8 b 8190; word 4080; word 4040],
               displayed_run {args})).""")
        result = rq("step", session, "-f", "-", source="\n".join(queries))
    finally:
        subprocess.run([RQ, "stop", session], stdout=subprocess.DEVNULL, check=True)
    # The only output types are lists, tuples, numbers, options and ASCII
    # strings. Parse data literals without executing any of the text.
    values = [msg["text"].strip()[1:].rsplit("\n", 1)[0].strip()
              for msg in result["messages"] if msg["text"].strip().startswith("=")]
    if len(values) != len(queries) - 2:
        raise ValueError("Missing or unexpected Rocq output")
    lines = [line.strip() for line in json.loads(values[0].replace("; ", ", "), strict=False)]
    runs = {where: [] for where in CASES}
    for i, value in enumerate(values[1:]):
        where = CASES[i // 4]
        inputs, states = ast.literal_eval(value.replace("Some ", "").replace(";", ","))
        runs[where].append(compact(lines, inputs, states))
    return lines, runs


def compact(lines, inputs, states):
    """Keep the original line numbers, dropping labels and skipped lines."""
    if len(states) != len(lines) + 1 or None in states:
        raise ValueError("The model failed to execute an assembly prefix")
    steps = []
    calls = []
    previous = None
    for i, (target, words, trace) in enumerate(states):
        if previous is None and (i == 0 or not lines[i - 1].endswith(":")):
            if len(words) != 12 or max(words) >= 2**53:
                raise ValueError("Unexpected machine view or inexact JavaScript number")
            steps.append([i, target, words])
            if trace != calls:
                if trace[:-1] != calls:
                    raise ValueError("Expected at most one call per instruction")
                steps[-1].append(trace[-1])
                calls = trace
        elif trace != calls or words != states[i - 1][1]:
            raise ValueError("A skipped instruction changed the observed state")
        previous = target
    return {"inputs": inputs, "steps": steps}


def check_captions(lines, runs):
    """Stop if the emitter moved a checkpoint described in the article."""
    checkpoints = {
        11: "ja .Lf..fail.8.1.8",
        13: "jnz .Lf..fail.8.1.8",
        15: "jnz .Lf..fail.8.1.8",
        22: "call filc_object_ensure_aux_ptr_outline@PLT",
        25: "movq %rdx, -40(%rbp)",
        31: "je .Lf.start..0.nobarrier",
        33: "call filc_store_barrier_for_lower_slow@PLT",
        42: "movq %rsi, (%rdx,%r8)",
        43: "movq %r9, (%rax)",
        63: "movq (%rdx,%rsi), %rsi",
        75: "movq %rcx, -48(%rbp)",
    }
    for i, op in checkpoints.items():
        if lines[i - 1] != op:
            raise ValueError(f"Line {i} changed. Review the walkthrough captions.")
    for where, end in zip(CASES, (75, 11, 15, 4, 13, 11), strict=True):
        for run in runs[where]:
            if run["steps"][-1][0] != end:
                raise ValueError(f"Unexpected last instruction for {where}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    lines, runs = compute()
    check_captions(lines, runs)
    text = "// Generated by nanofil/rocq/scripts/access-traces.py from Amd64Walkthrough.v.\n"
    text += "const accessLines = " + json.dumps(lines, indent=2) + ";\n"
    text += "const accessRuns = {\n"
    for where, group in runs.items():
        text += f"  {where}: [\n"
        for run in group:
            text += "    " + json.dumps(run, separators=(",", ":")) + ",\n"
        text += "  ],\n"
    text += "};\n"
    if args.check:
        if OUTPUT.read_text() != text:
            raise SystemExit(f"{OUTPUT} is stale. Run {Path(__file__).name} again.")
    else:
        OUTPUT.write_text(text)
    print(f"{OUTPUT.name} matches {len(lines)} assembly lines and {sum(map(len, runs.values()))} executions")


if __name__ == "__main__":
    main()
