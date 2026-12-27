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

from assembly_traces import ROCQ, assembly, compiled_traces, evaluate

OUTPUT = ROCQ.parents[1] / "pages/checked-access/traces.js"
CASES = ["InBounds", "PastEnd", "Misaligned", "NoLower", "ReadOnly", "AfterFree"]


def compute():
    queries = ['Eval vm_compute in (map (fun l => String.concat "" (line_parts l [])) walkthrough_code).']
    for where, present, marking in product(CASES, ("false", "true"), ("false", "true")):
        args = f"{where} {present} {marking}"
        queries.append(f"""Eval vm_compute in (
          let b := bytes (example_input {args}) in
          let word := read_at S64 b in
          ([word 4088; word 4032; word 8176; read_at S8 b 8190; word 4080; word 4040],
           displayed_run {args})).""")
    values = evaluate("Amd64Walkthrough.v", queries)
    lines = assembly(values[0])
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


def pointer_calls(backend):
    """Keep the caller-visible transfers, helper calls and outcome of each full call."""
    cases = [(8200, 24576, 8200, 12288, 0), (8200, 24576, 8200, 0, 1),
             (8208, 24576, 8200, 0, 1), (8200, 24576, 8193, 0, 1), (8200, 0, 8200, 12288, 1)]
    queries = [f"Eval vm_compute in ({view} {' '.join(map(str, args))})." for args in cases
               for view in ("trip_trace", "trip_access_trace")]
    lines, answers = compiled_traces("Amd64ProcedureTripTrace.v", "trip_code", queries,
                                     backend, "round-trip.ir")
    result = []
    for i, (events, moves) in enumerate(zip(answers[::2], answers[1::2], strict=True)):
        if not events or any(len(event) != 23 for event in events):
            raise ValueError("Missing or incomplete procedure trace")
        last = events[-1]
        returned = lines[last[0]] == "ret"
        if returned != (i < 2) or (not returned and lines[last[0]] != "call filc_optimized_access_check_fail@PLT"):
            raise ValueError("The procedure did not reach the expected exit")
        if [m[0] for m in moves] != [69, 70, 90, 99, 114][:(5, 5, 0, 2, 4)[i]]:
            raise ValueError("Check the caption for the changed transfer order")
        calls = [lines[row[0]] for row in events[:-1] if lines[row[0]].startswith("call ")]
        if len(calls) != (0, 2, 0, 2, 0)[i]:
            raise ValueError("Unexpected helper calls")
        result.append({"inputs": cases[i], "calls": calls, "steps": len(events),
                       "moves": [m + [lines[m[0]]] for m in moves],
                       "result": last[5] if returned else None, "bad": None if returned else last[6:8]})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--backend", help="compare the pointer procedure with this nanofil-backend binary")
    args = parser.parse_args()
    lines, runs = compute()
    check_captions(lines, runs)
    text = "// Generated by nanofil/rocq/scripts/access-traces.py from the Rocq walkthrough and procedure.\n"
    text += "const accessLines = " + json.dumps(lines, indent=2) + ";\n"
    text += "const accessRuns = {\n"
    for where, group in runs.items():
        text += f"  {where}: [\n"
        for run in group:
            text += "    " + json.dumps(run, separators=(",", ":")) + ",\n"
        text += "  ],\n"
    text += "};\n"
    calls = pointer_calls(args.backend)
    text += "const pointerCalls = [\n" + "".join("  " + json.dumps(call) + ",\n" for call in calls) + "];\n"
    if args.check:
        if OUTPUT.read_text() != text:
            raise SystemExit(f"{OUTPUT} is stale. Run {Path(__file__).name} again.")
    else:
        OUTPUT.write_text(text)
    print(f"{OUTPUT.name} matches {len(lines)} assembly lines and {sum(map(len, runs.values()))} executions, plus {len(calls)} complete calls")


if __name__ == "__main__":
    main()
