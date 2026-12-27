#!/usr/bin/env python3
"""Replay the aligned guard and the complete read_back procedure for the GIMSO article."""
import argparse
import ast
import json
from pathlib import Path
import subprocess

from assembly_traces import ROCQ, assembly, evaluate

OUTPUT = ROCQ.parents[1] / "pages/gimso/traces.js"


def compute():
    queries = [
        f'Eval vm_compute in (map (fun l => String.concat "" (line_parts l [])) {lines}).'
        for lines in ("next_lines", "back_lines", "guard_without_lower", "back_move")
    ]
    original = "next_lines ++ back_lines"
    edited = "next_lines ++ firstn 2 back_lines ++ guard_without_lower ++ back_move"
    for code, inside in ((program, arg) for program in (original, edited) for arg in ("true", "false")):
        queries.append(f"""Eval vm_compute in (
          let code := {code} in
          map (fun n =>
            match run_flow no_helpers (fun _ _ => false) (firstn n code) (half_state {inside}) with
            | Some (target,t,[]) =>
                Some (target, [get_reg S64 RAX t; get_reg S64 RCX t;
                   get_reg S64 R10 t; get_reg S64 R11 t; get_reg S64 RDX t;
                   if flags t SF then 1 else 0; if flags t OF then 1 else 0])
            | _ => None
            end) (seq 0 (S (List.length code)))).""")
    values = evaluate("Amd64GimsoExamples.v", queries)
    first, second, altered, load = map(assembly, values[:4])
    runs = [ast.literal_eval(v.replace("Some ", "").replace(";", ",")) for v in values[4:]]
    lines = first + second
    if len(first) != 14 or second[4:] != altered + load or len(lines) != 23:
        raise ValueError("The half check moved. Review the labels and diagrams.")
    checkpoints = {1: "leaq 8(%r10), %rax", 7: "movq -16(%rcx), %rdx",
                   14: "movq (%rax), %r11", 15: "movq %r10, %rax",
                   17: "cmpq %rcx, %rax", 18: "jl .Lread_back..fail.8.0.8",
                   19: "testb $4, -2(%rcx)", 21: "testb $7, %al", 23: "movq (%rax), %r10"}
    for i, line in checkpoints.items():
        if line != lines[i - 1]:
            raise ValueError(f"Line {i} changed. Review the explanation.")
    for i, states in enumerate(runs):
        if len(states) != (24 if i < 2 else 22) or None in states:
            raise ValueError("Rocq could not execute a prefix")
        failure = lines[17].split()[1]
        for j, (target, registers) in enumerate(states):
            if target != (failure if i == 1 and j >= 18 else None):
                raise ValueError("Unexpected branch")
            if target and j > 18 and states[j] != states[j - 1]:
                raise ValueError("A skipped instruction changed the machine")
            if len(registers) != 7 or max(registers) >= 2**53:
                raise ValueError("Unexpected register value")
        if states[-1][1][2:4] != ([37, 95], [8184, 37], [37, 95], [0, 37])[i]:
            raise ValueError("Unexpected load result")
    return {"lines": lines, "runs": runs}


def procedure(backend):
    cases = [(8192, 2048), (8184, 2048), (8200, 2048), (8192, 4032)]
    # Ask for bytes so that quotes in .section and .string survive the printer.
    code = """Eval vm_compute in (map (fun l =>
      map Ascii.nat_of_ascii (String.list_ascii_of_string (String.concat "" (line_parts l []))))
      read_back_code)."""
    raw, *runs = evaluate("Amd64ProcedureExamples.v", [
        code, *(f"Eval vm_compute in (read_back_trace {p} {limit})." for p, limit in cases)
    ])
    emitted = b"".join(bytes(row) for row in ast.literal_eval(raw.replace("%nat", "").replace(";", ",")))
    if backend:
        ir = ROCQ / "backend/tests/read-back.ir"
        actual = subprocess.check_output([backend, "compile-allocated", "--checks=combined", ir])
        if actual != emitted + b'\t.section .note.GNU-stack,"",@progbits\n':
            raise ValueError(f"{backend} disagrees with Rocq on {ir}")
        print(f"All {len(emitted.splitlines())} assembly lines match the extracted compiler")
    lines = [line.strip() for line in emitted.decode().splitlines()]
    if lines[4] != "pizlonatedFIP1066_read_back:" or lines[53] != "ud2":
        raise ValueError("The procedure moved. Check the listing.")
    traces = []
    for i, raw in enumerate(runs):
        events = ast.literal_eval(raw.replace(";", ","))
        offsets = [event[0] for event in events]
        if offsets[0] != 5 or offsets[-1] != (36, 52, 52, 9)[i] or offsets != sorted(set(offsets)):
            raise ValueError("Unexpected control flow in the procedure")
        for event in events:
            if len(event) != 15 or not 5 <= event[0] <= 52 or min(event) < 0 or max(event) >= 2**53:
                raise ValueError("Unrepresentable trace event")
        loads = [events[j - 1][3] for j, k in enumerate(offsets) if lines[k].startswith("movq (%rax),")]
        if loads != ([8200, 8192], [8192], [], [])[i]:
            raise ValueError("Unexpected payload reads")
        p, limit = cases[i]
        traces.append({"p": p, "limit": limit, "events": events})
    return {"lines": lines[:54], "traces": traces}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the saved data without writing it")
    parser.add_argument("--backend", help="also check the full assembly against this nanofil-backend binary")
    args = parser.parse_args()
    data = compute()
    text = "// Generated by nanofil/rocq/scripts/gimso-traces.py from the two Rocq examples.\n"
    text += "const checks = {\n  lines: " + json.dumps(data["lines"], indent=2) + ",\n  runs: [\n"
    for run in data["runs"]:
        text += "    [\n" + "".join("      " + json.dumps(row) + ",\n" for row in run) + "    ],\n"
    text += "  ]\n};\n"
    call = procedure(args.backend)
    text += "const procedure = {\n  lines: " + json.dumps(call["lines"], indent=2) + ",\n  traces: [\n"
    for trace in call["traces"]:
        text += f'    {{p: {trace["p"]}, limit: {trace["limit"]}, events: [\n'
        text += "".join("      " + json.dumps(row) + ",\n" for row in trace["events"])
        text += "    ]},\n"
    text += "  ]\n};\n"
    if args.check:
        if OUTPUT.read_text() != text:
            raise SystemExit(f"{OUTPUT} is stale. Run {Path(__file__).name} again.")
    else:
        OUTPUT.write_text(text)
    print(f"{OUTPUT} matches the original and altered guards and all four procedure traces")


if __name__ == "__main__":
    main()
