#!/usr/bin/env python3
"""Replay the overlapping word moves and the edited listing with rq."""
import argparse
import ast
import json

from assembly_traces import ROCQ, assembly, evaluate

OUTPUT = ROCQ.parents[1] / "pages/word-moves/runs.js"
CASES = {
    "original": ("slide_code", 8192, 0),
    "edited": ("slide_edit", 8192, 0),
    "denied": ("slide_code", 8193, 0),
    "fault": ("slide_code", 8192, 8204),
}


# The observer returns all successful steps, even when the runner cannot
# produce a result. Read the pending operand in the final machine state.
def machine_query(code, address, hole):
    return f"""Eval vm_compute in (
      let s := sample_machine {address} {hole} in
      let code := {code} in
      let tr := Amd64LoopTrace.observe_at 64 sample_linkage sample_flags code 0 5 s in
      let event := fun pc v t =>
        map (fun e => match e with Access a width need =>
          ([Z.of_nat pc; a; width; match need with Read => 0 | Write => 1 end;
            get_reg S64 R11 t], sample_snapshot (bytes t))
        end) (observe_payload code pc v) in
      let fix history v xs :=
        match xs with
        | [] => []
        | (i,t) :: rest => event (Z.to_nat i) v t ++ history t rest
        end in
      let pending := match first_blocked 64 sample_linkage sample_flags patch_entry code s with
        | Some (_,pc) => let v := Amd64ProcedureFlow.state_after s tr in event pc v v
        | None => []
        end in
      let outcome := match sample_run code {address} {hole} with
        | Some (Returned target,_,_) => [target]
        | Some (AccessFailure,t,_) => [get_reg S64 RDI t; get_reg S64 RSI t; get_reg S64 RDX t]
        | _ => []
        end in
      (outcome,history s tr,pending))."""


def compute():
    queries = [
        f'Eval vm_compute in (map (fun l => String.concat "" (line_parts l []))'
        f' (firstn 12 (skipn 27 {code}))).' for code in ("slide_code", "slide_edit")
    ]
    queries.append("""Eval vm_compute in (
      map (fun i =>
        let st := move_all 8192 (BufferState sample_memory 0) (firstn i slide_moves) in
        (buffer_word st,sample_snapshot (m_bytes (buffer_mem st))))
      (seq 0 (S (List.length slide_moves)))).""")
    queries.append("""Eval vm_compute in (
      map (fun m => [displacement m; match direction m with Read => 0 | Write => 1 end])
        slide_moves).""")
    queries.extend(machine_query(*args) for args in CASES.values())
    values = evaluate("Amd64MovesExample.v", queries)
    original, edited = map(assembly, values[:2])
    if len(original) != 12 or edited != [original[0], "movq %r11, (%rax)", *original[2:]]:
        raise ValueError("Check the assembly and the one-instruction edit")
    ir, moves, *replays = (ast.literal_eval(v.replace(";", ",")) for v in values[2:])
    if moves != [[0, 0], [1, 1], [8, 0], [0, 1], [2, 0], [8, 1]]:
        raise ValueError("The copy example changed")
    if len(ir) != len(moves) + 1 or ir[0][1] != list(range(16)):
        raise ValueError("The IR input changed")
    data = {"initial": ir[0][1], "ir": [], "runs": {}}

    def state(word, memory):
        if len(memory) != 16 or not all(0 <= b < 256 for b in memory):
            raise ValueError("Invalid buffer contents")
        return {"word": list(word.to_bytes(8, "little")), "memory": memory}

    for (offset, write), (word, memory) in zip(moves, ir[1:], strict=True):
        data["ir"].append(dict(offset=offset, write=bool(write), **state(word, memory)))

    for (name, (_, address, hole)), (out, steps, pending) in zip(CASES.items(), replays, strict=True):
        if (len(steps), len(pending), out) != {
            "original": (6, 0, [16384]),
            "edited": (6, 0, [16384]),
            "denied": (0, 0, [8193, 8192, 12352]),
            "fault": (2, 1, []),
        }[name]:
            raise ValueError(f"{name}: the stopping point changed")
        lines = edited if name == "edited" else original
        frames = []
        for i, ((pc, addr, width, write, word), memory) in enumerate(steps + pending):
            is_edit = name == "edited" and i == 0
            offset, expected = moves[i]
            if [pc, addr, width, write] != [28 + 2*i, address + offset, 8, expected ^ is_edit]:
                raise ValueError(f"{name}: unexpected operand at line {pc}")
            if name != "edited" and i < len(steps) and (word, memory) != ir[i+1]:
                raise ValueError(f"{name}: the machine disagrees with the IR at line {pc}")
            if i == len(steps) and (word, memory) != ir[i]:
                raise ValueError("An incomplete access changed the buffer or the register")
            frames.append(dict(pc=pc, asm=lines[2*i:2*i+2], offset=offset, write=bool(write),
                               pending=i == len(steps), **state(word, memory)))
        data["runs"][name] = dict(address=address, hole=hole - 8192 if hole else None,
                                 result=out, steps=frames)
    different = [i for i, (x, y) in enumerate(zip(ir[-1][1],
                 data["runs"]["edited"]["steps"][-1]["memory"], strict=True)) if x != y]
    if different != [0, 14]:
        raise ValueError("The two results now differ in other bytes")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the checked-in replay")
    args = parser.parse_args()
    data = compute()
    text = ("// Generated by nanofil/rocq/scripts/word-moves-traces.py.\n"
            + "window.wordMoves = " + json.dumps(data, separators=(",", ":")) + ";\n")
    if args.check:
        if OUTPUT.read_text() != text:
            raise SystemExit(f"{OUTPUT} needs regeneration")
        print("The IR states and all four machine runs match Rocq")
    else:
        OUTPUT.write_text(text)


if __name__ == "__main__":
    main()
