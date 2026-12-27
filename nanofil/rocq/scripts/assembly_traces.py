"""Evaluate closed examples in one rq session for the assembly explainers."""
import ast
import json
from pathlib import Path
import subprocess

ROCQ = Path(__file__).resolve().parents[1]
RQ = ROCQ / "scripts/glibc-tools/rq/rq"


def rq(*args, source=None):
    cmd = [RQ, *args, "--json"]
    result = subprocess.run(cmd, input=source, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout or f"rq {args[0]} failed")
    return json.loads(result.stdout)


def evaluate(module, queries, *, component="backend"):
    loaded = rq("open", ROCQ / component / module)
    session = loaded["session"]
    try:
        # In JSON mode rq can return a successful process status after a tactic error.
        if loaded["stop"]["kind"] != "done":
            raise ValueError(f"{module} did not load: {loaded['stop']}")
        commands = ["Set Printing Width 200000.", "Set Printing Depth 10000.", *queries]
        result = rq("step", session, "-f", "-", source="\n".join(commands))
    finally:
        subprocess.run([RQ, "stop", session], stdout=subprocess.DEVNULL, check=True)
    if result["stop"]["kind"] != "done":
        raise ValueError(f"{module} could not replay the traces: {result['stop']}")
    values = [msg["text"].strip()[1:].rsplit("\n", 1)[0].strip()
              for msg in result["messages"] if msg["text"].strip().startswith("=")]
    if len(values) != len(queries):
        raise ValueError(f"{module} gave {len(values)} answers to {len(queries)} queries")
    return values


def assembly(value):
    return [line.strip() for line in json.loads(value.replace("; ", ", "), strict=False)]


def compiled_traces(module, listing, queries, backend, fixture):
    """Fetch the assembly piece and optionally compare every byte with the CLI."""
    # Ask for bytes so that quotes in .section and .string survive the printer.
    code = f"""Eval vm_compute in (map (fun l =>
      map Ascii.nat_of_ascii (String.list_ascii_of_string (String.concat "" (line_parts l []))))
      {listing})."""
    raw, *runs = evaluate(module, [code, *queries])
    emitted = b"".join(bytes(row) for row in ast.literal_eval(raw.replace("%nat", "").replace(";", ",")))
    if backend:
        ir = ROCQ / "backend/tests" / fixture
        actual = subprocess.check_output([backend, "compile-allocated", "--checks=combined", ir])
        if actual != emitted + b'\t.section .note.GNU-stack,"",@progbits\n':
            raise ValueError(f"{backend} disagrees with Rocq on {ir}")
        print(f"All {len(emitted.splitlines())} assembly lines match the extracted compiler")
    lines = [line.strip() for line in emitted.decode().splitlines()]
    return lines, [ast.literal_eval(run.replace(";", ",")) for run in runs]
