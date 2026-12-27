"""Evaluate closed examples in one rq session for the assembly explainers."""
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


def evaluate(module, queries):
    session = rq("open", ROCQ / "backend" / module)["session"]
    try:
        commands = ["Set Printing Width 200000.", "Set Printing Depth 10000.", *queries]
        result = rq("step", session, "-f", "-", source="\n".join(commands))
    finally:
        subprocess.run([RQ, "stop", session], stdout=subprocess.DEVNULL, check=True)
    values = [msg["text"].strip()[1:].rsplit("\n", 1)[0].strip()
              for msg in result["messages"] if msg["text"].strip().startswith("=")]
    if len(values) != len(queries):
        raise ValueError(f"{module} gave {len(values)} answers to {len(queries)} queries")
    return values


def assembly(value):
    return [line.strip() for line in json.loads(value.replace("; ", ", "), strict=False)]
