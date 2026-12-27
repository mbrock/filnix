#!/usr/bin/env python3
"""Prepare a fresh agent task with the same ./check interface in both conditions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
RQ = HERE.parent / "glibc-tools/rq/rq"


def prepare(args):
    root = args.build.resolve() / "tree/rocq"
    case = json.loads(args.edits.read_text())[args.task]
    name = case["module"]
    prefix = (root / "backend" / (name + ".v")).read_text() if name else ""
    if not (root / "backend/Amd64LoopAttempt.vo").is_file():
        raise FileNotFoundError(f"Missing compiled imports under {root}")
    work = args.output.resolve()
    work.mkdir(parents=True)
    (work / "Trial.v").write_text(prefix + "".join(case["task"]))
    config = dict(root=str(root), task=args.task, condition=args.condition)
    (work / "settings").write_text(json.dumps(config))
    check = work / "check"
    check.write_text("#!/usr/bin/env bash\nset -eu\ncd \"$(dirname \"$0\")\"\n"
                     f"exec python3 {shlex.quote(str(HERE))} check \"$@\"\n")
    check.chmod(0o755)


def report(reply):
    for message in reply["messages"]:
        if message["level"] != "debug" and not message["text"].startswith("[Loading ML file "):
            print(message["text"])
    stop = reply["stop"]
    if stop["kind"] != "done":
        print("Line", stop.get("range", {}).get("line"), stop.get("text"),
              stop.get("message", stop["kind"]))
    if reply["goals"]:
        goals = reply["goals"]
        print(goals["proof"], goals["focused"], "focused,", goals["unfocused"], "unfocused,",
              goals["shelved"], "shelved")
        for goal in goals["goals"]:
            for hyp in goal["hyps"]:
                print(hyp["name"], ":", hyp["type"], ":= " + hyp["body"] if hyp["body"] else "")
            print("====================")
            print(goal["concl"])
    elif stop["kind"] == "done":
        print("File checked. No proof open.")


def check(args):
    config = json.loads(Path("settings").read_text())
    root = Path(config["root"])
    folder = Path("history").resolve()
    folder.mkdir(exist_ok=True)
    env = dict(os.environ, RQ_DIR=str(folder / "sessions"))
    active = folder / "active"

    def run(*cmd):
        return subprocess.check_output([RQ, *cmd], env=env, text=True)

    def stop():
        if active.exists():
            run("stop", active.read_text())
            active.unlink()

    if args.stop:
        stop()
        return
    if args.cancel:
        print(run("cancel", "R1"), end="")
        return

    index = len(list(folder.glob("*.v")))
    snapshot = folder / f"{index:03d}.v"
    source = Path("Trial.v").read_bytes()
    snapshot.write_bytes(source)
    if active.exists():
        cmd = ("reload", active.read_text(), "--json")
    else:
        cmd = ("open", "--vo", "--json", "-R", root / "theories", "Nanofil",
               "-R", root / "backend", "Backend", "-R", Path.cwd(), "Bench", "Trial.v")
    start = time.perf_counter_ns()
    result = run(*cmd)
    elapsed = (time.perf_counter_ns() - start) / 1e9
    reply = json.loads(result)
    active.write_text(reply.get("session", "R1"))
    if config["condition"] == "restart":
        stop()
    verdict = reply["stop"]["kind"]
    if verdict == "done":
        verdict = "open" if reply["goals"] else "ok"
    record = dict(task=config["task"], condition=config["condition"], attempt=index + 1,
                  verdict=verdict, wall_s=elapsed, worker_s=reply["seconds"],
                  reused=reply["reused"], committed=len(reply["committed"]),
                  lines=len(source.splitlines()), sha256=hashlib.sha256(source).hexdigest())
    snapshot.with_suffix(".json").write_text(json.dumps(record) + "\n")
    report(reply)
    return int(reply["stop"]["kind"] != "done")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    init = commands.add_parser("prepare", help="create a trial in a new directory")
    init.add_argument("build", type=Path, help="Nix backendBuild")
    init.add_argument("edits", type=Path, help="the published attempts.json file")
    init.add_argument("task", choices=["Prefix", "Header", "Arrival", "Stack", "Count", "Protect"])
    init.add_argument("condition", choices=["reuse", "restart"])
    init.add_argument("output", type=Path)
    init.set_defaults(func=prepare)
    trial = commands.add_parser("check", help="run via ./check inside a trial directory")
    actions = trial.add_mutually_exclusive_group()
    actions.add_argument("--cancel", action="store_true")
    actions.add_argument("--stop", action="store_true")
    trial.set_defaults(func=check)
    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
