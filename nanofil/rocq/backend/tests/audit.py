"""Check the assembly and source map printed by the audit commands."""

import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
BACKEND = os.getenv("BACKEND", str(HERE.parent / "nanofil-backend"))
MODES = "reference reuse renew guard hoist schedule half forward combined hull getter extended"


def invoke(command, source, mode=None, status=0):
    args = [BACKEND, command]
    if mode is not None:
        args.append("--checks=" + mode)
    args.append("-" if isinstance(source, bytes) else str(source))
    run = subprocess.run(
        args, input=source if isinstance(source, bytes) else None,
        capture_output=True, timeout=30
    )
    if run.returncode != status:
        raise AssertionError((args, run.returncode, run.stderr[:400], run.stdout[:400]))
    return run


def accepted(source, mode):
    assembly = invoke("compile-allocated", source, mode).stdout
    checked = invoke("compile-audited", source.read_bytes(), mode).stdout
    assert assembly == checked and assembly, (source, mode)
    report = json.loads(invoke("audit-report", source, mode).stdout)
    assert report["accepted"]
    # Each selected function starts a fresh assembly piece. In these
    # fixtures a line is one rendered instruction, label or directive.
    lines = assembly.decode().splitlines(keepends=True)
    offsets = []
    entries = report["entries"]
    for i, entry in enumerate(entries):
        assert entry["item"] == i
        start = lines.index(entry["entry"] + ":\n") - 4
        assert start >= 0 and lines[start] == "\t.text\n"
        offsets.append(start)
    end = [0] * len(entries)
    for site in report["accesses"]:
        i, pc, text = site["item"], site["pc"], site["lines"]
        assert text and pc >= end[i]
        end[i] = pc + len(text)
        assert lines[offsets[i]+pc:offsets[i]+end[i]] == text, (source, mode, site)
    return report


def refused(source, status, reason, *details):
    result = invoke("compile-audited", source, "combined", status)
    assert not result.stdout, "the compiler printed part of a refused file"
    issue = json.loads(invoke("audit-report", source, "combined", status).stdout)
    assert issue["accepted"] is False and issue["reason"] == reason, issue
    assert ("[" + reason + "] " + issue["message"]).encode() in result.stderr
    for part in details:
        assert part in issue["message"], issue


def main():
    read = HERE / "read-back.ir"
    loop = HERE / "count-down.ir"
    extended = HERE / "x87.ir"
    for mode in MODES.split():
        result = accepted(read, mode)
        if mode == "combined":
            assert [(s["instruction"], s["reason"], s["pc"]) for s in result["accesses"]] == [
                (2, "check", 14), (4, "lower", 26)
            ]
    assert accepted(read, None) == accepted(read, "reference")
    count = accepted(loop, "combined")
    assert count["entries"] == [{
        "item": 0, "entry": "pizlonatedFIP2529_count_down",
        "stack_bytes": 88, "capability_registers": ["%rcx"]
    }]
    [store] = count["accesses"]
    assert (store["block"], store["instruction"], store["pc"]) == (1, 1, 24)
    assert store["lines"][37 - 24] == "\tmovq %rbx, (%rax)\n"
    [lookup] = accepted(HERE / "audit-lookup.ir", "combined")["accesses"]
    assert (lookup["reason"], lookup["pc"]) == ("check", 15)
    assert lookup["lines"][0] == "\tleaq (%r10,%r11), %rax\n"
    assert lookup["lines"][11] == "\tmovq (%rax), %r10\n"
    x87 = accepted(extended, "combined")
    assert [s["reason"] for s in x87["accesses"]] == [
        "check", "check", "check", "check", "reused", "check"
    ]
    assert x87["entries"][2]["capability_registers"] == ["%rcx", "%r9"]
    print("Assembly matches ordinary output and access maps match emitted lines.")

    # The first function succeeds by itself. Reject the entire file
    # when the next function contains unmodeled inline assembly.
    fixed = (HERE.parents[2] / "tests" / "filc" / "asm-fixed.ir").read_bytes()
    source = loop.read_bytes() + fixed
    assert invoke("compile-allocated", source, "combined").stdout
    refused(source, 4, "unsupported-instruction", "item 1,", "cpuid")
    refused(read.read_bytes() * 2, 1, "invalid-ir", "not valid")
    refused(b"this is not IR", 1, "invalid-ir", "not read")
    refused(b"", 3, "unsupported-ir", "plain module")
    for command in ["compile-audited", "audit-report"]:
        bad = invoke(command, read, "bogus", 2)
        assert not bad.stdout and b"unknown checks mode" in bad.stderr
    print("A refused module emits no assembly, even after an accepted function.")


if __name__ == "__main__":
    main()
