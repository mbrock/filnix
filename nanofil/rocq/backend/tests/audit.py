"""Check the assembly and source map printed by the audit commands."""

import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
BACKEND = os.getenv("BACKEND", str(HERE.parent / "nanofil-backend"))
MODES = "reference reuse renew guard hoist schedule half forward combined hull getter extended"


def invoke(command, source, mode=None, status=0, *, contracts=False, hints=False, calls=False,
           getter=None, recheck=False):
    args = [BACKEND, command]
    if recheck:
        args.append("--recheck")
    if contracts:
        args.append("--contracts")
    if hints:
        args.append("--ir-hints")
    if calls:
        args.append("--calls")
    if getter is not None:
        args.append("--warm-getter=" + getter)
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


def accepted(source, mode, **audit):
    assembly = invoke("compile-allocated", source, mode).stdout
    data = source if isinstance(source, bytes) else source.read_bytes()
    checked = invoke("compile-audited", data, mode, **audit).stdout
    assert assembly == checked and assembly, (source, mode)
    report = json.loads(invoke("audit-report", source, mode, **audit).stdout)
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


def refused(source, status, reason, *details, **audit):
    result = invoke("compile-audited", source, "combined", status, **audit)
    assert not result.stdout, "the compiler printed part of a refused file"
    issue = json.loads(invoke("audit-report", source, "combined", status, **audit).stdout)
    assert issue["accepted"] is False and issue["reason"] == reason, issue
    assert ("[" + reason + "] " + issue["message"]).encode() in result.stderr
    for part in details:
        assert part in issue["message"], issue


def arithmetic():
    # The loop spills its step and reads it directly with an add.
    loop = (HERE / "regs/select.ir").read_bytes().split(b"run(capped_sum,", 1)[0]
    source = loop + (HERE / "audit-arithmetic.ir").read_bytes()
    for mode in ("reference", "combined"):
        report = accepted(source, mode)
        assert len(report["entries"]) == 4
        assert [(a["item"], a["reason"]) for a in report["accesses"]] == [
            (1, "check"), (2, "check")
        ]
        lines = invoke("compile-audited", source, mode).stdout.splitlines()
        assert b"	addq -8(%rbp), %rbx" in lines
        names = {line.split()[0] for line in lines if line.strip()}
        assert {b"sarl", b"imulq", b"negl", b"cltd", b"idivl"} <= names
    print("The loop reads a spill and both computed array addresses reach full checks.")

    # Each file uses a comparison that reads a spilled operand.
    # Check every function in the file, including the allocating ones.
    cases = [
        (HERE / "regs/select.ir", b"cmpq -8(%rbp), %r15",
         ["registers", "registers", "stack", "allocation"]),
        # Only swaps allocates. The distinct phi names in twice let
        # promotion replace its local object with the stored value.
        (HERE.parents[2] / "tests" / "filc" / "shadows.ir", b"cmpl -8(%rbp), %ebx",
         ["allocation", "registers", "registers", "registers"]),
    ]
    for path, compare, contracts in cases:
        for mode in ("reference", "combined"):
            report = accepted(path, mode, contracts=True)
            assert [e["contract"] for e in report["entries"]] == contracts
            assert compare in invoke("compile-allocated", path, mode).stdout
    print("The checker reads both widths of a spilled comparison operand.")


def calls_and_getters():
    source = HERE / "audit-calls.ir"
    getter = HERE.parents[2] / "tests" / "filc" / "check-range.ir"
    refused(source, 4, "unsupported-instruction", "call pizlonatedFIP1065_set_value")
    for mode in ("reference", "combined"):
        report = accepted(source, mode, calls=True)
        assert report["scope"] == "direct-calls"
        assert report["call_stride"] == max(e["stack_bytes"] for e in report["entries"]) == 72
        assert report["returns_lower"] == ["pizlonatedFIP1073_shift"]
        assert [e["capability_registers"] for e in report["entries"]] == [["%rcx"]] * 4
        for item, name in [(1, "wide"), (2, "narrow")]:
            one = json.loads(invoke("audit-report", getter, mode, getter=f"0,{item}").stdout)
            assert one == dict(accepted=True, scope="warm-getter", data=0, item=item,
                               entry="pizlonatedFIP135_" + name, stack_bytes=88,
                               getter="pizlonated_g", object="pizlonatedDO_g",
                               cache=".LpizlonatedGP_g", readonly=False)
    # Local calls use the private label, including the pointer-returning one.
    private = source.read_bytes().replace(b"set_value, export", b"set_value, local")
    private = private.replace(b"shift, export", b"shift, local")
    ordinary = invoke("compile-allocated", private, "combined").stdout
    for name in (b"set_value", b"shift"):
        assert b"call .L" + name + b"..direct\n" in ordinary
    assert invoke("compile-audited", private, "combined", calls=True).stdout == ordinary
    local = json.loads(invoke("audit-report", private, "combined", calls=True).stdout)
    assert local["returns_lower"] == ["pizlonatedFIP1073_shift"]
    missing = source.read_bytes().replace(b"global(set_value)", b"global(missing)")
    refused(missing, 4, "direct-calls", calls=True)
    refused(getter, 4, "direct-calls", calls=True)
    for indices in ("0,0", "1,2", "0,3"):
        bad = invoke("audit-report", getter, "combined", 4, getter=indices)
        assert json.loads(bad.stdout)["reason"] == "warm-getter"
    for indices in ("0", "1,2,3", "0,-1", "0,", "a,1", "9" * 50 + ",2"):
        assert not invoke("audit-report", getter, status=2, getter=indices).stdout
    for cmd in ("compile-audited", "compile-allocated"):
        assert not invoke(cmd, getter, status=2, getter="0,1").stdout
        assert not invoke(cmd, getter, status=2, calls=True, contracts=True).stdout
    assert not invoke("compile-allocated", source, status=2, calls=True).stdout
    print("The caller retains its lower word. A single getter check cannot release a file.")


def allocation_witnesses():
    basic = HERE.parents[2] / "tests" / "filc" / "basic.ir"
    widths = basic.read_bytes().split(b"run(oob,", 1)[0]
    entry = "pizlonatedFIP135_widths"
    checked = accepted(widths, "combined", contracts=True)
    assert checked["allocation_entries"] == [dict(item=0, entry=entry)]
    assert [entry["contract"] for entry in checked["entries"]] == ["allocation"]
    rows = checked["allocation_witnesses"]
    assert rows == [
        dict(item=0, block=0, instruction=k, entry=entry, file_pc=pc,
             operand="%rax", allocation_offset=off, width=w, need="read", alignment=1)
        for k, pc, off, w in [(9, 73, 0, 1), (10, 75, 8, 8)]
    ]
    lines = invoke("compile-allocated", widths, "combined").stdout.splitlines()
    assert [lines[r["file_pc"]].strip() for r in rows] == [
        b"movsbq (%rax), %r10", b"movq (%rax), %r11"]
    # The reference pass retains both checks and needs no extra facts.
    plain = accepted(widths, "reference", contracts=True)
    assert "allocation_entries" not in plain and "allocation_witnesses" not in plain
    # A later refusal protects the entire output. The first entry
    # still has a proof in the complete file that would be emitted.
    partial = json.loads(invoke("audit-report", basic, "combined", 4, contracts=True).stdout)
    assert partial["accepted"] is False
    assert partial["allocation_entries"] == checked["allocation_entries"]
    assert partial["allocation_witnesses"] == rows
    assert not invoke("compile-audited", basic, "combined", 4, contracts=True).stdout
    print("Both reads through the allocated payload carry evidence even on a later refusal.")


def known_branch():
    # The integer is an address without a capability. A taken jump
    # stops execution before both the header and the object access.
    for kind in ("alias", "local", "ro", "weak"):
        path = HERE / "pizlonate" / f"mode-{kind}.ir"
        for mode in ("reference", "combined"):
            raw = invoke("compile-allocated", path, mode).stdout
            checked = invoke("compile-audited", path, mode).stdout
            assert raw == checked
            assert b"movq $0, %rcx\n\ttestq %rcx, %rcx\n\tjz " in checked
            report = json.loads(invoke("audit-report", path, mode).stdout)
            assert report["accepted"]
            assert report["entries"][0]["capability_registers"] == []
            assert [a["reason"] for a in report["accesses"]] == ["check"]
    print("A known zero capability rules out fallthrough to a header read.")


def ir_hints():
    # The two stores check disjoint parts of the same object. The
    # source uses the interval between them on each arm of the branch.
    direct = HERE / "audit-hull.ir"
    branch = HERE / "audit-branch.ir"
    for source, blocks in [(direct, [0]), (branch, [1, 2])]:
        refused(source, 4, "no-covering-span")
        report = accepted(source, "combined", hints=True)
        assert report["hinted_items"] == [0]
        sites = report["accesses"]
        assert [s["reason"] for s in sites] == ["check", "upper"] + ["reused"] * len(blocks)
        assert [s["block"] for s in sites[2:]] == blocks
        entry = report["entries"][0]["entry"]
        for witness, site, delta in zip(report["witnesses"], sites[2:], [8, 4][:len(blocks)], strict=True):
            assert witness == dict(item=0, block=site["block"], instruction=site["instruction"],
                                   entry=entry, file_pc=site["pc"] + 1, operand="%rax",
                                   input="%rdx", displacement=delta, lower="%rcx",
                                   width=4, need="read", alignment=1), witness
        # The reference mode keeps the checks at the reads.
        ordinary = accepted(source, "reference")
        hinted = accepted(source, "reference", hints=True)
        assert hinted == dict(ordinary, hinted_items=[], witnesses=[])

    # Count indices in the final module, including the intervening data.
    data = b"data(slot, export, 8, [zero(8)]).\n"
    mixed = (HERE / "read-byte.ir").read_bytes() + direct.read_bytes() + data + branch.read_bytes()
    plain = invoke("compile-allocated", mixed, "combined").stdout
    assert invoke("compile-audited", mixed, "combined", hints=True).stdout == plain
    report = json.loads(invoke("audit-report", mixed, "combined", hints=True).stdout)
    assert report["hinted_items"] == [1, 3]
    assert [entry["item"] for entry in report["entries"]] == [0, 1, 3]
    assert [row["item"] for row in report["witnesses"]] == [1, 3, 3]
    # The file PC includes all preceding functions and data directives.
    lines = plain.decode().splitlines()
    for row in report["witnesses"]:
        assert lines[row["file_pc"]].strip().startswith("movl (%rax),"), row
        assert lines.index(row["entry"] + ":") < row["file_pc"]

    fixed = (HERE.parents[2] / "tests" / "filc" / "asm-fixed.ir").read_bytes()
    refused(mixed + fixed, 4, "unsupported-instruction", "item 4,", "cpuid", hints=True)
    refused(b"this is not IR", 1, "invalid-ir", "not read", hints=True)
    for command in ["compile-audited", "audit-report"]:
        bad = invoke(command, direct, status=2, contracts=True, hints=True)
        assert b"usage:" in bad.stderr and not bad.stdout
    assert not invoke("compile-allocated", branch, status=2, hints=True).stdout
    print("Both branch targets use checked IR hints. Refusal still withholds the entire module.")


def relay():
    # The last store takes its bounds from the read and its write
    # permission from a different address through the same capability.
    source = (HERE / "audit-relay.ir").read_bytes()
    for delta, side in ((1, "upper"), (-1, "lower")):
        shifted = source.replace(b"p), const(1)", f"p), const({delta})".encode())
        report = accepted(shifted, "combined")
        assert [(a["block"], a["instruction"], a["reason"]) for a in report["accesses"]] == [
            (1, 1, "check"), (1, 4, side), (1, 5, "reused")
        ]
        [last] = report["accesses"][2:]
        assert last["lines"] == ["\tleaq (%rbx), %rax\n", "\tmovq %r10, (%rax)\n"]
    print("The last store uses bounds and write permission from separate checks.")


def certified_graph():
    graph = HERE / "certified-graph.ir"
    save = b"""func(save, export, void, [param(p, tmp(ptr)),param(l, tmp(n))], [
        block(enter, [], [store(l, tmp(n), tmp(ptr))], ret)
    ])."""

    def certified(source, mode):
        assembly = invoke("compile-allocated", source, mode).stdout
        data = source if isinstance(source, bytes) else source.read_bytes()
        assert assembly
        normal = None
        for replay in (False, True):
            output = invoke("compile-certified", data, mode, recheck=replay)
            assert output.stdout == assembly, mode
            report = json.loads(invoke("certify-report", source, mode, recheck=replay).stdout)
            assert report["accepted"] and report["scope"] == "word-file"
            assert report.pop("rechecked") is replay
            assert report["theorem"] == "Amd64WordReport.report_words_safe"
            if normal is None:
                normal = report
            assert report == normal
        return normal, assembly

    for mode in MODES.split():
        certified(save, mode)
    certified(graph, None)
    report, assembly = certified(graph, "reuse")
    assert [row["item"] for row in report["entries"]] == [0, 1]
    assert {row["item"] for row in report["accesses"] if row["reason"] == "reused"} == {0, 1}
    # More simultaneously live words than registers force spills.
    reverse = assembly.split(b".Lreverse.start:\n")[1].split(b"\tleave")[0]
    assert b"movq %rax, -" in reverse and b"(%rbp), %rdx" in reverse
    print("Source certificates and replay emit ordinary code, including branches, polls and spills.")
    for mode in ("renew", "schedule", "half", "forward", "combined", "hull", "getter", "extended"):
        optimized, _ = certified(graph, mode)
        assert any(row["reason"] == "renew" for row in optimized["accesses"]), mode
    print("Renewals in optimized IR retain their source names and certify as full native checks.")

    # The loop tests the upper bound. Its other bound was checked
    # before the header, including on the path through the poll.
    widen = HERE / "certified-half.ir"
    for mode in ("half", "combined", "extended"):
        optimized, _ = certified(widen, mode)
        [access] = optimized["accesses"]
        assert (access["block"], access["reason"]) == (1, "upper")
        assert "\tcmpq %rcx, %rax\n" not in access["lines"]
        assert "\tcmpq %rdx, %rax\n" in access["lines"]
    print("The certified loop keeps its earlier bound across a polling backedge.")

    # Keep every temporary live until all loads have executed. This
    # exercises register and stack destinations, including byte loads
    # extended to both integer classes and a narrow spill reload.
    lines = []
    stores = []
    for kind in ("w", "l"):
        for width in ("sb", "ub", "sh", "uh", "sw", "uw"):
            x = f"tmp({kind}{width})"
            lines.append(f"let({x}, {kind}, load({width}), [tmp(p)])")
            stores.append(f"store({width[1]}, {x}, tmp(p))")
    stores.extend(f"store({w}, const(-123456789012), tmp(p))" for w in "bhwl")
    body = ", ".join(lines + stores)
    widths = f"func(sizes, export, void, [param(p, tmp(p))], [block(start, [], [{body}], ret)])."
    for mode in ("reference", "reuse", "half", "combined"):
        narrow, output = certified(widths.encode(), mode)
        assert len(narrow["accesses"]) == len(lines) + len(stores)
        for move in (b"movsbl", b"movsbq", b"movswl", b"movswq", b"movslq", b"movzbl", b"movzwl"):
            assert move + b" (%rax)," in output
        assert b"(%rbp), %edx" in output
    print("Signed and unsigned payload accesses certify at all integer widths, including spills.")

    # A conditional can read a literal. Return one of the loaded
    # integers or a literal covering each immediate encoding.
    returns = []
    for kind, width in (("l", "l"), ("w", "sw")):
        for index, value in enumerate((0, -173, 2**31 - 1, 2**31, -(2**62), 2**63 - 1)):
            returns.append(f"""func(test_{kind}{index}, export, {kind}, [param(p, tmp(ptr))], [
                block(a, [], [], branch(const({value}), b, c)),
                block(b, [], [let(tmp(result), {kind}, load({width}), [tmp(ptr)])], ret(tmp(result))),
                block(c, [], [], ret(const({value})))
            ]).""")
    integers = "\n".join(returns).encode()
    report, output = certified(integers, "combined")
    assert len(report["accesses"]) == len(returns)
    assert b"movabsq $" in output and b"testl %eax, %eax" in output
    print("Both integer return classes accept literal and allocated operands.")

    # Exercise every pairing of the two integer argument registers.
    # Preserve the pointer through the prologue even if y is unused.
    functions = []
    for linkage in ("export", "local"):
        for left in ("w", "l"):
            for right in ("w", "l"):
                second = f", store({right}, tmp(y), tmp(ptr))" if linkage == "export" else ""
                functions.append(f"""func(test_{linkage}_{left}_{right}, {linkage}, {left},
                    [param(p, tmp(ptr)), param({left}, tmp(x)), param({right}, tmp(y))], [
                    block(a, [], [store({left}, tmp(x), tmp(ptr)){second}], ret(tmp(x)))
                ]).""")
    arguments = "\n".join(functions).encode()
    review, lines = certified(arguments, "reuse")
    assert len(review["entries"]) == len(functions)
    for move in (b"movl %r8d,", b"movl %r9d,", b"movq %r8,", b"movq %r9,"):
        assert move in lines
    print("Both integer argument registers accept either integer width at public and local entries.")

    # Two local branches per live test. The gap in the instruction
    # numbers matters. One test is used only in a successor block.
    probe = b"""func(boundaries, export, w, [param(p, tmp(ptr))], [
        block(first, [], [
            let(tmp(gone), w, span_test(-7, 42), [tmp(ptr)]),
            let(tmp(wide), w, span_test(-4294967296, 4294967296), [tmp(ptr)]),
            let(tmp(also_gone), w, span_test(-8, 8), [tmp(ptr)]),
            let(tmp(near), w, span_test(-1, 1), [tmp(ptr)])
        ], branch(tmp(near), yes, no)),
        block(yes, [], [], ret(tmp(wide))),
        block(no, [], [], ret(const(0)))
    ])."""
    inspected, result = certified(probe, "reference")
    assert inspected["accesses"] == []
    for mark in (0, 1):
        for index in range(4):
            label = f".Lboundaries.first..{index}.span{mark}:".encode()
            assert result.count(label) == index % 2
    assert b"movabsq $4294967296, %rsi" in result
    assert result.count(b"cmpq -16(%rcx), %rax") == 2

    # All the Boolean results must survive until the first branch.
    # This forces the emitter to save some in stack slots.
    tests = [f"let(tmp(g{i}), w, span_test({-i}, {i+1}), [tmp(p)])" for i in range(15)]
    branches = [f"block(b{i}, [], [], branch(tmp(g{i}), b{i+1}, end))" for i in range(15)]
    pressure = f"""func(pressure, export, w, [param(p, tmp(p))], [
        block(first, [], [{', '.join(tests)}], goto(b0)), {', '.join(branches)},
        block(b15, [], [], ret(const(1))), block(end, [], [], ret(const(0)))
    ])."""
    _, result = certified(pressure.encode(), "reference")
    assert b"movq %rax, -" in result and result.count(b".span1:") == len(tests)

    # The optimizer uses an extra temporary before the loop.
    # Fusion restores a full check, removing its only reader.
    loop = HERE / "certified-byte.ir"
    for mode, reason in (("reference", "check"), ("guard", "renew_if"), ("hoist", "check_limit")):
        reviewed, output = certified(loop, mode)
        [access] = reviewed["accesses"]
        assert access["reason"] == reason, access
        assert b".span0" not in output and b"movq -16(%rcx), %rdx" in output
        assert b"movzbl (%rax)," in output
        assert b"cmpq %rcx, %rax" in output and b"cmpq %rdx, %rax" in output

    # No operation can use a limit result as an ordinary integer.
    bound = b"""func(boundary, export, l, [param(p, tmp(ptr))], [
        block(first, [], [let(tmp(bound), l, limit(8), [tmp(ptr)])], ret(const(1)))
    ])."""
    _, output = certified(bound, "reference")
    assert b"-16(%rcx)" not in output
    print("Certificates follow live and omitted span tests, limits, spills and uses across edges.")

    def outside(source, reason, item=None, status=4):
        for replay in (False, True):
            output = invoke("compile-certified", source, "reuse", status, recheck=replay)
            assert not output.stdout and reason.encode() in output.stderr
            issue = json.loads(invoke("certify-report", source, "reuse", status, recheck=replay).stdout)
            assert issue["accepted"] is False and issue["reason"] == reason, issue
            assert issue.get("item") == item, issue

    later = graph.read_bytes() + (HERE / "audit-relay.ir").read_bytes()
    assert invoke("compile-allocated", later, "reuse").stdout
    outside(later, "word-instructions", 2)
    outside(save.replace(b"save", b"pizlonated_reserved"), "global-spelling", 0)
    outside(save.replace(b"store(l, tmp(n), tmp(ptr))", b"access(write, tmp(ptr), 8, 16)"),
            "word-encoding", 0)
    outside(b"this is not IR", "invalid-ir", status=1)
    outside(integers.replace(b'ret(tmp(result))', b'ret(tmp(ptr))'), 'invalid-ir', status=1)
    # A Boolean range result never serves as a permission for a payload load.
    outside(probe.replace(
        b"block(yes, [], []", b"block(yes, [], [let(tmp(z), w, raw_load(ub, 0), [tmp(near)])]"),
        "invalid-ir", status=1)
    outside(bound.replace(b"ret(const(1))", b"ret(tmp(bound))"), "invalid-ir", status=1)
    outside(save + save, "invalid-ir", status=1)
    outside(b"", "unsupported-ir", status=3)
    for command in ["compile-certified", "certify-report"]:
        for option in ("--calls", "--contracts", "--ir-hints", "--warm-getter=0,1", "--recheck"):
            bad = subprocess.run([BACKEND, command, "--recheck", option, graph],
                                 capture_output=True, timeout=30)
            assert bad.returncode == 2 and not bad.stdout and b"usage:" in bad.stderr
    for command in ["compile-allocated", "compile-audited", "audit-report"]:
        assert not invoke(command, graph, status=2, recheck=True).stdout
    print("Coverage reports locate the first unsupported item. Refusal prints no partial assembly.")


def main():
    certified_graph()
    calls_and_getters()
    allocation_witnesses()
    known_branch()
    ir_hints()
    arithmetic()
    relay()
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

    integers = HERE / "audit-integer.ir"
    branches = HERE.parents[2] / "tests" / "filc" / "branches.ir"
    for mode in ("reference", "combined"):
        assert len(accepted(branches, mode)["entries"]) == 4
        report = accepted(integers, mode)
        assert [site["reason"] for site in report["accesses"]] == ["check", "check"]
        lines = invoke("compile-audited", integers, mode).stdout.splitlines()
        names = {line.split()[0] for line in lines if line.strip()}
        assert {b"shlq", b"shrq", b"shrl", b"imull", b"imulq", b"leal", b"setl", b"cmovneq"} <= names
    dynamic = integers.read_bytes().replace(b"tmp(index), const(3)", b"tmp(index), tmp(index)")
    refused(dynamic, 4, "unsupported-instruction", "shlq %cl")
    print("Both scaled loads need a check and the unmodeled variable shift is refused.")

    mixed = (HERE / "audit-lookup.ir").read_bytes() + (HERE / "audit-inputs.ir").read_bytes()
    refused(mixed, 4, "outside-frame", "item 1,", "pc 15")
    report = accepted(mixed, "combined", contracts=True)
    assert [entry["contract"] for entry in report["entries"]] == ["registers", "stack", "shadow"]
    assert report["entries"][1]["pointer_words"] == [
        {"offset": 8, "part": "address"}, {"offset": 16, "part": "lower"}
    ]
    assert [(s["item"], s["reason"]) for s in report["accesses"]] == [
        (0, "check"), (1, "check"), (1, "reused"), (2, "check")
    ]
    split = mixed.replace(b"param(l, tmp(d)), ", b"")
    assert accepted(split, None, contracts=True)["entries"][1]["pointer_words"] == [
        {"offset": 8, "part": "lower"}
    ]
    assert not invoke("compile-allocated", mixed, None, 2, contracts=True).stdout
    print("The caller sees the contract and incoming pointer words at each typed entry.")

    follow = b"""func(follow, export, l, [param(p, tmp(p))], [
        block(entry, [], [let(tmp(q), p, load(p), [tmp(p)]),
            let(tmp(y), l, load(l), [tmp(q)])], ret(tmp(y)))
    ]).
    """
    refused(follow, 4, "unproved-index", "item 0,", "pc 33")
    report = accepted(mixed + follow, "combined", contracts=True)
    assert [entry["contract"] for entry in report["entries"]] == [
        "registers", "stack", "shadow", "follow"
    ]
    assert [(s["reason"], s["pc"]) for s in report["accesses"] if s["item"] == 3] == [
        ("check", 14), ("check", 46)
    ]
    print("The fourth function follows a pointer through an authorized shadow slot.")

    # The first two functions use distinct arrays for local data and
    # lower bounds. The third needs a writable shadow array in the heap.
    stores = b"""func(use_local, export, w, [param(p, tmp(ptr)), param(w, tmp(x))], [
        block(start, [], [local_alloc(buf, 13), local_store(w, tmp(x), buf, 8),
            local_load(tmp(y), w, sw, buf, 8)], ret(tmp(y)))
    ]).
    func(use_pair, export, p, [param(p, tmp(ptr))], [
        block(start, [], [local_alloc(buf, 13), local_store(p, tmp(ptr), buf, 0),
            local_load(tmp(y), p, p, buf, 0)], ret(tmp(y)))
    ]).
    func(put, export, void, [param(p, tmp(p)), param(p, tmp(q))], [
        block(entry, [], [store(p, tmp(q), tmp(p))], ret)
    ]).
    """
    refused(stores, 4, "calling-convention", "filc_optimized_stack_access_check_fail")
    report = accepted(stores, "combined", contracts=True)
    assert [e["contract"] for e in report["entries"]] == ["local", "local", "store"]
    assert [(s["item"], s["reason"]) for s in report["accesses"]] == [
        (0, "local"), (0, "local"), (1, "local"), (1, "local"), (2, "check")
    ]
    print("Local accesses and heap pointer stores have independent contracts.")

    # Keep the requested size dynamic. The first store checks the extent.
    # The following load can reuse that permission.
    allocate = b"""func(make_word, export, l, [param(l, tmp(n))], [
        block(start, [], [
            let(tmp(p), p, alloc(8), [tmp(n)]),
            store(l, const(23), tmp(p)),
            let(tmp(x), l, load(l), [tmp(p)])
        ], ret(tmp(x)))
    ]).
    """
    for alignment, helper in [(b"8", "filc_allocate"), (b"64", "filc_allocate_with_alignment")]:
        one = allocate.replace(b"alloc(8)", b"alloc(" + alignment + b")")
        refused(one, 4, "calling-convention", "call " + helper + "@PLT")
        report = accepted(one, "combined", contracts=True)
        assert [e["contract"] for e in report["entries"]] == ["allocation"]
        assert [s["reason"] for s in report["accesses"]] == ["check", "reused"]
    two = allocate.replace(b"store(l, const(23)", b"""let(tmp(q), p, alloc(64), [tmp(n)]),
            store(l, const(27), tmp(q)),
            store(l, const(23)""")
    assert invoke("compile-allocated", two, "combined").stdout
    refused(two, 4, "calling-convention", contracts=True)
    print("Both allocator helpers pass individually. A second allocation is refused.")

    # The first function succeeds by itself. Reject the entire file
    # when the next function contains unmodeled inline assembly.
    fixed = (HERE.parents[2] / "tests" / "filc" / "asm-fixed.ir").read_bytes()
    source = loop.read_bytes() + fixed
    assert invoke("compile-allocated", source, "combined").stdout
    refused(source, 4, "unsupported-instruction", "item 1,", "cpuid")
    refused(mixed + fixed, 4, "unsupported-instruction", "item 3,", "cpuid", contracts=True)
    refused(read.read_bytes() * 2, 1, "invalid-ir", "not valid")
    refused(b"this is not IR", 1, "invalid-ir", "not read")
    refused(b"", 3, "unsupported-ir", "plain module")
    for command in ["compile-audited", "audit-report"]:
        bad = invoke(command, read, "bogus", 2)
        assert not bad.stdout and b"unknown checks mode" in bad.stderr
    print("A refused module emits no assembly, even after an accepted function.")


if __name__ == "__main__":
    main()
