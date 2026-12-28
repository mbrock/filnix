#!/usr/bin/env python3
"""Check the C compiler's whole-file audit and run its AMD64 assembly.

The examples need no system headers. The native drivers call the typed
Fil-C entries with the thread, address and capability in the right registers.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FRONTEND = os.getenv("NANOFIL_FRONTEND", str(HERE.parents[1] / "frontend/nanofil-frontend"))
READ = """long read_back(const long *p) {
    (void)p[1];
    return p[0];
}
"""
SETTER = """void set_value(long *p) { *p = 1234; }
long read_after(long *p) { set_value(p); return *p; }
"""
LOOP = """unsigned long count_down(unsigned long *p, unsigned long n) {
    do { *p = n; } while (--n);
    return *p;
}
"""
STACK = """long stack_word(long a, long b, long c, long d, long *p) {
    *p = 305419896;
    return *p;
}
"""
EXTENDED = """long copy_extended(const long double *src, long double *dst) {
    *dst = *src;
    return 37;
}
"""
SHADOW = "long *fetch(long **p) { return *p; }\n"
FOLLOW = "long follow(long **p) { return **p; }\n"
CLEAR = "void clear(long **p) { *p = 0; }\n"
PUT = "void put(long **p, long *q) { *p = q; }\n"
LOOKUP = "long lookup(long *p, unsigned long i) { return p[i]; }\n"
MIXED = """long read_one(const long *p) { return *p; }
unsigned identify(unsigned n) {
    unsigned a, b, c, d;
    __asm__ volatile("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(n));
    return a;
}
"""
VERSION = """long identity(long *p) { return *p; }
__asm__(".symver identity, old_identity@VERS_1");
"""


def invoke(src, *options, status=0, command="pp-cc-asm"):
    args = [FRONTEND, "--no-profile", *options, command, str(src)]
    result = subprocess.run(args, capture_output=True, timeout=30)
    if result.returncode != status:
        raise AssertionError((args, result.returncode, result.stderr[:400], result.stdout[:400]))
    return result


def accepted(src, entry, reasons, *flags, contract=None, command="pp-cc-asm"):
    ordinary = invoke(src, "--allocated", *flags, command=command).stdout
    extra = ["--contracts"] if contract else []
    checked = invoke(src, "--audited", *extra, *flags, command=command).stdout
    assert checked == ordinary and ordinary, src
    report = json.loads(invoke(src, "--audit-report", *extra, *flags, command=command).stdout)
    assert report["accepted"] is True
    [typed] = report["entries"]
    assert typed["entry"] == entry and typed["item"] == 0, typed
    if contract:
        assert typed["contract"] == contract
    sites = report["accesses"]
    assert [s["reason"] for s in sites] == reasons, sites
    lines = checked.decode().splitlines(keepends=True)
    start = lines.index(entry + ":\n") - 4
    assert start >= 0 and lines[start] == "\t.text\n"
    for site in sites:
        i = start + site["pc"]
        assert site["item"] == 0 and site["lines"]
        assert lines[i:i + len(site["lines"])] == site["lines"], site
    return checked, typed


def denied(src, reason=None, detail=None, *flags):
    ordinary = invoke(src, "--allocated", "-O").stdout
    assert ordinary, src
    bad = invoke(src, "-O", "--audited", *flags, status=4)
    assert not bad.stdout and bad.stderr, src
    issue = json.loads(invoke(src, "-O", "--audit-report", *flags, status=4).stdout)
    assert issue["accepted"] is False and issue["reason"] and issue["message"], issue
    if reason:
        assert issue["reason"] == reason, issue
    if detail:
        assert detail in issue["message"], issue
    return ordinary


def execute(work, name, asm, cases):
    source = work / (name + ".s")
    source.write_bytes(asm)
    binary = work / name
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-UNDEBUG",
                    HERE / (name + ".c"), source, "-o", binary], check=True, timeout=30)
    for case in cases.split():
        subprocess.run([binary, case], check=True, timeout=10)


def checked_call(src):
    expected = None
    for command in ("cc-asm", "pp-cc-asm"):
        for flags in ([], ["-O"]):
            def run(*options, status=0):
                return invoke(src, "--checks=combined", *flags, *options, status=status,
                              command=command).stdout

            ordinary = run("--allocated")
            assert ordinary and run("--audited", "--calls") == ordinary
            if expected is not None:
                assert ordinary == expected
            expected = ordinary
            report = json.loads(run("--audit-report", "--calls"))
            assert report["accepted"] and report["scope"] == "direct-calls"
            assert report["call_stride"] == 72 and report["returns_lower"] == []
            assert [e["entry"] for e in report["entries"]] == [
                "pizlonatedFIP1065_set_value", "pizlonatedFIP1066_read_after"]
            assert all(e["capability_registers"] == ["%rcx"] for e in report["entries"])
            assert [(s["item"], s["pc"], s["reason"]) for s in report["accesses"]] == [
                (0, 14, "check"), (1, 28, "check")]
            assert not run("--audited", "--contracts", status=4)
    for options in [("--calls",), ("--audited", "--contracts", "--calls")]:
        assert not invoke(src, *options, status=2).stdout
    return expected


def main():
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)

        def example(name, body):
            path = work / (name + ".c")
            path.write_text(body)
            return path

        read = example("read", READ)
        entry = "pizlonatedFIP1066_read_back"
        source = invoke(read, "-O", "--allocated", command="pp-cc-ir").stdout
        assert b"context(read_back," in source
        code, spec = accepted(read, entry, ["check", "lower"], "-O")
        assert spec["capability_registers"] == ["%rcx"]
        assert accepted(read, entry, ["check", "lower"], "-O", "--checks=combined",
                        "--allocated", contract="registers")[0] == code
        # The unoptimized frontend calls cc_allocated_checks, which runs
        # promotion and copy propagation itself and defaults to reference.
        reference, _ = accepted(read, entry, ["check", "check"])
        assert reference != code
        accepted(read, entry, ["check", "check"], "-O", "--checks=reference", command="cc-asm")
        execute(work, "gimso", code, "8192 8184 8200")

        setter = example("setter", SETTER)
        execute(work, "audit-setter", checked_call(setter),
                "first last below across missing readonly")

        loop = example("loop", LOOP)
        code, _ = accepted(loop, "pizlonatedFIP2529_count_down", ["check", "reused"], "-O")
        execute(work, "count-down", code, "once poll edge below above readonly protect")

        # Compile the hidden return buffer example from alias.c on its own.
        # The whole original file remains in the coverage measurement.
        source = (HERE.parents[2] / "tests/c/prog/alias.c").read_text()
        body = [line for line in source.splitlines()
                if line.startswith(("struct pair {", "struct pair mk("))]
        assert len(body) == 2
        mk = example("mk", "\n".join(body) + "\n")
        code, spec = accepted(mk, "pizlonatedFIP2528_mk", ["check", "upper", "upper"], "-O")
        assert spec["capability_registers"] == ["%rcx"]
        execute(work, "audit-output", code, "24 7 15 23 readonly")

        extended = example("extended", EXTENDED)
        code, spec = accepted(extended, "pizlonatedFIP12770_copy_extended", ["check", "check"], "-O")
        assert spec["capability_registers"] == ["%rcx", "%r9"]
        assert b"fldt (%rax)" in code and b"fstpt (%rax)" in code

        # Promotion can remove every pointer. The C path must still audit
        # this procedure even though the standalone IR command calls it plain.
        plain = example("plain", "long identity(long n) { return n; }\n")
        accepted(plain, "pizlonatedFIP135_identity", [], "-O")
        stack = example("stack", STACK)
        shadow = example("shadow", SHADOW)
        denied(stack, "needs-contract", "item 0")
        denied(shadow, "needs-contract", "item 0")
        _, info = accepted(stack, "pizlonatedFIP15772738_stack_word", ["check", "reused"],
                           "-O", contract="stack")
        assert info["pointer_words"] == [
            {"offset": 8, "part": "address"}, {"offset": 16, "part": "lower"}]
        accepted(shadow, "pizlonatedFIP1073_fetch", ["check"], "-O", contract="shadow")
        follow = example("follow", FOLLOW)
        denied(follow, "needs-contract", "item 0")
        pointer, _ = accepted(follow, "pizlonatedFIP1066_follow", ["check", "check"],
                              "-O", contract="follow")
        clear = example("clear", CLEAR)
        put = example("put", PUT)
        denied(clear, "needs-contract", "item 0")
        denied(put, "needs-contract", "item 0")
        clear_code, _ = accepted(clear, "pizlonatedFIP1065_clear", ["check"], "-O", contract="store")
        put_code, _ = accepted(put, "pizlonatedFIP12769_put", ["check"], "-O", contract="store")
        lookup = example("lookup", LOOKUP)
        for flags, scale in (([], b"imulq $8"), (["-O"], b"shlq $3")):
            array, _ = accepted(lookup, "pizlonatedFIP2529_lookup", ["check"], *flags)
            assert scale in array
            code = array + pointer + clear_code + put_code
            cases = "lookup past before direct boxed missing empty other short unaligned freed wrap"
            cases += " store mark clear store-short store-readonly store-freed store-unaligned"
            execute(work, "audit-pointer", code, cases)

        fixtures = HERE.parents[2] / "tests" / "c"
        overflow = fixtures / "overflow.c"
        # A late refusal must withhold the four ordinary functions too.
        original = denied(overflow, "needs-contract", "item 4")
        code = invoke(overflow, "-O", "--audited", "--contracts").stdout
        assert code == original
        report = json.loads(invoke(overflow, "-O", "--audit-report", "--contracts").stdout)
        assert [e["contract"] for e in report["entries"]] == ["registers"] * 4 + ["local"]
        assert [(a["item"], a["reason"]) for a in report["accesses"]] == [(4, "local")] * 2
        unreachable = fixtures / "unreachable.c"
        denied(unreachable, "needs-contract", "item 0")
        fatal, _ = accepted(unreachable, "pizlonatedFIP135_reachable", [], "-O", contract="local")
        execute(work, "audit-local", code + fatal, "return error")

        # The first procedure passes. The unmodeled instruction in the
        # second procedure must prevent printing even the first one.
        mixed = example("mixed", MIXED)
        denied(mixed, "unsupported-instruction", "cpuid")
        denied(mixed, "unsupported-instruction", "cpuid", "--contracts")
        version = example("version", VERSION)
        assert b".symver pizlonated_identity," in denied(version, "file-assembly")
        denied(version, "file-assembly", None, "--contracts")
        denied(version, "file-assembly", None, "--calls")
        denied(mixed, "direct-calls", None, "--calls")
        bad = invoke(example("broken", "long broken(\n"), "-O", "--audited", status=1)
        assert not bad.stdout and bad.stderr
        assert not invoke(work / "broken.c", "--audited", "--calls", status=1).stdout
        print("Checked the typed entries, access maps, caller contracts and whole-file refusals.")


if __name__ == "__main__":
    main()
