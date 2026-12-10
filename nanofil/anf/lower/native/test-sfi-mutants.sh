#!/usr/bin/env bash
# Adversarial SFI mutation test suite for anf-sfi-verify.
#
# Takes a real verified native-SFI assembly file (sha_fast.s by default),
# confirms the unmutated baseline passes anf-sfi-verify, then applies 18
# targeted security-policy violations and asserts that EVERY mutant is
# rejected (non-zero exit).

set -euo pipefail

VERIFIER="${1:?usage: test-sfi-mutants.sh /path/to/anf-sfi-verify /path/to/sha_fast.s}"
BASE_S="${2:?usage: test-sfi-mutants.sh /path/to/anf-sfi-verify /path/to/sha_fast.s}"

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "Baseline check:"
"$VERIFIER" "$BASE_S"

PASS=0
FAIL=0

run_mutant() {
  local name="$1"
  local pycode="$2"
  local out="$TMPDIR/${name}.s"
  python3 - "$BASE_S" "$out" "$pycode" <<'PYEOF'
import sys, re
src = open(sys.argv[1]).read()
code = sys.argv[3]
ns = {"src": src, "re": re}
exec(code, ns)
mut = ns["mut"]
if mut == src:
    print(f"MUTANT_NOOP: mutation produced identical file!", file=sys.stderr)
    sys.exit(2)
open(sys.argv[2], "w").write(mut)
PYEOF
  if "$VERIFIER" "$out" >/dev/null 2>&1; then
    echo "  FAIL (UNEXPECTED ACCEPT): $name"
    FAIL=$((FAIL + 1))
  else
    echo "  OK (rejected): $name"
    PASS=$((PASS + 1))
  fi
}

# Helper snippet: inject an instruction right after the first "ja anf_trap"
# inside an internal function (where frame and roots are active and checked).
AFTER_PROLOGUE='
m = re.search(r"(\tleaq (\d+)\(%r15\), %rax\n\tcmpq anf_roots_limit\(%rip\), %rax\n\tja anf_trap\n)", src)
assert m, "no prologue found"
'

# 1. Clobber %r14 (arena base)
run_mutant "01_clobber_r14" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tmovl $0, %r14d\n" + src[m.end():]
'

# 2. Clobber %r15 via 32-bit write
run_mutant "02_clobber_r15" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tmovl $0, %r15d\n" + src[m.end():]
'

# 3. Clobber %rsp via 32-bit write
run_mutant "03_clobber_rsp" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tmovl $0, %esp\n" + src[m.end():]
'

# 4. Arena displacement out of bounds (4096 > 4092)
run_mutant "04_arena_disp_4096" '
m = re.search(r"\tmovl (\d+)?\(%r14,(%r[a-z0-9]+),2\), (%[a-z0-9]+)\n", src)
assert m
mut = src[:m.start()] + f"\tmovl 4096(%r14,{m.group(2)},2), {m.group(3)}\n" + src[m.end():]
'

# 5. Arena scale != 2 (scale 4 escapes 8 GiB slab)
run_mutant "05_arena_scale_4" '
m = re.search(r"\tmovl (\d+)?\(%r14,(%r[a-z0-9]+),2\), (%[a-z0-9]+)\n", src)
assert m
d = m.group(1) or ""
mut = src[:m.start()] + f"\tmovl {d}(%r14,{m.group(2)},4), {m.group(3)}\n" + src[m.end():]
'

# 6. Overwrite saved return address at F(%rsp)
run_mutant "06_overwrite_ret_addr" '
m = re.search(r"(\tsubq \$(\d+), %rsp\n\tcmpq anf_stack_limit\(%rip\), %rsp\n\tjbe anf_trap\n)", src)
assert m
F = m.group(2)
mut = src[:m.end()] + f"\tmovl $0, {F}(%rsp)\n" + src[m.end():]
'

# 7. Read past incoming stack argument area
run_mutant "07_read_past_incoming_stack" '
m = re.search(r"(\tsubq \$(\d+), %rsp\n\tcmpq anf_stack_limit\(%rip\), %rsp\n\tjbe anf_trap\n)", src)
assert m
F = int(m.group(2))
mut = src[:m.end()] + f"\tmovl {F+80}(%rsp), %eax\n" + src[m.end():]
'

# 8. Remove stack_limit trap branch
run_mutant "08_missing_stack_limit_check" '
mut = src.replace("\tcmpq anf_stack_limit(%rip), %rsp\n\tjbe anf_trap\n", "", 1)
'

# 9. Remove roots_limit trap branch
run_mutant "09_missing_roots_limit_check" '
mut = src.replace("\tcmpq anf_roots_limit(%rip), %rax\n\tja anf_trap\n", "", 1)
'

# 10. Remove fid evenness check before indirect dispatch (in internal function, not anf_apply)
run_mutant "10_missing_fid_even_check" '
cut = src.index("anf_apply")
head, tail = src[:cut], src[cut:]
m = re.search(r"\ttestl \$1, %eax\n\tjnz anf_trap\n", head)
assert m, "no internal fid even check"
mut = head[:m.start()] + head[m.end():] + tail
'

# 11. Remove fid upper-bound check before indirect dispatch (in internal function)
run_mutant "11_missing_fid_bound_check" '
cut = src.index("anf_apply")
head, tail = src[:cut], src[cut:]
m = re.search(r"\tcmpl \$\d+, %eax\n\tjae anf_trap\n", head)
assert m, "no internal fid bound check"
mut = head[:m.start()] + head[m.end():] + tail
'

# 12. Unbalanced %r15 adjustment left dangling across return
run_mutant "12_unbalanced_r15_adjust" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\taddq $4, %r15\n" + src[m.end():]
'

# 13. Non-z32 64-bit register (%rdi = arena_base) used as arena index
run_mutant "13_non_z32_arena_index" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tmovq %r14, %rdi\n\tmovl (%r14,%rdi,2), %eax\n" + src[m.end():]
'

# 14. Disallowed instruction (syscall)
run_mutant "14_syscall" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tsyscall\n" + src[m.end():]
'

# 15. Disallowed external PLT call (system@PLT)
run_mutant "15_disallowed_plt_call" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tmovq %r14, %rdi\n\tmovq %r15, %rsi\n\tcall system@PLT\n" + src[m.end():]
'

# 16. Direct call to C entry stub (anf_main)
run_mutant "16_call_c_entry_stub" "$AFTER_PROLOGUE"'
mut = src[:m.end()] + "\tcall anf_main\n" + src[m.end():]
'

# 17. Dispatch table arity mismatch (insert an anf_fns3 target into anf_fns2)
run_mutant "17_table_arity_mismatch" '
m3 = re.search(r"anf_fns3:\n\t\.quad ([A-Za-z0-9_]+)\n", src)
m2 = re.search(r"(anf_fns2:\n)", src)
assert m3 and m2
mut = src[:m2.end()] + f"\t.quad {m3.group(1)}\n" + src[m2.end():]
'

# 18. Tamper anf_trap (replace ud2 with ret)
run_mutant "18_tamper_anf_trap" '
mut = src.replace("anf_trap:\n\tud2\n", "anf_trap:\n\tret\n", 1)
'

echo "Summary: $PASS rejected (expected), $FAIL accepted (unexpected)"
[ "$FAIL" -eq 0 ]
