#!/usr/bin/env bash
# Adversarial raw-binary mutation test suite for anf-sfi-verify-elf.
# Patches compiled ELF64 .so images directly at the byte level and asserts
# that every single mutant is rejected by the Rocq-extracted machine-code
# verifier.
set -euo pipefail

VERIFIER="${1:-./anf-sfi-verify-elf}"
SHA_SO="${2:-/tmp/anf-sfi-lower-work/sha_fast.so}"
BACKEND_SO="${3:-/tmp/anf-sfi-backend-work/backend-sfi.so}"

WORKDIR="$(mktemp -d /tmp/sfi-elf-mutants.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

echo "=== Baseline valid .so checks ==="
"$VERIFIER" "$SHA_SO"
"$VERIFIER" "$BACKEND_SO"

python3 - "$VERIFIER" "$SHA_SO" "$BACKEND_SO" "$WORKDIR" <<'PY'
import os, struct, subprocess, sys

verifier, sha_so, backend_so, workdir = sys.argv[1:5]

def load(path):
    with open(path, "rb") as f:
        return bytearray(f.read())

def parse_elf(data):
    e_phoff, e_shoff = struct.unpack_from("<QQ", data, 32)
    e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHH", data, 56)
    phdrs = []
    for i in range(e_phnum):
        p = e_phoff + 56 * i
        phdrs.append((p, struct.unpack_from("<IIQQQQQQ", data, p)))
    shstr_off, shstr_sz = struct.unpack_from("<QQ", data, e_shoff + 64 * e_shstrndx + 24)
    secs = {}
    for i in range(e_shnum):
        p = e_shoff + 64 * i
        nm_off, typ, flags, addr, off, size = struct.unpack_from("<IIQQQQ", data, p)
        end = data.index(b"\x00", shstr_off + nm_off)
        nm = data[shstr_off + nm_off:end].decode("ascii")
        secs[nm] = (p, typ, flags, addr, off, size)
    return phdrs, secs

def check_rejected(name, blob):
    out = os.path.join(workdir, name + ".so")
    with open(out, "wb") as f:
        f.write(blob)
    r = subprocess.run([verifier, out], capture_output=True, text=True)
    if r.returncode == 0:
        raise SystemExit(f"FAIL: mutant {name} was ACCEPTED! stdout={r.stdout}")
    msg = (r.stderr or r.stdout).strip().splitlines()[-1]
    print(f"PASS (rejected): {name:<26s} -> {msg}")

base = load(sha_so)
phdrs, secs = parse_elf(base)
_, _, _, text_addr, text_off, text_sz = secs[".text"]
_, _, _, ro_addr, ro_off, ro_sz = secs[".rodata"]
_, _, _, plt_addr, plt_off, plt_sz = secs[".plt"]
_, _, _, rela_addr, rela_off, rela_sz = secs[".rela.dyn"]
_, _, _, dyn_addr, dyn_off, dyn_sz = secs[".dynamic"]
_, _, _, dstr_addr, dstr_off, dstr_sz = secs[".dynstr"]

# 1. Inject syscall (0f 05) in .text (inside anf_run body)
m = bytearray(base)
m[text_off + 0x90:text_off + 0x92] = b"\x0f\x05"
check_rejected("01_inject_syscall", m)

# 2. Inject int $0x80 (cd 80) in .text
m = bytearray(base)
m[text_off + 0x90:text_off + 0x92] = b"\xcd\x80"
check_rejected("02_inject_int80", m)

# 3. NOP out stack-limit jbe guard in anf_run (0f 86 <4 bytes> -> 6x 90)
m = bytearray(base)
jbe_idx = m.index(b"\x0f\x86", text_off + 0x80, text_off + 0xc0)
m[jbe_idx:jbe_idx + 6] = b"\x90" * 6
check_rejected("03_nop_stack_guard", m)

# 4. NOP out roots-limit ja guard in anf_run (0f 87 <4 bytes> -> 6x 90)
m = bytearray(base)
ja_idx = m.index(b"\x0f\x87", text_off + 0x80, text_off + 0xc0)
m[ja_idx:ja_idx + 6] = b"\x90" * 6
check_rejected("04_nop_roots_guard", m)

# 5. Tamper anf_trap (0f 0b -> 90 c3)
m = bytearray(base)
assert m[text_off:text_off + 2] == b"\x0f\x0b"
m[text_off:text_off + 2] = b"\x90\xc3"
check_rejected("05_tamper_anf_trap", m)

# 6. Inflate anf_pool[0] word count by +1 in .rodata
m = bytearray(base)
pw = struct.unpack_from("<I", m, ro_off)[0]
struct.pack_into("<I", m, ro_off, pw + 1)
check_rejected("06_inflate_pool_count", m)

# 7. Corrupt first R_X86_64_RELATIVE addend by +1 (mid-instruction target)
m = bytearray(base)
for i in range(0, rela_sz, 24):
    r_off, r_info, r_add = struct.unpack_from("<QQq", m, rela_off + i)
    if (r_info & 0xffffffff) == 8:
        struct.pack_into("<q", m, rela_off + i + 16, r_add + 1)
        break
check_rejected("07_corrupt_relro_target", m)

# 8. Replace an allowlisted import name in .dynstr with "system"
m = bytearray(base)
sym_pos = m.index(b"anf_p_str_head", dstr_off, dstr_off + dstr_sz)
m[sym_pos:sym_pos + 14] = b"system\x00\x00\x00\x00\x00\x00\x00\x00"
check_rejected("08_unallowlisted_import", m)

# 9. Make PT_GNU_STACK executable (PF_R|PF_W|PF_X = 7)
m = bytearray(base)
for p, vals in phdrs:
    if vals[0] == 0x6474e551:
        struct.pack_into("<I", m, p + 4, 7)
check_rejected("09_exec_gnu_stack", m)

# 10. Make executable PT_LOAD writable (W+X = 7)
m = bytearray(base)
for p, vals in phdrs:
    if vals[0] == 1 and (vals[1] & 1):
        struct.pack_into("<I", m, p + 4, 7)
check_rejected("10_wx_pt_load", m)

# 11. Inject DT_INIT (tag 12) in .dynamic
m = bytearray(base)
struct.pack_into("<Q", m, dyn_off, 12)
check_rejected("11_inject_dt_init", m)

# 12. Corrupt first .plt stub (ff 25 -> eb fe)
m = bytearray(base)
m[plt_off:plt_off + 2] = b"\xeb\xfe"
check_rejected("12_corrupt_plt_stub", m)

# 13. NOP out call anf_native_enter@plt inside anf_main
m = bytearray(base)
m[text_off + 0x33:text_off + 0x38] = b"\x90" * 5
check_rejected("13_tamper_anf_main", m)

# 14. Corrupt anf_apply bounds check in sha_fast.so (find jae to trap inside last 512B of .text)
m = bytearray(base)
jae_idx = m.rindex(b"\x0f\x83", text_off, text_off + text_sz)
m[jae_idx:jae_idx + 6] = b"\x90" * 6
check_rejected("14_tamper_anf_apply_jae", m)

# 15. Inject 2-byte syscall into the 5.98 MB backend-sfi.so
mb = load(backend_so)
_, bsecs = parse_elf(mb)
_, _, _, _, bt_off, bt_sz = bsecs[".text"]
mb[bt_off + 0x100000:bt_off + 0x100002] = b"\x0f\x05"
check_rejected("15_backend_inject_syscall", mb)

# 16. Corrupt DT_HASH pointer in .dynamic (+4 bytes)
m = bytearray(base)
for i in range(0, dyn_sz, 16):
    tag, val = struct.unpack_from("<QQ", m, dyn_off + i)
    if tag == 4:
        struct.pack_into("<Q", m, dyn_off + i + 8, val + 4)
        break
check_rejected("16_corrupt_dt_hash", m)

# 17. Mark .rodata section writable (sh_flags 2 -> 3)
m = bytearray(base)
ro_sh_off = secs[".rodata"][0]
struct.pack_into("<Q", m, ro_sh_off + 8, 3)
check_rejected("17_writable_rodata_flags", m)

# 18. Corrupt anf_main export st_size in .dynsym (+1 byte)
m = bytearray(base)
_, _, _, _, dsym_off, dsym_sz = secs[".dynsym"]
for i in range(24, dsym_sz, 24):
    st_name, st_info, st_other, st_shndx, st_val, st_size = struct.unpack_from("<IBBHQQ", m, dsym_off + i)
    end = m.index(b"\x00", dstr_off + st_name)
    nm = m[dstr_off + st_name:end].decode("ascii")
    if nm == "anf_main":
        struct.pack_into("<Q", m, dsym_off + i + 16, st_size + 1)
        break
check_rejected("18_bad_export_st_size", m)

# 19. Extend RO PT_LOAD p_memsz to overlap RX PT_LOAD
m = bytearray(base)
rx_vaddr = next(vals[3] for _, vals in phdrs if vals[0] == 1 and (vals[1] & 1))
for p, vals in phdrs:
    if vals[0] == 1 and vals[1] == 4:
        struct.pack_into("<Q", m, p + 40, rx_vaddr + 16)
        break
check_rejected("19_overlapping_pt_load", m)

print("ALL 19/19 RAW-ELF BINARY MUTANTS REJECTED!")
PY
