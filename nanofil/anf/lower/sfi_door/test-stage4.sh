#!/usr/bin/env bash
# End-to-end Stage 4 live Fil-C entry-door verification, multi-mutant rejection,
# concurrent FUGC/SIGUSR1 stress, and benchmark harness.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOWER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"

VERIFIER="${VERIFIER:-$LOWER_DIR/anf-sfi-verify-elf}"
BACKEND_SO="${BACKEND_SO:-/tmp/anf-sfi-backend-work/backend-sfi.so}"
RX_IR="${RX_IR:-/tmp/anf-sfi-backend-work/rx.ir}"
LVM_IR="${LVM_IR:-/tmp/anf-sfi-backend-work/lvm.ir}"
OUT_DIR="${OUT_DIR:-/tmp/stage4-out}"

LIBPAS="${LIBPAS:-/nix/store/1ph1l0a0yj03ima9sr1hb9h721pahqrj-libpas-src/libpas/src/libpas}"
YOLO_INC="${YOLO_INC:-/nix/store/4qkbd8sibk6mr3z2g0v2idrrk3spzz99-yolo-glibc-impl-2.44/include}"
YOLO_LIB="${YOLO_LIB:-/nix/store/5lkncznz9q5qs1x6nyz4m6cp8vynm5y9-yolo-glibc/lib}"
OS_INC="${OS_INC:-/nix/store/f68gfn7wdpfg4k4m558b02cl3fh6msaw-linux-headers-7.3/include}"
FILCC="${FILCC:-/nix/store/0g4gm9r1k7gw6wsn0kzkawi2kq1rp3qr-filc-cc-wrapper-/bin/clang}"
HOST_CLANG="${HOST_CLANG:-/nix/store/3yg3xinb4b2b35kggrizqkb6l7wzik4x-clang-23.1.0/bin/clang}"

for req in "$VERIFIER" "$BACKEND_SO" "$RX_IR" "$LVM_IR" "$FILCC" "$HOST_CLANG"; do
  if [ ! -e "$req" ]; then
    echo "missing required path: $req" >&2
    exit 1
  fi
done

mkdir -p "$OUT_DIR"
CLANG_RES="$("$HOST_CLANG" -print-resource-dir)"

echo "=== Building libfilc_sfi_door.so (pinned verifier: $VERIFIER) ==="
"$HOST_CLANG" -O2 -shared -fPIC -nostdinc \
  -isystem "$CLANG_RES/include" -isystem "$YOLO_INC" -isystem "$OS_INC" \
  -I"$LIBPAS" -I"$LOWER_DIR" \
  -DANF_SFI_HARDENED=1 \
  -DSFI_VERIFIER_PATH="\"$VERIFIER\"" \
  "$SCRIPT_DIR/filc_sfi_door.c" \
  "$SCRIPT_DIR/sfi_anf_arena.c" \
  "$LOWER_DIR/anf_prims.c" \
  -nostdlib -Wl,-rpath,"$YOLO_LIB" -L"$YOLO_LIB" -lyoloc -lyolocimpl \
  -o "$OUT_DIR/libfilc_sfi_door.so"

echo "=== Building filc_sfi_host with real filcc ==="
"$FILCC" -O2 "$SCRIPT_DIR/filc_sfi_host.c" \
  -L"$OUT_DIR" -Wl,-rpath,"$OUT_DIR" -lfilc_sfi_door -lpthread \
  -o "$OUT_DIR/filc_sfi_host"

echo "=== Building 4 live Stage 4 negative mutants ==="
CTOR_MARKER="$OUT_DIR/evil_ctor_ran.marker"
rm -f "$CTOR_MARKER"
cat > "$OUT_DIR/evil_ctor.c" <<EOF
#include <fcntl.h>
#include <unistd.h>
__attribute__((constructor))
static void pwn(void) {
    int fd = open("$CTOR_MARKER", O_CREAT | O_WRONLY, 0644);
    if (fd >= 0) close(fd);
}
int anf_main(void *a, void *b) { (void)a; (void)b; return 0; }
EOF
"$HOST_CLANG" -O2 -shared -fPIC "$OUT_DIR/evil_ctor.c" -o "$OUT_DIR/evil_ctor.so"

python3 - "$BACKEND_SO" "$OUT_DIR" <<'PY'
import struct, sys

src_path, out_dir = sys.argv[1], sys.argv[2]
data = bytearray(open(src_path, "rb").read())

e_shoff = struct.unpack_from("<Q", data, 40)[0]
e_shnum = struct.unpack_from("<H", data, 60)[0]
e_shstrndx = struct.unpack_from("<H", data, 62)[0]
shstr_off = struct.unpack_from("<Q", data, e_shoff + 64 * e_shstrndx + 24)[0]

secs = {}
for i in range(e_shnum):
    p = e_shoff + 64 * i
    no, st, fl, ad, of, sz = struct.unpack_from("<IIQQQQ", data, p)
    end = data.index(0, shstr_off + no)
    nm = data[shstr_off + no:end].decode()
    secs[nm] = (p, ad, of, sz)

_, _, text_off, text_sz = secs[".text"]
_, _, ro_off, ro_sz = secs[".rodata"]

# 1. Patch 0x0F 0x05 (syscall) inside .text
m1 = bytearray(data)
m1[text_off + 256] = 0x0F
m1[text_off + 257] = 0x05
open(f"{out_dir}/backend-sfi-syscall.so", "wb").write(m1)

# 2. Inflate .rodata anf_pool[0] word count by +1
m2 = bytearray(data)
pw = struct.unpack_from("<I", m2, ro_off)[0]
struct.pack_into("<I", m2, ro_off, pw + 1)
open(f"{out_dir}/backend-sfi-pool.so", "wb").write(m2)

# 3. NOP out a stack-limit guard `jbe anf_trap` after `cmpq anf_stack_limit(%rip), %rsp` (48 3b 25)
m3 = bytearray(data)
idx = m3.find(b"\x48\x3b\x25", text_off, text_off + text_sz)
assert idx != -1, "could not locate stack-limit cmpq"
jbe_pos = idx + 7
if m3[jbe_pos] == 0x76:
    m3[jbe_pos:jbe_pos + 2] = b"\x90\x90"
elif m3[jbe_pos:jbe_pos + 2] == b"\x0f\x86":
    m3[jbe_pos:jbe_pos + 6] = b"\x90" * 6
else:
    raise AssertionError(f"unexpected guard jump opcode: {m3[jbe_pos]:#x}")
open(f"{out_dir}/backend-sfi-nopguard.so", "wb").write(m3)
PY

echo "=== Running live Fil-C host (4 mutants + 4 parity + FUGC/SIGUSR1 stress + median-of-5) ==="
"$OUT_DIR/filc_sfi_host" \
  "$BACKEND_SO" "$RX_IR" "$LVM_IR" "$OUT_DIR" \
  "$OUT_DIR/evil_ctor.so" \
  "$OUT_DIR/backend-sfi-syscall.so" \
  "$OUT_DIR/backend-sfi-pool.so" \
  "$OUT_DIR/backend-sfi-nopguard.so"

if [ -e "$CTOR_MARKER" ]; then
  echo "CRITICAL FAIL: evil_ctor.so constructor executed!" >&2
  exit 1
fi
echo "  evil_ctor marker absent: PASS"

if [ -f "$OUT_DIR/ref_rx_compile.s" ]; then
  for name in rx_compile rx_alloc lvm_compile lvm_alloc; do
    cmp -s "$OUT_DIR/$name.s" "$OUT_DIR/ref_$name.s"
    echo "  byte-for-byte parity $name.s vs ref_$name.s: PASS"
  done
fi
echo "=== STAGE 4 PASS ==="
