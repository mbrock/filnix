# Proof-certified SFI for arena-confined code

This document explains how nanofil compiles arena-confined functional code directly to native x86-64 shared objects, certifies their memory isolation with a Rocq-proved [[validator|verifier]], and links them without external `as` or `ld`. It extends [λANF on nanofil IR](lambda-anf.md) and [the Gallina backend](gallina-backend.md), and serves as both an architecture reference and a guide for frontends targeting the standalone 32-bit SFI intermediate representation.

## 1. Problem and thesis

The λANF pipeline in [AnfLower.v](../anf/lower/AnfLower.v) compiles erased Gallina programs over a single 32-bit `w` arena through checked nanofil IR and `Compile.compile_allocated`. That path already runs the full Gallina backend inside Fil-C at roughly 2.9× `ocamlopt`, and `libnanofil.so` serves PCRE2 in-process.

Profiling that path showed that the arena collector is no longer the bottleneck. Cheney evacuation accounts for under 2% of runtime, while native C over the same arena runs at roughly 1.02× `ocamlopt`. The remaining overhead comes from living inside Fil-C's dynamic ABI: per-call [[frame]] setup, per-access bounds checks and [[capability]] arithmetic, and register pressure from carrying capabilities alongside pointers.

Pure code over a 32-bit arena does not need dynamic per-access checks because arithmetic already confines every heap access. The arena slab spans 8 GiB plus a 4 KiB guard tail (`2^33 + 4096` bytes). When the compiler pins `%r14` to the immutable arena base and emits every arena load or store as `disp(%r14, %idx, 2)` with a 32-bit zero-extended index `%idx` and a constant displacement `0 <= disp <= 4092`, the highest byte touched satisfies:

```text
2 * idx + disp + 4 <= 2 * (2^32 - 1) + 4092 + 4 = 2^33 + 4094 < 2^33 + 4096
```

No runtime shift, mask, or bounds check is required on any arena load or store.

Instead of trusting the compiler, admission rests on a small x86-64 verifier proved sound once in Rocq. Fil-C then gains a second admission route under [[gimso|GIMSO]]: dynamic [[pizlonate|pizlonation]] for untrusted C, and proof-certified Software Fault Isolation (SFI) for arena-confined functional code. The theorem covers memory isolation, return-address integrity, and control-flow integrity; functional correctness remains a separate refinement problem.

## 2. Pipeline and trusted computing base

The SFI pipeline reuses nanofil's structured x86-64 representation in [Asm.v](../rocq/backend/Asm.v), its assembler in [Encode.v](../rocq/backend/Encode.v), and its ELF linker in [Elf.v](../rocq/backend/Elf.v). No AT&T assembly text round-trip and no external GNU `as` or `ld` sit on the certified shared-object path:

```diagram
  CertiRocq λANF (AnfNative.v)   or another arena frontend
       │
       ▼
  SfiIr.sfi_ir_module             32-bit SSA IR (w values, arena/root ops, tail calls)
       │
       ▼  SfiEmit.emit_sfi_module_lines  (untrusted liveness, linear-scan regalloc, codegen)
  list Backend.Asm.line           structured x86-64 with OMemScale SIB addressing
       │
       ├──▶ AnfSfiDecode.decode_sfi_lines ──▶ AnfSfiValid.sfi_valid (proved sound in Rocq)
       │                                            │  admit only when true
       ▼                                            ▼
  Backend.Encode.encode_lines ──▶ Backend.Elf.so_image ──▶ loadable ELF .so
```

Separating compilation from verification keeps the trusted computing base small:

- **Untrusted**: CertiRocq, `AnfLower.prepare`, [AnfNative.v](../anf/lower/AnfNative.v), [SfiEmit.v](../anf/lower/SfiEmit.v), header hint inference in [AnfSfiDecode.v](../anf/lower/AnfSfiDecode.v), and worklist inference in `infer_func`. A bug in any of these can produce a wrong answer or a rejected module, never an undetected escape from the sandbox.
- **Proved in Rocq**: the certificate checker `check_func_with` and top-level `sfi_valid` against the concrete x86-64 control-flow model in [AnfSfi.v](../anf/lower/AnfSfi.v), plus exact equivalence via `sfi_valid_eq` between the indexed fast verifier and its list specification.
- **Trusted boundary**: correspondence between the modeled instructions in `AnfSfi.v`, the decoder in `AnfSfiDecode.v`, the encoder in `Encode.v`, and the ELF linker in `Elf.v`. The C entry stubs `anf_main` and `anf_applyN`, along with the allowlisted runtime helpers `anf_lower_reserve` and `anf_p_*`, also sit on this boundary.

## 3. The SFI ABI and safety policy

Every sandboxed function executes under a fixed register convention and three explicit memory regions (`arena`, `roots`, and `stack`). Any frontend targeting [SfiIr.v](../anf/lower/SfiIr.v) or any verifier audit relies on the invariants below.

### Register roles

| Register | Width | Role inside the SFI island | Mutability rule |
| --- | --- | --- | --- |
| `%r14` | 64-bit | Arena slab base address | Immutable; any write is rejected |
| `%r15` | 64-bit | Shadow-root stack pointer (`rp`) | Adjusted only by verified `addq`/`subq` around calls |
| `%r12d` | 32-bit | Nursery bump pointer (`young_idx`) | Kept 32-bit zero-extended across all calls and returns |
| `%r13d` | 32-bit | Nursery limit (`nursery_end`) | Kept 32-bit zero-extended across all calls and returns |
| `%rsp` | 64-bit | Hardware stack pointer | Fixed frame `F`; restored before every `ret` or tail jump |
| `%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8`–`%r11`, `%rbx` | 32-bit | General allocatable registers (first 6 pass arguments) | Written only by 32-bit ops (`z32`), except verified `%rdi`/`%rsi` helper setup |
| `%rax` | 32/64-bit | Return value, scratch, roots-limit probe, and dispatch index | Guarded before indirect dispatch (`testl $1` and `cmpl $2*count`) |
| `%rbp` | 32/64-bit | Phi-move scratch and indirect-call table/target pointer | Loaded only from verified `.data.rel.ro` dispatch tables |

### Memory confinement and prologue guards

1. **Arena accesses**: Every arena load or store has the exact form `disp(%r14, %idx, 2)` where `0 <= disp <= 4092` and the verifier tracks `%idx` as 32-bit zero-extended (`as_z32 a idx = true`). Writing a 32-bit register on x86-64 zero-extends to 64 bits automatically, so ordinary 32-bit arithmetic produces verified indices with zero extra instructions.
2. **Stack frames**: Each function declares a fixed frame `F` that is either `0` or satisfies `0 < F <= 2^20` and `F mod 16 = 8`. On entry with `F > 0`, the prologue executes `subq $F, %rsp`, `cmpq anf_stack_limit(%rip), %rsp`, and `jbe anf_trap`. Stack stores may only target `[0, F)` (never touching the saved return address at `F(%rsp)`), while stack reads may also read caller-allocated incoming arguments in `[F + 8, F + 8 + 8 * (arity - 6))`. Every `ret` or tail jump requires `%rsp` to be restored first.
3. **Shadow roots**: Functions that save live values across collecting calls declare a root budget `R` with `0 <= 4 * R <= 2^20`. When `R > 0`, the prologue checks `leaq (4*R)(%r15), %rax`, `cmpq anf_roots_limit(%rip), %rax`, and `ja anf_trap`. Root loads and stores must stay in `[0, 4 * R)`, and calls that advance `%r15` with `addq $k, %r15` must restore it with `subq $k, %r15` before branching or returning.
4. **PIC-safe module-local limits**: Because [Elf.v](../rocq/backend/Elf.v) rejects `R_X86_64_PC32` relocations against undefined external symbols, each SFI shared object defines `anf_stack_limit` and `anf_roots_limit` as two 8-byte slots in its own `.bss` section. The C entry stubs (`anf_main` and `anf_applyN`) pass their addresses to `anf_native_enter` via `%rdx` and `%rcx`. Prologue checks therefore stay PC-relative with zero GOT indirection, and multiple SFI shared objects can coexist in one process without symbol collisions.

### Control-flow integrity and dispatch tables

- **Direct calls and jumps**: Local branches must target valid instruction offsets inside the current function with `%r15` unadjusted. Direct calls and tail jumps may target only internal functions in the module, and the verifier checks that all register arguments of the callee's arity are 32-bit zero-extended and that the caller's frame holds any outgoing stack arguments.
- **Indirect closure dispatch**: Every escaping closure of arity `N` appears in the `.data.rel.ro` table `anf_fnsN`. Before an indirect `call *%rbp` or `jmp *%rbp`, the verifier requires `testl $1, %eax; jnz anf_trap`, `cmpl $k, %eax; jae anf_trap` with `k <= 2 * length(table)`, `leaq anf_fnsN(%rip), %rbp`, and `movq (%rbp,%rax,4), %rbp`. Because `Elf.so_image` marks `.data.rel.ro`, `.got`, and `.dynamic` with `PT_GNU_RELRO` and sets `PT_GNU_STACK` to `RW`, dispatch tables become read-only after dynamic linking.
- **Trap and entry boundary**: `anf_trap` must contain strictly `ud2` (causing an immediate [[trap]]). The entry function `anf_run` is pinned to arity `0` so it cannot read past `anf_main`'s stack frame. Internal functions cannot call C entry stubs (`anf_main`, `anf_applyN`) or `anf_native_enter`; they may invoke only the explicit allowlist of runtime helpers (`anf_lower_reserve`, string primitives, and `Z` arithmetic primitives) with verified `%rdi = %r14` and `%rsi = %r15 + off`.

## 4. How the Rocq proof works

The formal development spans three modules in `nanofil/anf/lower/`:

- [AnfSfi.v](../anf/lower/AnfSfi.v) reuses [Amd64Word.v](../rocq/backend/Amd64Word.v) and [Amd64Memory.v](../rocq/backend/Amd64Memory.v) to define the single-step `sfi_step` and multi-step `sfi_exec` semantics over 64-bit byte memory, saved return addresses, `.data.rel.ro` dispatch tables, and allowlisted `StepRtCall` runtime transitions. Every unmodeled instruction maps to `IBad`, which steps to `StepFault`.
- [AnfSfiValid.v](../anf/lower/AnfSfiValid.v) defines the abstract domain `abs_state`, the single-instruction transfer function `check_ins_with`, the certificate checker `check_func_with`, the untrusted worklist solver `infer_func`, and the top-level checker `sfi_valid`.
- [AnfSfiSound.v](../anf/lower/AnfSfiSound.v) proves the master [[soundness]] theorem `anf_sfi_sound` with zero `Admitted` lemmas and zero extra axioms; `Print Assumptions anf_sfi_sound` prints `Closed under the global context`.

For any module with `sfi_valid p = true`, any valid sandbox layout `cfg_wf cfg p`, and any multi-step execution `sfi_exec cfg p n s0 s'` interleaved with allowlisted runtime helpers, `anf_sfi_sound` proves three properties simultaneously:

1. `sfi_step cfg p s' <> StepFault`: execution never faults on an unmapped access, invalid branch, or bad return.
2. `forall a, ~ in_sandbox cfg a -> st_mem s' a = st_mem s0 a`: every host byte outside `arena ∪ roots ∪ stack` stays bit-for-bit unchanged.
3. `exists bsp, read_at S64 (st_mem s') bsp = cfg_ret_code cfg None`: the host's saved return address at the bottom of the call stack is never overwritten.

### Keeping the fast verifier inside the proof

Naively scanning `sp_funcs`, `sp_tables`, `sp_rt`, and `length (sf_code f)` on every instruction made `sfi_valid` quadratic on large modules, and chaining `fun r => ...` closures for `as_z32` caused heavy allocation on diamond control-flow graphs. [AnfSfiValid.v](../anf/lower/AnfSfiValid.v) eliminates all three costs without expanding the trusted base:

- `build_env` indexes functions, tables (paired with precomputed `2 * length (st_entries t)`), and runtime entries once per module into hash-bucketed `ZMap` tables (`smap`), reusing `Maps.string_hash`.
- `z32_pack` materializes `gpr -> bool` into a flat 1-hop 16-register closure on every update and join (`z32_pack_eq`, `z32_set_eq`).
- `sfi_valid_eq` proves unconditional boolean equality between the indexed fast verifier and the original list-based specification, so `AnfSfiSound.v` simply rewrites `sfi_valid_eq` at the top of its proof.

On the full 1.37-million-instruction Gallina backend, that dropped standalone verification from 96.6 s to **2.76 s** (a 35× speedup, roughly 495,000 instructions per second).

## 5. Targeting `SfiIr` from another frontend

Stage 3 factored the 32-bit [[ssa|SSA]] intermediate representation and x86-64 code generator out of `AnfNative.v` so any arena-confined frontend can compile through the same certified `.so` pipeline. [SfiIr.v](../anf/lower/SfiIr.v) depends only on the Rocq standard library and `Backend.Text`, and [SfiEmit.v](../anf/lower/SfiEmit.v) implements block-level liveness analysis, linear-scan register allocation over the 9 general registers, parallel-move lowering, and structured `Backend.Asm.line` emission with zero dependency on `AnfLower`, `Term`, or CertiRocq.

| Type in `SfiIr.v` | Purpose |
| --- | --- |
| `nop` | 32-bit operand: virtual register `NV v` or immediate word `NC k` |
| `nalu`, `ncc` | 32-bit arithmetic/bitwise operators and comparison predicates |
| `ninst` | Straight-line ops: moves, `NLoadArena`, `NAllocBox`, `NLoadRoot`, `NStoreRoot`, ALU, comparisons, and direct, indirect, or runtime calls |
| `njump` | Block terminators: `NGoto` with block arguments, conditional branches, `NBranchReserve`, `NRet`, `NTailDirect`, `NTailInd`, and `NUnreachable` |
| `nblock`, `nfunc` | Parameterized basic [[block|blocks]] with cold-placement hints, and sandboxed functions |
| `sfi_ir_table`, `sfi_ir_module` | Read-only closure dispatch tables and a complete compilation unit passed to `SfiEmit.emit_sfi_module_lines` |

[SfiIrTest.v](../anf/lower/SfiIrTest.v) gives a complete self-contained example. Its helper `demo_box_sum` reserves 3 arena words (saving its two arguments in shadow roots across `anf_lower_reserve` on the slow path), allocates a two-field box, reloads both fields, and adds them, while `anf_run` invokes it indirectly through `anf_fns2`:

```coq
Definition demo_box_sum : nfunc :=
  mknf "demo_box_sum"%string 2%nat
    [ mknb 1 [] [NEntryArgs [1; 2]]
           (NBranchReserve 3 3 2 [NV 1; NV 2]) false;
      mknb 2 [3; 4]
           [ NAllocBox 5 2 [NV 3; NV 4];
             NLoadArena 6 (NV 5) 4;
             NLoadArena 7 (NV 5) 8;
             NAlu 8 AAdd (NV 6) (NV 7) ]
           (NRet (NV 8)) false;
      mknb 3 []
           [ NStoreRoot 0 (NV 1);
             NStoreRoot 1 (NV 2);
             NCallRt None "anf_lower_reserve"%string [NC 3] 2 true;
             NLoadRoot 9 0;
             NLoadRoot 10 1 ]
           (NGoto 2 [NV 9; NV 10]) true ].
```

Inside Rocq itself, `SfiIrTest.v` proves four theorems by `vm_compute`: `demo_sfi_valid` checks that `decode_sfi_lines (emit_sfi_module_lines demo_module)` passes `sfi_valid`, `demo_elf_magic` confirms the `\x7fELF` header of `verify_and_encode_so`, `demo_raw_elf_verified` runs the raw-ELF64 machine-code verifier `AnfSfiElfVerify.verify_sfi_elf` directly over the emitted `.so` bytes inside the Rocq kernel, and `demo_syscall_mutant_rejected` confirms that patching `0x0F 0x05` (`syscall`) into `.text` causes `verify_sfi_elf` to reject the image.

## 6. Building, running, and verifying

All SFI tools and proofs build on nanofil's pinned Rocq 9.3.0 + OCaml 5.5.2 + Zarith toolchain ([rocq-packages.nix](../nix/rocq-packages.nix)). You can build the verified derivation directly with Nix (`nix build .#nanofil-sfi` on macOS or `nix build .#checks.x86_64-linux.nanofil-sfi` on Linux), or load the local shell environment and build from `nanofil/anf/lower/`:

```sh
# Load the pinned Rocq 9.3.0 + OCaml + Zarith environment:
PE_THEORIES=1 . nanofil/rocq/scripts/glibc-tools/env.sh

# Build the lowering CLI (anf-lower), the standalone verifiers
# (anf-sfi-verify, anf-sfi-verify-elf), and all SFI Rocq proofs:
make -C nanofil/anf/lower all sfi

# Emit a verified, directly linked ELF shared object (no GNU as or ld):
nanofil/anf/lower/anf-lower --native-sfi-so program.ir program.so

# Or emit AT&T assembly text and run the standalone verifier:
nanofil/anf/lower/anf-lower --native-sfi program.ir > program.s
nanofil/anf/lower/anf-sfi-verify program.s

# Load and run a certified .so via dlopen (uses anf_native_rt.c + anf_prims.c):
cc -O2 -I nanofil/anf/lower/native -I nanofil/anf \
  nanofil/anf/lower/native/dlopen_driver.c \
  nanofil/anf/lower/native/anf_native_rt.c \
  nanofil/anf/anf_arena.c \
  nanofil/anf/lower/anf_prims.c \
  -ldl -rdynamic -o /tmp/dlopen-sfi-run
/tmp/dlopen-sfi-run ./program.so

# Run the 18-mutant assembly suite, the 19-mutant raw-ELF binary suite,
# and the Stage 4 live Fil-C entry-door suite:
bash nanofil/anf/lower/native/test-sfi-mutants.sh \
  nanofil/anf/lower/anf-sfi-verify program.s
nanofil/anf/lower/anf-sfi-verify-elf program.so
bash nanofil/anf/lower/test-sfi-elf-mutants.sh \
  nanofil/anf/lower/anf-sfi-verify-elf sha_fast.so backend-sfi.so
bash nanofil/anf/lower/sfi_door/test-stage4.sh

# Confirm zero axioms on the master soundness, encoder-decoder, and kernel ELF proofs:
printf 'From Anf Require Import AnfSfiSound AnfSfiEncodeSound SfiIrTest.\nPrint Assumptions anf_sfi_sound.\nPrint Assumptions decode_x86_raw_sound.\nPrint Assumptions encode_decode_cmp32_mem_dst.\nPrint Assumptions demo_raw_elf_verified.\n' \
  | rocq repl -q -R nanofil/rocq/theories Nanofil \
                 -R nanofil/rocq/backend Backend \
                 -R nanofil/anf/lower Anf
```

For full parity and benchmark suites, [test-lower.sh](../anf/lower/native/test-lower.sh) exercises all 14 lower-gate programs and [bench-backend.sh](../anf/lower/native/bench-backend.sh) exercises all 54 Gallina backend fixtures against `ocamlopt`.

## 7. Measured performance and verification results

The measurements in this section come from `swa` (AMD Ryzen 9 7950X3D).
Both commands in the table stop at assembly text. The separate
[Emacs Comphack experiment](../../experiments/emacs-comphack-nanofil/README.md#native-sfi-runs-the-compiler-inside-emacs)
also measures how long `shared-allocated` takes to assemble and link a
loadable library inside Emacs. Its `rx` input is Emacs Lisp, whereas
`rx.ir` here comes from PCRE2.

### Runtime performance

The table reports CPU-pinned median-of-5 wall times (`taskset -c 0`) against `ocamlopt`. Collection in `evacuate_word` stays at 1.91% to 1.95% of cycles.

| Input | Size | Command | SFI native | `ocamlopt` | Ratio |
| --- | --- | --- | --- | --- | --- |
| `rx.ir` | 358 KB | `compile` | 0.217 s | 0.191 s | 1.14× |
| `rx.ir` | 358 KB | `compile-allocated` | 0.269 s | 0.250 s | 1.08× |
| `lvm.ir` | 3,587 KB | `compile` | 2.150 s | 1.263 s | 1.70× |
| `lvm.ir` | 3,587 KB | `compile-allocated` | 1.571 s | 1.162 s | 1.35× |

### Verification throughput and end-to-end parity

- **Lower-gate parity**: All 14 programs in [test-lower.sh](../anf/lower/native/test-lower.sh) pass `sfi_valid` and match `ocamlopt` byte-for-byte under both default and 256-word stress nurseries, both via GNU `as`/`ld` and when loaded directly via `dlopen` from `--native-sfi-so` shared objects.
- **Gallina backend parity**: The full Gallina backend lowers to 1,579,526 lines of SFI assembly (4,151 sandboxed functions, 1,366,063 concrete instructions, 5 `.data.rel.ro` dispatch tables with 1,805 entries, and 6 C entry stubs) and matches `ocamlopt` on all 162 runs across 54 fixtures under default and 4,096-word stress nurseries.
- **Direct certified `.so` build**: `anf-lower --native-sfi-so` lowers, decodes (including strict `.rodata` `anf_pool`, `.bss`, `anf_main`, and `anf_applyN` checks), verifies, encodes, and links the entire Gallina backend into a 5,977,064-byte `backend-sfi.so` in **48.8 s** (with standalone `.s` verification taking **2.76 s**). Linking `nanofil/anf/backend/driver.c` directly against `backend-sfi.so` matches `ocamlopt` byte-for-byte on both `compile` and `compile-allocated` for `rx.ir` and `lvm.ir`.
- **Raw-ELF64 machine-code verification**: [anf-sfi-verify-elf](../anf/lower/AnfSfiElfVerify.v) disassembles and verifies all 14 stripped lower-gate `.so` binaries (0.003 s to 0.190 s each) and the full 5.98 MB `backend-sfi.so` (all 4,151 functions, all 1,366,063 x86-64 machine instructions, and all 5 `.data.rel.ro` dispatch tables, with zero `.symtab`) in **5.81 s** (roughly 235,000 raw x86-64 instructions per second), removing both `Backend.Encode` and `Backend.Elf` from the trusted computing base. It enforces unique allowlisted sections with exact `sh_flags`, `DT_HASH` consistency, non-overlapping `PT_LOAD` segments, exact `.dynsym` export attributes (`st_info`, `st_other`, `st_size`), and pairwise-disjoint entry stub intervals.
- **Adversarial [[mutant]] suites**: [test-sfi-mutants.sh](../anf/lower/native/test-sfi-mutants.sh) plants 18 policy violations against `sha_fast.s` and asserts that `anf-sfi-verify` rejects all 18: clobbering `%r14`, `%r15`, or `%rsp`; arena displacement `4096`; scale-4 arena addressing; overwriting the saved return address; reading past incoming stack arguments in `anf_run`; removing stack-limit, roots-limit, function-id evenness, or function-id bound checks; unbalanced `%r15` adjustment; non-`z32` arena index; `syscall`; disallowed PLT call; calling a C entry stub; dispatch-table arity mismatch; and tampering with `anf_trap`. [test-sfi-elf-mutants.sh](../anf/lower/test-sfi-elf-mutants.sh) plants 19 raw-byte binary mutations directly into `sha_fast.so` and `backend-sfi.so` (injecting `0f 05` `syscall` or `cd 80` `int $0x80`, NOPing stack-limit or roots-limit guards, tampering with `anf_trap`, inflating `.rodata` `anf_pool[0]`, shifting an `R_X86_64_RELATIVE` addend by `+1`, rewriting an import to `system`, marking `PT_GNU_STACK` executable or `PT_LOAD` `W+X`, injecting `DT_INIT`, corrupting `.plt`, tampering with `anf_main` or `anf_applyN`, corrupting `DT_HASH`, marking `.rodata` writable, altering an export `st_size`, and overlapping `PT_LOAD` ranges) and asserts that `anf-sfi-verify-elf` rejects all 19.

## 8. File map

| File | Role |
| --- | --- |
| [Asm.v](../rocq/backend/Asm.v), [Encode.v](../rocq/backend/Encode.v) | Structured x86-64 lines (`OMemScale`) and machine-code encoder verified against GNU `as` |
| [Elf.v](../rocq/backend/Elf.v) | Direct ELF shared-object linker (`so_image`) with `PT_GNU_RELRO` and `PT_GNU_STACK` |
| [SfiIr.v](../anf/lower/SfiIr.v) | Standalone 32-bit arena SFI SSA IR (`sfi_ir_module`) |
| [SfiEmit.v](../anf/lower/SfiEmit.v) | Standalone liveness, linear-scan register allocator, and `Asm.line` emitter |
| [SfiIrTest.v](../anf/lower/SfiIrTest.v) | Kernel `vm_compute` self-test of a hand-written non-λANF `sfi_ir_module`, including raw-ELF64 verification and `syscall` mutant rejection |
| [AnfNative.v](../anf/lower/AnfNative.v) | CertiRocq λANF → `SfiIr.sfi_ir_module` frontend |
| [AnfSfi.v](../anf/lower/AnfSfi.v) | Concrete x86-64 control-flow SFI machine model unified with `Backend.Amd64Machine` and proved to agree with `Backend.Amd64Step.step` (`sfi_step_agrees_amd64_step`) |
| [AnfSfiValid.v](../anf/lower/AnfSfiValid.v) | Fast indexed verifier `sfi_valid` and equivalence proof `sfi_valid_eq` |
| [AnfSfiSound.v](../anf/lower/AnfSfiSound.v) | Master soundness proof `anf_sfi_sound` including `rt_call_pre` (`Closed under the global context`) |
| [AnfSfiDecode.v](../anf/lower/AnfSfiDecode.v) | In-Rocq `Asm.line` decoder (`decode_sfi_lines`), stub/`.rodata`/`.bss` checker, and `verify_and_encode_so` |
| [AnfSfiDisasm.v](../anf/lower/AnfSfiDisasm.v) | Pure Rocq x86-64 machine-code decoder (`decode_x86_raw`) and canonical NOP matcher |
| [AnfSfiElfVerify.v](../anf/lower/AnfSfiElfVerify.v) | Pure Rocq ELF64 + machine-code verifier (`verify_sfi_elf` and `verify_sfi_elf_detail`) extracting verified `.bss` and `.rodata` offsets |
| [AnfSfiEncodeSound.v](../anf/lower/AnfSfiEncodeSound.v) | Zero-axiom `decode_x86_raw_sound` and complete encoder-decoder round-trip soundness proof between `Backend.Encode` and `AnfSfiDisasm` |
| [AnfSfiByteExec.v](../anf/lower/AnfSfiByteExec.v) | Concrete byte-level x86-64 fetch-decode-execute semantics (`byte_step`, `byte_exec`) over `Backend.Amd64Machine` and `Backend.Amd64Memory`, with PIC relocation invariance (`decode_x86_raw_shift`), lockstep simulation, and `byte_exec_sound` |
| [AnfSfiElfSound.v](../anf/lower/AnfSfiElfSound.v) | End-to-end raw-ELF64 soundness proof (`verify_sfi_elf_sound`, `verify_sfi_elf_top_sound`) constructing `cfg_wf`, `mem_wf`, and `loaded_prog_ok` directly from `verify_sfi_elf` at any runtime load bias |
| [AnfSfiExtract.v](../anf/lower/AnfSfiExtract.v), [sfi_verify_main.ml](../anf/lower/sfi_verify_main.ml) | Standalone OCaml CLI `anf-sfi-verify` for AT&T `.s` files |
| [AnfSfiElfExtract.v](../anf/lower/AnfSfiElfExtract.v), [sfi_verify_elf_main.ml](../anf/lower/sfi_verify_elf_main.ml) | Standalone OCaml CLI `anf-sfi-verify-elf` for raw ELF64 `.so` images and sealed `memfd`s |
| [anf_native_rt.c](../anf/lower/native/anf_native_rt.c), [dlopen_driver.c](../anf/lower/native/dlopen_driver.c) | Native SFI arena/nursery runtime and `dlopen` shared-object host runner |
| [test-lower.sh](../anf/lower/native/test-lower.sh), [bench-backend.sh](../anf/lower/native/bench-backend.sh), [test-sfi-mutants.sh](../anf/lower/native/test-sfi-mutants.sh), [test-sfi-elf-mutants.sh](../anf/lower/test-sfi-elf-mutants.sh), [test-stage4.sh](../anf/lower/sfi_door/test-stage4.sh) | Parity, benchmark, 18-mutant assembly, 19-mutant raw-ELF binary, and live Stage 4 Fil-C verification scripts |

## 9. Stage 4: Live Fil-C runtime entry door (prototype verified; upstream patch gated on Oracle review)

A standalone prototype entry door now lives in [sfi_door/](../anf/lower/sfi_door/) and runs the certified 5.98 MB `backend-sfi.so` live inside a `filcc`-compiled Fil-C process without modifying the Fil-C toolchain pin.

### Architecture of the entry door

- **Isolated native helpers** ([sfi_anf_arena.c](../anf/lower/sfi_door/sfi_anf_arena.c) and `ANF_SFI_HARDENED` [anf_prims.c](../anf/lower/anf_prims.c)): compiled natively against `libyolocimpl.so` so SFI code never touches Fil-C's heap. Every arena reserves the full `8 GiB + 8 KiB` virtual window as `PROT_NONE` (enabling `PROT_READ | PROT_WRITE` only on `[0, slab_bytes)`), enforces `< 2^48` bounds for `cfg_wf`, uses `__builtin_trap()` for `anf_oom`, and bounds-checks every untrusted header, string length, slice offset, list cycle, and shadow-root pointer coming from sandboxed code.
- **Capability-checked Fil-C bridge** ([filc_sfi_door.c](../anf/lower/sfi_door/filc_sfi_door.c)): exposes `pizlonated_filc_sfi_backend_compile` using Fil-C's native forwarder protocol. While entered in Fil-C, it validates all incoming capability pointers and alignment, copies the input IR bytes out of Fil-C memory, disables POSIX thread cancellation, and calls `filc_exit(my_thread)` so [[fugc|FUGC]] runs without waiting on the SFI island.
- **Sealed ELF admission, raw-ELF machine-code verification, and stack switch**: before `dlopen`, the door copies the `.so` into a sealed `memfd` (`F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL`) to eliminate path TOCTOU, rejects any `DT_INIT`, `DT_INIT_ARRAY`, `DT_PREINIT_ARRAY`, `DT_FINI`, `DT_FINI_ARRAY`, `DT_NEEDED`, `PT_TLS`, `PT_INTERP`, or `W+X` segment, and runs the pinned Rocq-extracted verifier `anf-sfi-verify-elf` directly on `/proc/self/fd/<fd>` via `execve` with an empty environment and `/dev/null` on standard input. After `dlopen`, it resolves the runtime load bias via `dladdr(anf_main).dli_fbase`, checks that the resolved `.bss` and `.rodata` addresses stay below `2^48`, binds `anf_stack_limit`, `anf_roots_limit`, `anf_pool`, and `pool_words` into `sfi_rt_set_thread_context`, and enforces them mandatorily inside `anf_native_enter` and `anf_lower_pool`. It blocks asynchronous signals (`pas_reasonably_fill_sigset`) strictly around a standalone SysV x86-64 stack-switch trampoline (`sfi_run_on_stack` with `%rbp` frame and DWARF CFI) onto a dedicated 64 MiB `mmap` stack with `PROT_NONE` guard pages at both ends.
- **Safe return to Fil-C**: after restoring the Fil-C stack and signal mask, the door calls `filc_enter(my_thread)`, allocates the output buffer via `filc_allocate`, roots it immediately via `filc_ptr_create_with_object` before calling `filc_store_ptr`, and re-checks `out_len_ptr` with `filc_check_write` immediately before writing.

### Live Fil-C verification results

Running [test-stage4.sh](../anf/lower/sfi_door/test-stage4.sh) with [filc_sfi_host.c](../anf/lower/sfi_door/filc_sfi_host.c) compiled by real `filcc` on `swa` against `backend-sfi.so` established:

- **Live binary-mutant rejection**: four live mutants are rejected over the sealed `memfd` before `dlopen` ever runs (`rc = -2`, `out = NULL`, `len = 0`): a constructor-bearing `evil_ctor.so` (0.000 s; constructor marker file absent), a 2-byte `syscall`-patched `backend-sfi.so` (0.023 s), an inflated `.rodata` `anf_pool[0]` `backend-sfi.so` (0.015 s), and a `backend-sfi.so` whose `anf_run` stack-limit `jbe` guard was replaced with NOPs (3.386 s, caught by `sfi_valid`).
- **Exact parity inside Fil-C with mandatory slot binding**: all 4 outputs (`rx.ir` and `lvm.ir`, `compile` and `compile-allocated`) pass full raw-ELF machine-code verification, mandatory `.bss`/`.rodata` binding, return valid Fil-C capabilities (`zhasvalidcap(out) == 1`), and match `ocamlopt` byte-for-byte.
- **Concurrent FUGC and signal stress**: 12 consecutive SFI compilations succeeded with exact parity while background Fil-C threads completed **194,215 concurrent FUGC cycles** and delivered **6,523 `SIGUSR1` signals** (22 coalesced deliveries safely deferred and run on the Fil-C stack after `filc_enter`).

The table below reports steady-state median-of-5 wall times inside the live `filcc` host process, including Fil-C input copy, `filc_exit`/`filc_enter`, and Fil-C GC output allocation, roughly 3× to 4.6× faster inside Fil-C than the checked-IR path (first-load raw-ELF verification of the 5.98 MB `backend-sfi.so` adds a one-time 5.8 s admission check cached for the process lifetime):

| Input | Command | Live Fil-C + SFI | `ocamlopt` | Ratio |
| --- | --- | --- | --- | --- |
| `rx.ir` | `compile` | 0.222 s | 0.191 s | 1.16× |
| `rx.ir` | `compile-allocated` | 0.269 s | 0.250 s | 1.08× |
| `lvm.ir` | `compile` | 2.341 s | 1.263 s | 1.85× |
| `lvm.ir` | `compile-allocated` | 1.631 s | 1.162 s | 1.40× |

### Remaining items before proposing a `libpizlo` runtime patch

Landing an official runtime door inside `runtime/libpizlo.nix` requires one remaining packaging step and a formal Oracle review:

- **Verifier packaging**: pin `anf-sfi-verify-elf` as a Nix store path compiled into `libpizlo` (or link a standalone non-OCaml C/Wasm build of the extracted verifier) and complete the Oracle review required by `AGENTS.md` before updating the Fil-C toolchain pin.

## 10. How SFI fits into nanofil's formal architecture

[formal.md](formal.md) keeps nanofil's formal claims separated so safety, functional correctness, and trap-freedom are never conflated. Proof-certified SFI sits directly alongside those existing stories rather than replacing them:

| Story | Modules | Quantifier and claim | Relation to SFI |
| --- | --- | --- | --- |
| **Checked-IR safety** (`valid_no_unchecked`) | `Validate.v`, `Soundness.v`, `PizlonateSoundness.v`, `Runtime.v` | For all validated checked-IR modules, dynamic capability checks prevent `unchecked` outcomes. | SFI is the static x86-64 binary counterpart (`anf_sfi_sound`, `verify_sfi_elf_top_sound`): it establishes GIMSO isolation for all verified ELF64 images without per-access capability checks. |
| **Per-program trap-freedom and external contracts** (`never_panics`) | `ExternalCalls.v`, `ExternalMachine.v`, `theories/logic/`, `rocq/glibc/` | For one linked Fil-C program, no Fil-C check ever fires, relative to `zsys_*` external-call contracts. | Viewed from Fil-C, an admitted SFI module plus its entry door is an `ExternalCalls.contract` whose memory isolation is proved rather than axiomatized. |
| **Constant-time poison** | `PoisonModel.v`, `PoisonLogic.v`, `TaintCheck.v` | Two-run secret noninterference over checked IR. | Orthogonal; SFI proves spatial and control-flow isolation, not secret timing independence. |
| **IR-to-x86-64 lowering correctness** | `Amd64Word.v`, `Amd64Memory.v`, `Amd64Machine.v`, `Amd64Step.v`, `Amd64Asm.v`, `Amd64Frame.v`, `Amd64DivisionStep.v` | Functional refinement from IR steps to typed straight-line x86-64 assembly. | `AnfSfi.v` shares `Amd64Word`, `Amd64Memory`, and `Amd64Machine` directly and proves `sfi_step_agrees_amd64_step` against `Backend.Amd64Step.step`, extending the shared machine model to control flow, calls, dispatch tables, and raw bytes. |
| **Binary encoding and linking** | `Asm.v`, `Encode.v`, `Elf.v` | Structured assembly lines to raw ELF64 `.so` bytes. | `AnfSfiDisasm.v`, `AnfSfiEncodeSound.v`, `AnfSfiElfVerify.v`, `AnfSfiByteExec.v`, and `AnfSfiElfSound.v` provide a pure Rocq decoder, encoder-decoder round-trip proof, raw-ELF64 verifier, and end-to-end byte-level soundness proof from ELF64 bytes to concrete x86-64 execution. |

### Completed and open unification seams

Four concrete seams connect the SFI development to the rest of nanofil's formal stack:

1. **Unified x86-64 machine semantics and raw-ELF execution bridge (completed)**: [AnfSfi.v](../anf/lower/AnfSfi.v) exports `Backend.Amd64Machine` directly and proves `sfi_step_agrees_amd64_step` against `Backend.Amd64Step.step`. [AnfSfiByteExec.v](../anf/lower/AnfSfiByteExec.v) defines concrete byte-level fetch-decode-execute semantics over `Amd64Machine`, `Amd64Memory`, and `AnfSfiDisasm.decode_x86_raw`, proves PIC relocation invariance (`decode_x86_raw_shift`), and proves multi-step soundness (`byte_exec_sound`). [AnfSfiElfSound.v](../anf/lower/AnfSfiElfSound.v) proves `verify_sfi_elf_sound` and `verify_sfi_elf_top_sound`: every raw ELF64 shared object accepted by `verify_sfi_elf` satisfies `cfg_wf`, `mem_wf`, and `loaded_prog_ok` at any runtime load bias, and therefore every concrete byte-level execution never faults, never modifies host memory outside `arena ∪ roots ∪ stack`, preserves the host return address, and satisfies every runtime-helper ABI precondition at every `.plt` call. All four theorems check with `Closed under the global context`.
2. **Fil-C external-call contract and boundary probes (open)**: state the SFI entry door as an `ExternalCalls.contract` with a [runtime-axioms.md](runtime-axioms.md)-style probe table (`axiom-sfi-*.c`), so a Fil-C host verified in `theories/logic/` can call an SFI module while preserving its `never_panics` proof.
3. **Shrinking the native helper TCB (open)**: `sfi_anf_arena.c` and `anf_prims.c` currently sit under `StepRtCall` as audited native C. Proving the pure helpers in nanofil's IR logic or lowering them through `SfiIr` shrinks the native runtime boundary to `anf_minor_gc`, `anf_lower_reserve`, and `filc_sfi_door.c`.
4. **Functional refinement for `SfiIr` (open)**: `anf_sfi_sound` and `verify_sfi_elf_top_sound` prove isolation, not that `AnfNative` or `SfiEmit` preserves Gallina behavior. Giving `SfiIr` a compact operational semantics and proving compiler refinement or translation validation to the unified x86-64 model would establish both GIMSO isolation and functional correctness for verified residents such as nanofil's own Gallina backend.
