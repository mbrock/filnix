(** This module exercises the standalone 32-bit SFI compilation pipeline
    independently of CertiRocq and λANF. It constructs a small hand-written
    [SfiIr.sfi_ir_module] that allocates in the 32-bit arena, reloads fields,
    and performs an indirect call through a `.data.rel.ro` dispatch table,
    then checks by kernel reduction that [SfiEmit], [AnfSfiDecode],
    [AnfSfiValid.sfi_valid], [Backend.Encode], and [Backend.Elf.so_image]
    accept the module and produce a valid ELF shared-object header. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Maps.
From Anf Require Import SfiIr SfiEmit SfiWasm AnfSfi AnfSfiValid AnfSfiDecode AnfSfiElfVerify.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Hand-Written SFI IR Example

    The helper `demo_box_sum` takes two 32-bit words, reserves three words
    in the nursery (invoking `anf_lower_reserve` on the slow path with both
    inputs saved in shadow roots), allocates a two-field box, reloads both
    fields from the arena, and returns their sum. The entry point `anf_run`
    invokes `demo_box_sum` indirectly through the arity-2 dispatch table. *)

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

Definition demo_run : nfunc :=
  mknf "anf_run"%string 0%nat
    [ mknb 1 []
           [ NCallInd 1 2%nat 0 1 (NC 1) [NC 20; NC 22] 0 ]
           (NRet (NV 1)) false ].

Definition demo_module : sfi_ir_module :=
  mksfimod
    demo_run
    [demo_box_sum]
    [mksfitbl 2%nat 0 ["demo_box_sum"%string]]
    [].

(** ## Kernel Verification of the Standalone Pipeline

    These theorems run completely inside Rocq without touching [AnfLower]
    or OCaml extraction, demonstrating that [SfiIr] and [SfiEmit] form a
    self-contained certified ELF backend whose raw emitted ELF64 bytes are
    accepted by [AnfSfiElfVerify.verify_sfi_elf] and rejected when mutated
    with an illegal `syscall` instruction. *)

Theorem demo_sfi_valid :
  match decode_sfi_lines (emit_sfi_module_lines demo_module) with
  | Some p => sfi_valid p
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Definition demo_so_bytes : list Z :=
  match verify_and_encode_so (emit_sfi_module_lines demo_module) with
  | inl bs => bs
  | inr _ => []
  end.

Theorem demo_elf_magic :
  firstn 4 demo_so_bytes = [127; 69; 76; 70].
Proof. vm_compute. reflexivity. Qed.

Definition bytes_to_map (bs : list Z) : ZMap.t Z :=
  snd (fold_left (fun acc b => (fst acc + 1, ZMap.add (fst acc) b (snd acc)))
                 bs (0, ZMap.empty Z)).

Definition lookup_byte (m : ZMap.t Z) (i : Z) : Z :=
  match ZMap.find i m with
  | Some b => b
  | None => 0
  end.

Theorem demo_raw_elf_verified :
  let m := bytes_to_map demo_so_bytes in
  match verify_sfi_elf (Z.of_nat (length demo_so_bytes)) (lookup_byte m) with
  | ElfOk info => (sei_funcs info, sei_tables info, sei_pool_words info)
  | ElfErr _ => (0%nat, 0%nat, -1)
  end = (2%nat, 1%nat, 0).
Proof. vm_compute. reflexivity. Qed.

(** Patching `0x0F 0x05` (`syscall`) into `anf_run` inside `.text` (right
    after `anf_trap` and `anf_main` at offset `0x1060`) must cause
    [verify_sfi_elf] to reject the image during machine-code disassembly. *)
Theorem demo_syscall_mutant_rejected :
  let m0 := bytes_to_map demo_so_bytes in
  let m1 := ZMap.add 4192 15 (ZMap.add 4193 5 m0) in
  match verify_sfi_elf (Z.of_nat (length demo_so_bytes)) (lookup_byte m1) with
  | ElfOk _ => false
  | ElfErr _ => true
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** The standalone WebAssembly 32-bit backend compiles the same [demo_module]
    into a binary module beginning with the standard `\0asm` magic bytes and
    version `1`. *)
Definition demo_wasm_bytes : list Z := emit_sfi_wasm demo_module.

Theorem demo_wasm_magic :
  firstn 8 demo_wasm_bytes = [0; 97; 115; 109; 1; 0; 0; 0].
Proof. vm_compute. reflexivity. Qed.
