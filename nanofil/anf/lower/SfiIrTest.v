(** This module exercises the standalone 32-bit SFI compilation pipeline
    independently of CertiRocq and λANF. It constructs a small hand-written
    [SfiIr.sfi_ir_module] that allocates in the 32-bit arena, reloads fields,
    and performs an indirect call through a `.data.rel.ro` dispatch table,
    then checks by kernel reduction that [SfiEmit], [AnfSfiDecode],
    [AnfSfiValid.sfi_valid], [Backend.Encode], and [Backend.Elf.so_image]
    accept the module and produce a valid ELF shared-object header. *)

From Stdlib Require Import String ZArith List Bool.
From Anf Require Import SfiIr SfiEmit AnfSfi AnfSfiValid AnfSfiDecode.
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

    Both theorems run completely inside Rocq without touching [AnfLower]
    or OCaml extraction, demonstrating that [SfiIr] and [SfiEmit] form a
    self-contained certified ELF backend. *)

Theorem demo_sfi_valid :
  match decode_sfi_lines (emit_sfi_module_lines demo_module) with
  | Some p => sfi_valid p
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem demo_elf_magic :
  match verify_and_encode_so (emit_sfi_module_lines demo_module) with
  | inl bs => firstn 4 bs
  | inr _ => []
  end = [127; 69; 76; 70].
Proof. vm_compute. reflexivity. Qed.
