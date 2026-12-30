(** The assembler emits no bytes for a label. We give each run of
    labels the address of the line that follows it. The addresses in
    this example use the spacing of the sample memory image, so they
    test the linker without claiming to reproduce an ELF file. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Backend Require Import Asm Amd64Flow Amd64ProcedureLoop Amd64File.
From Backend Require ImageLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** We resume after the first label unless a call just pushed the
    address of that label. In that case the return must resume on
    the label itself. The table check rejects conflicting choices. *)
Fixpoint sample_rows (address : nat -> Z) (ls : list line) (p : nat) (saved : option nat) : ImageLines.rows :=
  match ls with
  | [] => []
  | l :: rest =>
    let q := match saved with Some i => i | None => match l with Label _ => S p | _ => p end end in
    let next := match l with Label _ => Some q | Ins "call" _ _ => Some (S p) | _ => None end in
    (Z.to_pos (address q),Nat.eqb p q) :: sample_rows address rest (S p) next
  end.

(** In a file with no external calls the table supplies every symbol
    address the machine needs. A file that calls another file supplies
    its own link map instead. *)
Definition runtime code table := mkLinkage (fun name => option_map (ImageLines.offset table) (label_pc code name))
  (fun _ _ => None) (fun _ _ => None).
Definition layout code table (accepted : ImageLines.checked code table = true) :
    addresses (runtime code table) code.
Proof.
  refine (ImageLines.build code table accepted 0 _ (runtime code table) (fun _ => None) _ _).
  - lia.
  - discriminate.
  - intros name pc At. cbn [runtime symbol_address]. now rewrite At.
Defined.

Lemma zero_width code table accepted : assembled (layout code table accepted).
Proof. apply ImageLines.faithful. Qed.
