(** When two files call the same imported function, the linker can
    keep one copy of the code that calls it. We use synthetic addresses
    to check that the files can share this [[thunk]] without sharing
    the functions that call it. *)
From Stdlib Require Import List String ZArith Bool.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler ImageEnvironment.
From Backend Require SelectImportExample Regs ImageLines.
From Backend Require Ownership Placement ImageBuild ReplayControl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition md := SelectImportExample.program.
Definition text := Eval vm_compute in match force_pieces (Regs.module_code_allocated md) with
  | Some os => output_lines os | None => [] end.
Definition shared := "pizlonatedFI1073_inner".
Definition spans : list Ownership.span := [(1,132,0,132,69,shared)].
Definition indices := seq 0 (List.length text).
Definition marks := Eval vm_compute in ReplayControl.mark text 1%positive.
Definition points i := map (fun p =>
  let '(a,keep) := nth p marks (1%positive,false) in
  if Nat.eqb i 0 || ((131 <=? p) && (p <? 201)) then (a,keep)
  else ((a+1024)%positive,keep)) indices.
Definition helpers_at : list (string * Z) :=
  [("pizlonated_inner",4096%Z);("filc_cc_rets_check_failure",4104%Z);
   ("filc_check_function_call_fail",4112%Z)].
Definition inventory pts := Table (fun i => helpers_at ++ flat_map (fun p => match nth_error text p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset (pts i) (S p))]
  | _ => [] end) indices) [] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16%Z.
Definition replay pts := ImageBuild.check (inventory pts) 0 (fun _ => md) (fun _ => text) pts 2.
Definition test pts := Placement.check (inventory pts) 0 (fun _ => md) (fun _ => text) pts 2.
Definition same (_ : nat) := 0.
Definition relocate pts := symbol (inventory pts).

Example folded : replay points = true /\ test points same (relocate points) spans = true /\
  ImageLines.lookup (points 1) (ImageLines.offset (points 0) 131) = Some 132 /\
  Ownership.locate 2 points 0 (ImageLines.offset (points 1) 131) = Some (Fin.F1,132).
Proof. vm_compute. repeat split. Qed.

Example conflict : let both := fun _ : nat => points 0 in
  replay both = true /\ test both same (relocate both) spans = false.
Proof. vm_compute. repeat split. Qed.

(** A forged range accounts for every shared address. The checker
    rejects it because it does not match the compiler's plan. *)
Example forged : let both := fun _ : nat => points 0 in
  let fake := [(1,0,0,0,List.length text,shared)] in
  Ownership.covered 2 fake (Ownership.all 2 both) = true /\
  forallb (Ownership.selected 2 both (Ownership.all 2 both)) fake = true /\
  test both same (relocate both) fake = false.
Proof. vm_compute. repeat split. Qed.

Example missing : test points same (relocate points) [] = false.
Proof. vm_compute. reflexivity. Qed.
Example split_units : test points (fun i => i) (relocate points) spans = false.
Proof. vm_compute. reflexivity. Qed.
Example disagree : test points same (fun i s => if Nat.eqb i 1 && String.eqb s "pizlonated_inner"
  then Some 4120%Z else relocate points i s) spans = false.
Proof. vm_compute. reflexivity. Qed.
