(** When two files call the same imported function, the linker can
    keep one copy of the code that calls it. We use synthetic addresses
    to check that the files can share this [[thunk]] without sharing
    the functions that call it. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax.
From Nanofil Require IRNotation.
From Backend Require Import Asm Layout Amd64Compiled Amd64AuditCompiler ImageEnvironment.
From Backend Require SelectImportExample Regs ImageLines.
From Backend Require Ownership Placement ImageBuild ReplayControl GetterReturn.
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

(** The third file defines a variadic function. Its signature does not
    override the two callers' shared entry. Both callers must still
    find its [[getter]] at the same address. *)
Module Third.
Import IRNotation.
Definition provider := [IFunc ir_fn{ "export" "inner"(P %"p") -> (RClass P) {
  @"start": %"cursor" : P = VaArgs #8 => ret %"p"
} }].
Definition source i := if Nat.eqb i 2 then provider else md.
Definition body := Eval vm_compute in match force_pieces (Regs.module_code_allocated provider) with
  | Some os => output_lines os | None => [] end.
Definition code i := if Nat.eqb i 2 then body else text.
Definition rows i := if Nat.eqb i 2 then ReplayControl.mark body 2048%positive else points i.
Definition labels_at i := flat_map (fun p => match nth_error (code i) p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset (rows i) (S p))]
  | _ => [] end) (seq 0 (List.length (code i))).
Definition getter := "pizlonated_inner".
Definition address := Eval vm_compute in match Amd64ProcedureLoop.label_pc body getter with
  | Some p => ImageLines.offset (rows 2) p | None => 0%Z end.
Definition image targets := Table (fun i => labels_at i ++ if Nat.eqb i 2 then [] else
  (getter,targets i) :: tl helpers_at) [] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16%Z.
Definition check targets := Placement.check (image targets) 0 source code rows 3 same (symbol (image targets)) spans.
End Third.
Import Third.
Example accepted : ImageBuild.check (image (fun _ => address)) 0 source code rows 3 = true /\
  check (fun _ => address) = true.
Proof. vm_compute. split; reflexivity. Qed.
Example different : check (fun i => if Nat.eqb i 0 then address else (address+1)%Z) = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_line : check (fun _ => (address+1)%Z) = false.
Proof. vm_compute. reflexivity. Qed.

(** Either copy may belong to the provider. The other file may not
    claim the same label, and the provider must enter at that label. *)
Example local_provider : let r := match Amd64ProcedureLoop.label_pc body getter with
  | Some p => p | None => 0 end in
  let inside := Placement.inside 0 source code rows in
  inside 2 0 2 r getter address = true /\ inside 0 2 2 r getter address = true /\
  inside 2 2 2 r getter address = false /\
  inside 2 0 2 (S r) getter (address+1)%Z = false /\
  Placement.inside 0 source (fun _ => body) (fun _ => rows 2) 2 0 2 r getter address = false.
Proof. vm_compute. repeat split. Qed.

(** The discarded caller pushes the same word as the kept caller.
    The provider's return therefore selects file zero for both calls. *)
Example discarded : nth_error (code 1) 143 = Some (ins0 "call" [plt getter]) /\
  let x := ImageLines.offset (rows 1) 144 in
  ImageLines.lookup (rows 1) x = Some 144 /\ ImageLines.lookup (rows 2) x = None /\
  Ownership.locate 3 rows 0 x = Some (Fin.F1,144) /\
  Ownership.locate 3 rows 0 x <> Some (Fin.FS Fin.F1,144).
Proof. vm_compute. repeat split. discriminate. Qed.

Example first_refusal :
  let files := ImageBuild.files (image (fun _ => address)) 0 source code rows 3 (proj1 accepted)
    (fun _ _ => None) (Helpers (fun _ _ => None) (fun _ _ => None)) (fun _ _ => None) in
  let locate := Ownership.locate 3 rows 0 in let provider := Fin.FS (Fin.FS Fin.F1) in
  GetterReturn.checked files locate Fin.F1 (TAtom "inner") provider = true /\
  GetterReturn.refusal files locate (Fin.FS Fin.F1) (TAtom "inner") provider = Some 143.
Proof. vm_compute. split; reflexivity. Qed.
