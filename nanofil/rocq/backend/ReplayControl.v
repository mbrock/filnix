(** We change one instruction without moving a label or changing the
    number of lines. The second file must fail even when the first
    file passes. The offsets here test the checker, not an assembler. *)
From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm ImageEnvironment.
From Backend Require LocatedSelectExample ImageLines Amd64Labels.
From Backend Require Import ImageBuild.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition text := LocatedSelectExample.code.
Fixpoint mark (ls : list line) (a : positive) : ImageLines.rows := match ls with
  | [] => []
  | Label _ :: rest => (a,false) :: mark rest a
  | _ :: rest => (a,true) :: mark rest (Pos.succ a) end.
Definition rows := mark text 1%positive.
Definition names := flat_map (fun p => match nth_error text p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset rows (S p))]
  | _ => [] end) (seq 0 (List.length text)).
Definition symbols := Table (fun _ => names) [] (fun _ _ n => n) (fun _ => None)
  (fun _ => false) (fun _ => []) 16.
Fixpoint alter (ls : list line) : list line := match ls with
  | [] => []
  | Ins _ suf args :: rest => Ins "nop" suf args :: rest
  | l :: rest => l :: alter rest end.
Definition trial second := check symbols 0 (fun _ => LocatedSelectExample.md)
  (fun i => if Nat.eqb i 0 then text else second) (fun _ => rows) 2.
Example accepts : trial text = true.
Proof. vm_compute. reflexivity. Qed.
Example rejects : let changed := alter text in
  List.length changed = List.length text /\ Amd64Labels.unique_labels changed = true /\
  ImageLines.checked changed rows = true /\ replay LocatedSelectExample.md changed = false /\ trial changed = false.
Proof. vm_compute. repeat split. Qed.

Example wrong_address : check symbols 16 (fun _ => LocatedSelectExample.md)
  (fun _ => text) (fun _ => rows) 2 = false.
Proof. vm_compute. reflexivity. Qed.
