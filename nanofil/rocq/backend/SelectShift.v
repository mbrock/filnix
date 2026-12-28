(** A variable shift reads its count from the low byte of RCX. The
    emitter uses this form even when the count and the shifted value
    come from the same argument. The file decoder must accept it
    before we can prove selection for integer arithmetic. *)

From Stdlib Require Import List String ZArith Arith.
From Nanofil Require Import Syntax.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Regs LocatedAllocation Amd64File
  Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64Survives Amd64StaticUsesLines
  Amd64LoopGuard Gimso SelectRep SelectFragment.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Shift.
Import IRNotation.
Definition self := ir_fn{ "export" "self"(W %"x") -> (RClass W) {
  @"entry": %"d" : W = Shl %"x", %"x" => ret %"d"
} }.
Definition instruction := ir{ %"d" : W = Shl %"x", %"x" }.
End Shift.

Definition shift_lines := [ins "mov" "l" [reg "r10d"; reg "ecx"];
                           ins "shl" "l" [reg "cl"; reg "r10d"]].

Example allocated_shift :
  let md := [IFunc Shift.self] in let sy := Abi.module_symbols md in
  Validate.valid md = Some true /\ plain_function Shift.self = true /\
  match Abi.lower_function sy Shift.self with
  | Some pl => match allocated_context sy Shift.self pl, allocated_blocks pl with
    | Some rc, [eb] => eb_insts eb = [EPlain 0 (PInst (FPlain Shift.instruction))] /\
      reinst_lines rc (eb_label eb) (EPlain 0 (PInst (FPlain Shift.instruction))) = shift_lines
    | _, _ => False end
  | None => False end.
Proof. vm_compute. repeat split. Qed.

(** The first line falls through, so no choice of located successor
    or permissions can avoid decoding the second line. *)
Theorem no_shift_fragment {rt code} (addrs : addresses rt code) c ge lo post pc l u :
  placed_at code pc shift_lines ->
  ~ fragment addrs c ge lo post shift_lines pc l u.
Proof.
  intros Here [_ Run]. specialize (Run (fun _ => false)).
  destruct Run as (l' & _ & [[_ [[op [Decode _]] _]] | (name & Target & _)]).
  - discriminate Decode.
  - specialize (Here O _ (eq_refl : nth_error shift_lines O = Some (ins "mov" "l" [reg "r10d"; reg "ecx"]))).
    rewrite Nat.add_0_r in Here. clear - Here Target. revert pc Here Target.
    induction code as [|a tail IH]; intros [|pc] Here Target; try discriminate Here.
    + injection Here as Eq. subst a. cbn [label_pc seek ins] in Target.
      destruct (label_pc tail name) as [[|j]|] eqn:E; try discriminate.
      destruct tail; [discriminate|]. cbn [label_pc] in E.
      destruct (seek name l), (label_pc tail name); discriminate.
    + cbn [label_pc] in Target. destruct (seek name a); [|discriminate].
      destruct (label_pc tail name) eqn:T; [|discriminate]. injection Target as Eq. subst n.
      apply (IH pc Here). assumption || reflexivity.
Qed.

Corollary shift_not_implemented md {rt code} (addrs : addresses rt code) c ge lo pc l u successor :
  placed_at code pc shift_lines -> represents md (call_machine c) l u ->
  ~ implements md c addrs ge lo shift_lines l u successor.
Proof.
  intros Here Rep Impl. exact (no_shift_fragment addrs c ge lo _ pc l u Here (Impl Rep pc Here)).
Qed.
