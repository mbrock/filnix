(** The allocation theorem accounts for spills, frame
    slots and control flow. A block with all its operands
    in registers needs no hypotheses about slot layout.
    We show how to read the operand agreement directly
    from the assignment and the validator's answer. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Regs RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition in_registers (rm : ZMap.t hreg) ri :=
  forall t, In t (ri_uses ri ++ ri_defs ri) -> zmap_find_nat t rm <> None.

Lemma assigned_slots rm slots ins :
  Forall (in_registers rm) ins -> insts_slot_ok rm slots ins [].
Proof.
  induction 1 as [|i ins Here All IH]; [exact I|].
  split; [|exact IH]. intros d t Def _ _ Absent.
  exfalso. apply (Here d); [apply in_or_app; now right|exact Absent].
Qed.

Lemma assigned_needs rm ins t :
  Forall (in_registers rm) ins ->
  In t (insts_need ins []) -> zmap_find_nat t rm <> None.
Proof.
  induction 1 as [|i ins Here All IH]; [intros []|].
  cbn [insts_need]. rewrite in_app_iff, live_without_list_in.
  intros [Use|[Later _]]; [apply Here, in_or_app; now left|now apply IH].
Qed.

Definition returning_block ins := [mkRBlock 0 [] [] ins []].

Theorem register_reads_agree cm params rm slots ins trace values mach :
  valid_alloc cm params (returning_block ins) rm = true ->
  Forall (in_registers rm) ins ->
  insts_exec_wf ins trace ->
  state_agrees rm slots params values mach ->
  insts_reads_agree rm slots ins trace values mach.
Proof.
  intros Valid Assigned Run Entry.
  assert (Wf : rblocks_wf (returning_block ins)) by repeat constructor.
  destruct (valid_alloc_sound cm params _ rm slots [] trace Wf Valid Run
    (assigned_slots _ slots _ Assigned)) as (_ & _ & Agree).
  - intros t Absent Need. exfalso. exact (assigned_needs _ _ t Assigned Need Absent).
  - exact (proj1 (Agree values mach Entry)).
Qed.
