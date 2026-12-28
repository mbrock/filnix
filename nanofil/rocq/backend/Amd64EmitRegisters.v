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

Definition all_assigned (rm : ZMap.t hreg) (ts : list nat) :=
  forall t, In t ts -> zmap_find_nat t rm <> None.

Lemma assigned_slots rm slots ins last :
  Forall (in_registers rm) ins -> insts_slot_ok rm slots ins last.
Proof.
  induction 1 as [|i ins Here All IH]; [exact I|].
  split; [|exact IH]. intros d t Def _ _ Absent.
  exfalso. apply (Here d); [apply in_or_app; now right|exact Absent].
Qed.

Lemma assigned_needs rm ins last :
  Forall (in_registers rm) ins -> all_assigned rm last ->
  all_assigned rm (insts_need ins last).
Proof.
  induction 1 as [|i ins Here All IH]; [auto|].
  intros End t. cbn [insts_need]. rewrite in_app_iff, live_without_list_in.
  intros [Use|[Later _]]; [apply Here, in_or_app; now left|now apply IH].
Qed.

(** ## Across a control-flow graph

    The reads include the operands of jumps and the
    inputs a [[phi]] selects on each edge. We walk the
    trace backwards to show that every value an earlier
    block must supply has a register. *)

Definition block_assigned rm rb :=
  Forall (in_registers rm) (rb_insts rb) /\
  all_assigned rm (rb_jump_uses rb) /\
  all_assigned rm (phi_defs_raw (rb_phis rb)) /\
  forall pred, all_assigned rm (phi_edge_uses_raw pred (rb_phis rb)).

Lemma assigned_at rm bs i b :
  Forall (block_assigned rm) bs ->
  nth_error bs i = Some b -> block_assigned rm b.
Proof.
  rewrite Forall_forall. intros All Found. apply All. now apply nth_error_In in Found.
Qed.

Lemma assigned_trace rm slots bs bi (tr : list (@cfg_edge_step Z)) :
  Forall (block_assigned rm) bs ->
  cfg_trace_slot_ok rm slots bs bi tr /\
  all_assigned rm (cfg_trace_need bs bi tr).
Proof.
  intro All. revert bi. induction tr as [|e tr IH]; intro bi.
  - cbn [cfg_trace_slot_ok cfg_trace_need]. destruct (nth_error bs bi) as [b|] eqn:Here.
    + destruct (assigned_at _ _ _ _ All Here) as (Ins & Jump & _).
      split; [now apply assigned_slots|now apply assigned_needs].
    + split; [exact I|intros t []].
  - cbn [cfg_trace_slot_ok cfg_trace_need].
    destruct (nth_error bs bi) as [b|] eqn:Here; [|split; [exact I|intros t []]].
    destruct (nth_error bs (ces_succ e)) as [next|] eqn:Next; [|split; [exact I|intros t []]].
    destruct (assigned_at _ _ _ _ All Here) as (Ins & Jump & _).
    destruct (assigned_at _ _ _ _ All Next) as (_ & _ & Def & Uses).
    destruct (IH (ces_succ e)) as [Slots Need].
    split.
    + split; [now apply assigned_slots|]. split; [|exact Slots].
      intros d t Defines _ _ Missing. exfalso. exact (Def d Defines Missing).
    + apply assigned_needs; [exact Ins|].
      intro t. rewrite !in_app_iff, live_without_list_in.
      intros [J|[U|[Later _]]]; [now apply Jump|now apply (Uses bi)|now apply Need].
Qed.

Theorem cfg_register_reads_agree cm params bs rm slots (tr : list (@cfg_edge_step Z))
    exit_ies values (mach : @mach_state Z) :
  rblocks_wf bs ->
  valid_alloc cm params bs rm = true ->
  Forall (block_assigned rm) bs ->
  cfg_trace_valid bs 0 tr exit_ies ->
  state_agrees rm slots params values mach ->
  cfg_trace_agrees rm slots bs 0 tr exit_ies values mach.
Proof.
  intros Wf Valid Assigned Run Entry.
  destruct (assigned_trace rm slots bs 0 tr Assigned) as [Slots Need].
  destruct (valid_alloc_sound cm params _ rm slots tr exit_ies Wf Valid Run Slots) as (_ & _ & Agree).
  - intros t Absent Here. exfalso. exact (Need t Here Absent).
  - exact (Agree values mach Entry).
Qed.

(** A returning block has no edges or jump operands.
    The trace consists of just the instructions. *)
Definition returning_block ins := [mkRBlock 0 [] [] ins []].

Theorem register_reads_agree cm params rm slots ins (trace : list (@inst_exec Z))
    values (mach : @mach_state Z) :
  valid_alloc cm params (returning_block ins) rm = true ->
  Forall (in_registers rm) ins ->
  insts_exec_wf ins trace ->
  state_agrees rm slots params values mach ->
  insts_reads_agree rm slots ins trace values mach.
Proof.
  intros Valid Assigned Run Entry.
  assert (Wf : rblocks_wf (returning_block ins)) by repeat constructor.
  assert (All : Forall (block_assigned rm) (returning_block ins)).
  { constructor; [|constructor]. split; [exact Assigned|].
    split; [intros t []|]. split; [intros t []|intros pred t []]. }
  exact (proj1 (cfg_register_reads_agree _ _ _ _ _ [] trace _ _ Wf Valid All Run Entry)).
Qed.
