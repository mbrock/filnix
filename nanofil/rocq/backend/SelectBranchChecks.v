(** The only call a plain branch can make is the slow path of a
    poll. The parallel moves on either edge can use scratch registers
    to break cycles, but none can transfer control to another file. *)
From Stdlib Require Import List String Bool.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit Regs SelectDriver SelectFused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Moves.
Variable allow : string -> bool.
Let safe := uninterrupted allow.

Lemma moves fuel ms acc : forallb safe acc = true -> forallb safe (compile_pmoves_fuel fuel ms acc) = true.
Proof.
  assert (Rev : forall xs ys, forallb safe xs = true -> forallb safe ys = true ->
    forallb safe (rev_append xs ys) = true).
  { intros xs ys X Y. rewrite rev_append_rev,forallb_app,Y,andb_true_r.
    apply forallb_forall. intros l I. apply in_rev in I. exact (proj1 (forallb_forall _ _) X l I). }
  revert ms acc. induction fuel as [|fuel IH]; intros [|m rest] acc A; cbn [compile_pmoves_fuel];
    try solve [apply Rev; [exact A|reflexivity]].
  destruct (pick_ready_pmove _ _) as [[next tail]|]; apply IH; apply Rev; try exact A.
  - destruct next as [[] width [r|off|] [[src|slot|]|n|g]];
      cbn [emit_one_pmove pmv_half pmv_dst pmv_src negb load_const_reg];
      repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [integer_immediate ?b ?n] => destruct (integer_immediate b n)
      end; reflexivity.
  - destruct (pmv_dst m); reflexivity.
Qed.
End Moves.

Local Definition safe := uninterrupted SelectExternal.runtime_name.

Lemma edge rc from t tag : forallb safe (redge_moves rc from t tag) = true.
Proof.
  unfold redge_moves. rewrite forallb_app. apply andb_true_iff. split.
  - destruct (build_phi_pmoves_acc _ _ _ _); [apply (moves SelectExternal.runtime_name)|]; reflexivity.
  - destruct t; [reflexivity|]. unfold rpollcheck,slot_load,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma arms rc from t u next : forallb safe (rselected_branch rc Ne t u from next) = true.
Proof.
  pose proof (edge rc from t "t") as T. pose proof (edge rc from u "f") as U.
  unfold rselected_branch. remember (redge_moves rc from t "t") as yes. remember (redge_moves rc from u "f") as no.
  repeat match goal with |- context [if ?v then _ else _] => destruct v end;
    rewrite ?forallb_app, ?T, ?U; reflexivity.
Qed.

Theorem runtime i f pl rc n eb v t u : eb_jump eb = EJumpPlain (PJump (JBranch v t u)) ->
  runtime_only (Item i f pl rc (Terminator n eb)) = true.
Proof.
  intro J. unfold runtime_only,allowed_calls,emitted. cbn [action context lowered]. rewrite J.
  cbn [rejump_lines rpjump_lines]. rewrite forallb_app. apply andb_true_iff. split; [|apply arms].
  destruct v as [a|z|g]; try reflexivity. destruct (nm_find a (rc_reg rc)) eqn:R; [reflexivity|].
  unfold rload. rewrite R. unfold with_slot. destruct (slot _ _); reflexivity.
Qed.
