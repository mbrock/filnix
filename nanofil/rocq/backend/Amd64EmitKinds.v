(** We connect a check in any instruction of an
    emission plan to its failure handler. Several
    instructions can use the same handler. The emitter
    collects the kinds across all blocks and drops
    duplicates as it goes. *)

From Stdlib Require Import List Bool ZArith Lia.
From Backend Require Import Plan Layout EmitInst Emit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma kinds_equal a b : kind_eqb a b = true -> a = b.
Proof.
  destruct a as [n w al], b as [m v av]. unfold kind_eqb.
  cbn [ck_size ck_write ck_align]. rewrite !andb_true_iff, !Z.eqb_eq.
  intros [[Size Write] Align]. subst. now destruct w,v.
Qed.

Lemma kinds_inserted k x ks : In k (kind_insert x ks) <-> k = x \/ In k ks.
Proof.
  induction ks as [|y ys IH].
  - cbn [kind_insert In]. intuition congruence.
  - cbn [kind_insert]. destruct (kind_eqb x y) eqn:Same.
    + apply kinds_equal in Same. subst y. cbn [In]. intuition congruence.
    + destruct (kind_leb x y); cbn [In]; [|rewrite IH]; intuition congruence.
Qed.

Definition record_kind ks pi :=
  match inst_check_kind pi with Some k => kind_insert k ks | None => ks end.

Lemma instruction_kinds k pis acc :
  In k (fold_left record_kind pis acc) <->
  In k acc \/ exists pi, In pi pis /\ inst_check_kind pi = Some k.
Proof.
  revert acc. induction pis as [|pi rest IH]; intro acc.
  - cbn [fold_left In]. split; [now left|intros [H|[x [[] _]]]; exact H].
  - cbn [fold_left]. rewrite IH.
    assert (Step : In k (record_kind acc pi) <-> In k acc \/ inst_check_kind pi = Some k).
    { unfold record_kind. destruct (inst_check_kind pi); [rewrite kinds_inserted|]; intuition congruence. }
    rewrite Step. split.
    + intros [[Old|Hit]|[x [More Hit]]]; [now left| |].
      * right. exists pi. split; [now left|exact Hit].
      * right. exists x. split; [now right|exact Hit].
    + intros [Old|[x [[<-|More] Hit]]]; [left; now left|left; now right|].
      right. exists x. now split.
Qed.

Lemma plan_handler bs b pi k :
  In b bs -> In pi (pb_insts b) -> inst_check_kind pi = Some k ->
  In k (access_check_kinds bs).
Proof.
  intros Member Site Kind. unfold access_check_kinds.
  enough (forall acc, In k acc \/ In b bs ->
    In k (fold_left (fun ks b => fold_left record_kind (pb_insts b) (jump_kinds b ks)) bs acc))
    by (apply H; now right).
  clear Member. induction bs as [|head rest IH]; intros acc Here.
  - destruct Here as [Old|[]]. exact Old.
  - cbn [fold_left]. apply IH. destruct Here as [Old|[<-|Later]]; [| |now right].
    + left. apply instruction_kinds. left. unfold jump_kinds.
      destruct (pb_jump head); try exact Old. apply kinds_inserted. now right.
    + left. apply instruction_kinds. right. exists pi. now split.
Qed.
