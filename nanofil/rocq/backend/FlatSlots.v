(** If no function in a file declares local objects, its calls leave
    no local objects waiting for a return. We check every [[frame]]
    because a nested call also suspends the caller's callers. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Steps
  Identity Validate ExternalCalls ExternalMachine Dominance Evidence.
From Backend Require Import OpenIR LinkedRows Located LocatedLive LiveReturn.
From Backend Require SelectLifetime.
Import ListNotations.

Definition empty c := Forall (fun ls => ls = []) (frames c).
Lemma enter f args fr : local_objects f = [] -> packet_frame f args = Some fr -> fr_locals fr = [].
Proof.
  destruct args. unfold packet_frame. intros Flat H. destruct (Nat.ltb _ _), (fn_blocks f); try discriminate.
  injection H as <-. cbn [fr_locals]. now rewrite Flat.
Qed.
Lemma jump ge c l j d : empty c -> jump_step ge c l j = Next d -> empty d.
Proof.
  unfold jump_step,edge_step. intros B H. cases H; unstuck H; try solve [injection H as <-; exact B].
  all: try injection H as H.
  all: unfold return_step in H; apply or_stuck_next in H;
    destruct (invalidate_locals _ _) as [u|] eqn:Clean; [|discriminate];
    destruct (c_callers c) as [|[caller pd] cs] eqn:S; [discriminate|];
    unfold empty,frames in B; rewrite S in B; cases H; injection H as <-; apply Forall_cons_iff in B as [_ Tail]; exact Tail.
Qed.
Lemma core ge c d : (forall f, In (IFunc f) (ge_module ge) -> local_objects f = []) -> empty c ->
  step_rel ge c d -> empty d.
Proof.
  intros Flat B Step. destruct Step as [c d H|c q k base H Fresh].
  - destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
    + unfold step in H. rewrite At in H. destruct xs; [injection H as <-; exact B|]. destruct (negb _); discriminate.
    + destruct (step_enter _ _ _ _ _ At H) as (blk & e & _ & _ & ->). exact B.
    + unfold step in H. rewrite At in H. eapply jump; eassumption.
    + destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
      destruct (inst_next_next _ _ _ _ _ _ _ N) as [(e & ls & t & Eq & ->)|(g & args & pd & fr & Eq & Frame & ->)];
        destruct (SelectLifetime.checked _ _ _ _ _ _ D) as [F|[(env & F)|(o & F)]]; rewrite F in Eq; try discriminate.
      * rewrite Eq in I. rewrite (inst_step_locals _ _ _ _ _ _ _ I). exact B.
      * injection Eq as _ <- <-. exact B.
      * rewrite Eq in I. constructor; [exact (enter g args fr (Flat g (proj1 (inst_step_call_shape _ _ _ _ _ _ _ I))) Frame)|exact B].
  - destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
    + destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (S & _ & L & _).
      unfold empty,frames. now rewrite L,S.
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
    + unfold step in H. rewrite At in H. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
    + destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
      destruct (inst_next_fresh _ _ _ _ _ _ _ _ N) as (cont & Out & State).
      destruct (doomed_result_out _ _ _ _ _ _ D) as [F|[(env & ls & F)|(o & F)]]; rewrite F in Out; try discriminate.
      rewrite Out in I. specialize (State base). destruct (cont base) as [[env ls] t] eqn:R.
      destruct (inst_step_fresh_shape _ _ _ _ _ _ I) as [(d & cls & al & args & -> & L)|(x & size & -> & L)].
      * specialize (L base). rewrite R in L. cbn in L. subst ls. rewrite State. exact B.
      * unfold empty,frames in B. apply Forall_cons_iff in B as [Nil _]. cbn [inst_step] in I. rewrite Nil in I. discriminate.
Qed.

(** An [[external-call|external call]] leaves the caller's list of
    local objects intact, even when the callee changes memory. *)
Lemma path E ge c d : (forall f, In (IFunc f) (ge_module ge) -> local_objects f = []) ->
  open_reachable E ge c d -> empty c -> empty d.
Proof.
  intros Flat Run. induction Run; auto. intro B. destruct H; [eapply core; eassumption|exact B].
Qed.
Lemma older live md lo cs ds : LocatedLive.stack live md cs (callers_of lo ds) ->
  Forall (fun ls => ls = []) (map (fun p => fr_locals (fst p)) cs) ->
  flat_map (fun p => lf_locals (fst p)) ds = [].
Proof.
  revert cs. induction ds as [|[f pd] ds IH]; [reflexivity|]. intros cs Stack Nil.
  destruct f. inversion Stack; subst. apply Forall_cons_iff in Nil as [E Rest]. cbn in E. subst.
  cbn. eapply IH; eassumption.
Qed.
Lemma waiting live md lo c l : invariant live lo md c l -> empty c -> LiveReturn.waiting l = [].
Proof.
  intros Inv Nil. destruct Inv. unfold empty,frames in Nil. apply Forall_cons_iff in Nil as [E Rest].
  cbn in E. subst. unfold LiveReturn.waiting. cbn. eapply older; eassumption.
Qed.
