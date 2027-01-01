(** Only a normal return can resume the caller. We rule out traps and
    failed instructions before looking up the returned words. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
(** Only these outcomes can deliver words or a void result. *)
Definition normal o := match o with Ret _ | Rets _ | RetVoid | RetData _ => True | _ => False end.
(** An instruction that stops the machine cannot perform a normal return. *)
Lemma no_inst_ret ge fr m i x : normal x -> inst_step ge fr m i <> Some (IStop x).
Proof.
  intros N H; destruct i.
  all: try match goal with o : op |- _ => destruct (special_let o) eqn:Es;
       [destruct o; try discriminate Es | rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H] end.
  all: unfold inst_step, external_call, indirect_free, free_return, bind_res, store_out in H; cases H; try discriminate; inversion H; subst; contradiction.
Qed.
(** Deferring a failure cannot turn it into a normal return. *)
Lemma no_doom_ret ge fr m i out od x : normal x -> doomed_result ge fr m i out = Some od ->
  fst od = IStop x -> out = IStop x.
Proof.
  intros N H. destruct (ahead_inst i) eqn:Ea.
  - destruct i; try discriminate Ea. destruct k; try discriminate Ea.
    destruct o; try discriminate Ea. destruct args as [|v [|v' args]]; try discriminate Ea.
    unfold doomed_result in H. cases H; inversion H; subst; simpl; intros Eq; try congruence; inversion Eq; subst; contradiction.
  - rewrite (doomed_result_other _ _ _ _ _ Ea) in H. cases H; inversion H; subst; simpl; intros Eq; try congruence; inversion Eq; subst; contradiction.
Qed.
Local Open Scope Z_scope.
(** The final jump supplies the declared result and its pointer sources. *)
Lemma terminal_by mark ge c raw : valid (ge_module ge) = Some true -> canonical_memory (c_mem c) ->
  state_form (ge_module ge) c -> Marked.safe_state mark ge c -> c_callers c = [] ->
  normal raw -> final ge c raw -> return_form (fr_fn (c_frame c)) raw /\ Marked.good_out mark (c_mem c) raw.
Proof.
  intros V Mem (_ & M & B & D & R & Pr) (((G & Aux & _) & [E _] & _) & _) C N H.
  unfold final,step in H. destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  { destruct xs; [discriminate|]. destruct (negb _); discriminate. }
  { cases H; try (injection H as <-; contradiction); apply LinkedExact.done_eq in H; cases H. }
  2: { cases H; try (injection H as <-; contradiction); apply LinkedExact.done_eq in H; cases H; injection H as H; unfold inst_next in H; cases H.
       all: injection H as H; subst; exfalso; eapply no_inst_ret; [exact N|]; match goal with
         Q : doomed_result _ _ _ _ _ = Some _, Inst : inst_step _ _ _ _ = Some _ |- _ =>
           rewrite (no_doom_ret _ _ _ _ _ _ _ N Q ltac:(eassumption)) in Inst; exact Inst end. }
  set (f := fr_fn (c_frame c)) in *.
  assert (J : valid_jump f (temp_defs f) j = true).
  { inversion R as [| |b k ins F]; subst l j. exact (proj2 (proj2 (block_checks _ _ _ V M (proj1 (find_block_in _ _ _ F))))). }
  assert (RetOK : match fn_ret f with
    | RClass k => any_class k = true
    | RTuple ks => forallb (fun k => existsb (class_eqb k) [L; P; Single; Double]) ks = true
    | _ => True end).
  { unfold valid, valid_items in V. destruct (existsb _ (ge_module ge)); [discriminate|].
    injection V as V. apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IFunc f) in V; auto.
    change (valid_func (ge_module ge) f = true) in V. unfold valid_func in V.
    destruct (fn_blocks f) as [|b bs]; [discriminate|]. destruct (block_intervals _); [|discriminate].
    destruct (fn_ret f); repeat rewrite andb_true_iff in V; tauto. }
  assert (Done : forall o, return_step c o = Done raw -> raw = o).
  { intros o X. unfold return_step in X. rewrite C in X. apply LinkedExact.done_eq in X. cases X; congruence. }
  unfold jump_step,edge_step in H. destruct (fr_doomed _), j; try destruct t; try discriminate; try (injection H as <-; contradiction);
    try solve [cases H; try (apply LinkedExact.done_eq in H; cases H); injection H as <-; contradiction].
  - apply LinkedExact.done_eq in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    + cbn [valid_jump] in J. rewrite T in J. destruct (value_x _ _ _ _) eqn:X; [|discriminate].
      injection H as H. rewrite (Done _ H). split.
      * right. eexists. rewrite T. split; [discriminate|]. split; [reflexivity|]. constructor; [eapply use_form; eassumption|constructor].
      * cbn [Marked.good_out]. eapply Marked.clean_value; [exact V|exact M|exact E| |exact J|exact X]. intro Bad. subst. discriminate.
    + destruct (value_x _ _ _ _); [|discriminate]. destruct (returned_data _ _) as [[xs|why]|] eqn:X; try discriminate.
      2: { injection H as <-. contradiction. }
      injection H as H. rewrite (Done _ H). split; [left; exists xs; split; [reflexivity|eapply data_form; eassumption]|exact (Marked.clean_data _ _ _ _ Aux X)].
  - apply LinkedExact.done_eq in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    cbn [valid_jump] in J. rewrite T in J. apply andb_true_iff in J as [_ U].
    destruct (map2_option _ _ _) as [xs|] eqn:X; [|discriminate]. injection H as H. rewrite (Done _ H). split.
    + pose proof (uses_form _ _ _ _ _ _ B U X) as A. pose proof (proj2 (restrictions _ _ V M) _ T) as Len.
      right. exists xs. rewrite T. split; [discriminate|]. split; [|exact A].
      apply Forall2_length in A. destruct xs as [|x [|y xs]]; cbn in A |- *; auto; lia.
    + pose proof (Marked.clean_operands _ _ _ _ _ _ _ _ _ V M E U X) as A. clear - A RetOK.
      cbn [Marked.good_out]. induction A; constructor. all: apply andb_true_iff in RetOK as [One Tail].
      * apply H. intro Bad. subst. discriminate.
      * exact (IHA Tail).
  - rewrite (Done _ H). split; [|exact I]. right. exists []. cbn [valid_jump] in J.
    destruct (fn_ret f); try discriminate; repeat split; try discriminate; constructor.
Qed.

Definition terminal := terminal_by LocalNested.clear.
