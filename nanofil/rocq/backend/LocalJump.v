(** A jump can enter a new block or return to a waiting frame. We
    follow the bindings that survive the jump and the local objects
    that still belong to older calls. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
From Backend Require Import LocalWrite.
From Backend Require Import LocalPop.
Section Return.
Context (base:oid) (r:region) (c:config) (m0:Memory.mem).
Hypothesis At : object_region base (m_regions (c_mem c)) = Some r.
Hypothesis Kind : r_kind r = Stack.
Hypothesis Old : intact m0 (c_mem c).
Hypothesis Book : LinkedRows.book m0 (c_mem c) (LinkedRows.frames c).
Hypothesis Sep : separate base c.
(** The successor must preserve both memory and the exclusion on bindings. *)
Definition post d := intact m0 (c_mem d) /\ separate base d.
(** A return restores the saved bindings before adding the result. *)
Lemma restore_row o d : Marked.good_out LocalNested.clear (c_mem c) o -> return_step c o = Next d -> post d.
Proof.
  intros Good E. unfold return_step in E. apply or_stuck_next in E.
  destruct (invalidate_locals _ _) as [m|] eqn:Inv; [|discriminate].
  pose proof (cleanup _ _ _ _ _ Book Old Inv) as Rows.
  destruct Sep as [_ Stack]. destruct (c_callers c) as [|[fr pd] cs]; [discriminate|]. inversion Stack; subst.
  assert (Finish : forall v e, Marked.good_out LocalNested.clear (c_mem c) v -> returned_env (pd_res pd) v (fr_env fr) = Some e ->
    post (mkConfig (mkFrame (fr_fn fr) e (fr_locals fr) (fr_doomed fr) (fr_at fr)) cs m (c_fuel c))).
  { intros v e Out Bind. split; [exact Rows|]. split; [|assumption]. eapply return_away; [exact At|exact Kind|eassumption|exact Out|exact Bind]. }
  destruct o; try contradiction.
  all: try (destruct (short_fixed _ _); [discriminate|]; destruct (pd_conv pd) as [[cw kw]|];
    [destruct (converted_outcome _ _ _) eqn:Y; [|discriminate]|]).
  all: try solve [destruct (returned_env _ _ _) eqn:B; [|discriminate]; injection E as <-;
    eapply Finish; [|exact B]; first [exact Good|eapply Marked.converted; eassumption]].
  destruct (Nat.ltb _ _); [discriminate|]. destruct (map2_option _ _ _) eqn:Y; [|discriminate].
  destruct (returned_env _ _ _) eqn:B; [|discriminate]. injection E as <-.
  eapply Finish; [apply Marked.packed|exact B]. eapply Marked.clean_map; [|apply Marked.clean_first; exact Good|exact Y].
  intros a x y H Z. exact (Marked.clean_generic _ _ P a _ _ H Z).
Qed.
(** Each branch checks the bindings of the block it actually enters. *)
Lemma row_jump md ge d l j D : let f := fr_fn (c_frame c) in
  valid md = Some true -> In (IFunc f) md -> ready f D (Exec l [] j) ->
  Marked.safe_state LocalNested.clear ge c -> jump_step ge c l j = Next d -> post d.
Proof.
  intros f V M R Safe H. pose proof Safe as [((G & Aux & Z) & [E _] & S) Pts].
  assert (J : valid_jump f (temp_defs f) j = true).
  { inversion R as [| |b k ins F]; subst l j. exact (proj2 (proj2 (block_checks _ _ _ V M (proj1 (find_block_in _ _ _ F))))). }
  assert (RetOK : match fn_ret f with
    | RClass k => any_class k = true
    | RTuple ks => forallb (fun k => existsb (class_eqb k) [L; P; Single; Double]) ks = true
    | _ => True end).
  { unfold valid, valid_items in V. destruct (existsb _ md); [discriminate|].
    injection V as V. apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IFunc f) in V; auto.
    change (valid_func md f = true) in V. unfold valid_func in V.
    destruct (fn_blocks f) as [|b bs]; [discriminate|]. destruct (block_intervals _); [|discriminate].
    destruct (fn_ret f); repeat rewrite andb_true_iff in V; tauto. }
  assert (Edge : forall t, edge_step c l t = Next d -> post d).
  { intros t X. rewrite (proj1 (InterpSingle.I.edge_step_next' _ _ _ _ X)). exact (conj Old Sep). }
  unfold jump_step in H. destruct (fr_doomed _), j; try discriminate;
    try solve [eapply Edge; exact H];
    try solve [apply or_stuck_next in H; destruct (value_x _ _ _ _) as [[n| |]|]; try discriminate; injection H as H; eapply Edge; exact H].
  - apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    + cbn [valid_jump] in J. rewrite T in J. destruct (value_x _ _ _ _) eqn:X; [|discriminate].
      injection H as H. eapply restore_row; [ |exact H]. cbn [Marked.good_out].
      eapply Marked.clean_value; [exact V|exact M|exact E| |exact J|exact X]. intro Bad. subst. discriminate.
    + destruct (value_x _ _ _ _); [|discriminate]. destruct (returned_data _ _) as [[xs|why]|] eqn:X; try discriminate.
      injection H as H. eapply restore_row; [ |exact H]. exact (Marked.clean_data _ _ _ _ Aux X).
  - apply or_stuck_next in H. fold f in H. destruct (fn_ret f) eqn:T; try discriminate H.
    cbn [valid_jump] in J. rewrite T in J. apply andb_true_iff in J as [_ U].
    destruct (map2_option _ _ _) as [xs|] eqn:X; [|discriminate]. injection H as H.
    pose proof (Marked.clean_operands _ _ _ _ _ _ _ _ _ V M E U X) as A.
    eapply restore_row; [ |exact H]. clear - A RetOK.
    induction A; constructor. all: apply andb_true_iff in RetOK as [One Tail].
    + apply H. intro Bad. subst. discriminate.
    + exact (IHA Tail).
  - eapply restore_row; [ |exact H]. exact I.
Qed.
End Return.
