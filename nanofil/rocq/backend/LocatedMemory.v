(** A load assembles a word from bytes. The IR represents bytes as
    unbounded integers, so the width proof needs a bound on every
    byte at entry and after each [[step]]. A pointer load also needs
    to keep its address within 64 bits as it recovers the [[capability]]. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics Machine Steps.
Import ListNotations.
Local Open Scope Z_scope.

Definition canonical_memory m := forall a, 0 <= m_bytes m a < 256.
Definition pointer_bound p := 0 <= ptr_addr p < 2^64.
Definition canonical_environment ge :=
  (forall s p, In (s,p) (ge_globals ge) -> pointer_bound p) /\
  (forall x m r m', canonical_memory m -> ge_free ge x m = Some (r,m') -> canonical_memory m').

Lemma allocated_bound m q b : fresh m q b -> pointer_bound (mkPtr b (Obj (new_id m b))).
Proof. intros [B _]. unfold pointer_bound. cbn [ptr_addr]. lia. Qed.

Lemma load_bound m a n : canonical_memory m -> 0 <= n -> 0 <= load_bytes m a n < 2^(8*n).
Proof.
  intros M N. unfold load_bytes.
  match goal with |- 0 <= ?go _ _ < _ =>
    enough (B : forall k acc, 0 <= acc -> 0 <= go k acc < (acc+1)*2^(8*Z.of_nat k))
      by (specialize (B (Z.to_nat n) 0 ltac:(lia)); rewrite Z2Nat.id in B by lia; lia)
  end.
  induction k as [|k IH]; intros acc A.
  - cbn. lia.
  - cbv beta iota. specialize (IH (acc*256 + m_bytes m (a+Z.of_nat k))).
    pose proof (M (a+Z.of_nat k)). rewrite Nat2Z.inj_succ.
    replace (8*Z.succ (Z.of_nat k)) with (8+8*Z.of_nat k) by ring.
    rewrite Z.pow_add_r by lia. specialize (IH ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 (8*Z.of_nat k) ltac:(lia) ltac:(lia)). nia.
Qed.

Lemma store_bound m a size x : canonical_memory m -> canonical_memory (store_bytes m a size x).
Proof.
  intros M b. cbn [store_bytes m_bytes]. destruct (_ && _)%bool; [|apply M].
  apply Z.mod_pos_bound. lia.
Qed.

Lemma snapshot_bound xs m a : canonical_memory m -> canonical_memory (snapshot_values xs a m).
Proof.
  revert m a. induction xs as [|x xs IH]; intros m a M; [exact M|].
  destruct x; cbn [snapshot_values]; apply IH; try apply store_bound; exact M.
Qed.

Lemma pointer_store_bound es a p m m' : canonical_memory m ->
  pointer_store_effects a p m es = Some m' -> canonical_memory m'.
Proof.
  unfold pointer_store_effects. revert m. induction es as [|op es IH]; intros m M E.
  - injection E as <-. exact M.
  - cbn [fold_left] in E. destruct op; try solve [eapply IH; [|exact E]; try apply store_bound; exact M].
    all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.

Lemma atomic_bound m a : canonical_memory m -> 0 <= atomic_addr m a < 2^64.
Proof.
  intro M. unfold atomic_addr. destruct (atomic_address m a).
  - apply Z.mod_pos_bound. lia.
  - exact (load_bound m a 8 M ltac:(lia)).
Qed.

Lemma pointer_load_bound es a m p : canonical_memory m ->
  pointer_load_effects m a es = Some p -> pointer_bound p.
Proof.
  intros M. unfold pointer_load_effects.
  assert (B : pointer_bound (mkPtr 0 CNone)) by (unfold pointer_bound; cbn; lia).
  revert B. generalize (mkPtr 0 CNone). generalize CNone.
  induction es as [|op es IH]; intros c x B E.
  - injection E as <-. exact B.
  - cbn [fold_left] in E. destruct op; cbn [pointer_load_effect] in E;
      try solve [eapply IH; [|exact E]; first [exact B | exact (atomic_bound m a M) | exact (load_bound m a 8 M ltac:(lia))]].
    all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.

Lemma stored_memory w m a c x r m' : canonical_memory m ->
  store_res w m a c x = Some (r,m') -> canonical_memory m'.
Proof.
  intros M E. destruct w, x; cbn [store_res] in E; try discriminate;
    destruct (access_res _ _ _ _ _ _) as [[]|] eqn:C; try discriminate;
    injection E as <- <-; try exact M; try apply store_bound; try exact M.
Qed.

Definition bounded_word x := match x with WPtr p => pointer_bound p | _ => True end.

Lemma cas_memory t k m a c x y r m' : canonical_memory m ->
  cas_res t k m a c x y = Some (r,m') -> canonical_memory m'.
Proof.
  intros M E. unfold cas_res in E. cases E; injection E as <- <-;
    first [exact M|apply store_bound; exact M|eapply pointer_store_bound; eassumption].
Qed.

Lemma va_memory k p m r m' : canonical_memory m ->
  va_arg_res k p m = Some (r,m') -> canonical_memory m'.
Proof.
  intros M E. unfold va_arg_res in E. cases E; injection E as <- <-;
    first [exact M|eapply stored_memory; eassumption].
Qed.

Lemma op_memory o k xs m r m' : canonical_memory m ->
  op_res o k xs m = Some (OpRes r m') -> canonical_memory m'.
Proof.
  intros M E. destruct o; unfold op_res, op_res_int, float_integer in E; cases E;
    inversion E; subst; try exact M;
    match goal with H : _ = Some ?pair |- canonical_memory (snd ?pair) =>
      destruct pair; cbn [snd]; first [eapply stored_memory; eassumption|eapply va_memory; eassumption|eapply cas_memory; eassumption] end.
Qed.

Lemma inst_memory ge fr m i e l m' : canonical_environment ge -> canonical_memory m ->
  inst_step ge fr m i = Some (IContinue e l m') -> canonical_memory m'.
Proof.
  intros [_ Free] M H. destruct i.
  1: destruct (special_let o) eqn:Es;
       [destruct o; try discriminate Es | rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H].
  all: unfold inst_step, external_call, indirect_free, free_return, bind_res, store_out in H; cases H; inversion H; subst;
    first [exact M|eapply op_memory; eassumption|eapply stored_memory; eassumption|
           eapply pointer_store_bound; eassumption|
           match goal with E : ge_free _ _ _ = Some (RVal ?u,_) |- _ => destruct u; eapply Free; eassumption end].
Qed.

Lemma invalidate_memory ls m m' : canonical_memory m -> invalidate_locals ls m = Some m' -> canonical_memory m'.
Proof.
  unfold invalidate_locals. revert m. induction ls as [|[x b] ls IH]; intros m M E.
  - injection E as <-. exact M.
  - cbn [fold_left snd] in E. cases E; try solve [eapply IH; [|exact E]; exact M].
    all: clear IH; induction ls; [discriminate|exact (IHls E)].
Qed.

Lemma return_memory c o c' : canonical_memory (c_mem c) -> return_step c o = Next c' -> canonical_memory (c_mem c').
Proof.
  intros M H. unfold return_step in H. apply or_stuck_next in H.
  cases H; inversion H; subst; cbn [c_mem]; eapply invalidate_memory; eassumption.
Qed.

Lemma jump_memory ge c l j c' : canonical_memory (c_mem c) -> jump_step ge c l j = Next c' -> canonical_memory (c_mem c').
Proof.
  intros M H. unfold jump_step, edge_step in H. cases H; unstuck H.
  all: first [eapply return_memory; eassumption|inversion H; subst; first [exact M|eapply return_memory; eassumption]].
Qed.

Lemma next_memory ge c c' : canonical_environment ge -> canonical_memory (c_mem c) ->
  step ge c = Next c' -> canonical_memory (c_mem c').
Proof.
  intros G M H. unfold step, inst_next in H. cases H; unstuck H.
  all: first [eapply jump_memory; eassumption|inversion H; subst; cbn [c_mem]; try exact M].
  all: match goal with E : doomed_result _ _ _ _ _ = Some ?od, Hc : fst ?od = IContinue _ _ _ |- _ =>
    destruct (doomed_result_out _ _ _ _ _ _ E) as [Ho | [(e' & l' & Ho) | (o' & Ho)]];
    rewrite Ho in Hc; try discriminate Hc; [subst; eapply inst_memory; eassumption|inversion Hc; subst; exact M] end.
Qed.

Lemma allocated_memory m q b : canonical_memory m -> canonical_memory (allocated m q b).
Proof.
  intros M a. cbn [allocated m_bytes]. destruct ((b <=? a) && (a <? b + req_extent q)); [lia|apply M].
Qed.

Lemma fresh_inst_memory ge fr m i q k b : canonical_memory m ->
  inst_step ge fr m i = Some (IFresh q k) -> canonical_memory (snd (k b)).
Proof.
  intros M H. destruct (inst_step_fresh_shape _ _ _ _ _ _ H) as [(d & c & al & args & -> & _)|(x & size & -> & _)].
  - rewrite (inst_step_let _ _ _ _ _ (Alloc al) _ eq_refl) in H.
    unfold bind_res in H. cases H. inversion H; subst.
    match goal with E : op_res _ _ _ _ = Some (OpAlloc _ _) |- _ =>
      unfold op_res, op_res_int in E; cases E; inversion E; subst; apply allocated_memory; exact M end.
  - unfold inst_step in H. cases H; inversion H; subst; apply allocated_memory; exact M.
Qed.

(** The allocator chooses a base outside the deterministic evaluator.
    Both ordinary execution and every allowed choice preserve the bound. *)
Theorem memory_step ge c c' : canonical_environment ge -> canonical_memory (c_mem c) ->
  step_rel ge c c' -> canonical_memory (c_mem c').
Proof.
  intros G M Step. destruct Step as [c c' H|c q k b H B]; [eapply next_memory; eassumption|].
  unfold step, inst_next in H. cases H; unstuck H;
    try (exfalso; exact (jump_step_not_fresh _ _ _ _ _ _ H)).
  all: injection H as Hq Hk; subst q k.
  - match goal with B : fresh _ ?q _, H : fr_at _ = Snapshot ?xs _ |- _ =>
      exact (snapshot_bound xs (allocated (c_mem c) q b) b (allocated_memory _ _ _ M)) end.
  - match goal with E : doomed_result _ _ _ _ _ = Some ?od, Hc : fst ?od = IFresh _ _ |- _ =>
      destruct (doomed_result_out _ _ _ _ _ _ E) as [Ho | [(e' & l' & Ho) | (o' & Ho)]];
      rewrite Ho in Hc; try discriminate Hc end.
    subst. match goal with E : inst_step _ _ _ _ = Some (IFresh _ ?h) |- _ =>
      pose proof (fresh_inst_memory _ _ _ _ _ _ b M E) as R; destruct (h b) as [[e ls] m]; exact R end.
Qed.
