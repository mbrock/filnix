(** The collector must find pointers that a caller will use after a
    function returns. We show that it can read every caller's slots,
    even when the first call came from another file. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Step Amd64StaticUsesLines
  Located SelectTerms SelectRep SelectStack SelectRuntime SelectRetained SelectMap SelectMapStack SelectMapOuter
  SelectMapOrigin SelectMapBounds.
From Backend Require SelectSuspended.
Local Open Scope Z_scope.

Lemma initial_shape w md c : let s := call_machine c in ready w md c ->
  scan_shape w s (tls s) (stack s+8) (top s) (saved_origin s).
Proof.
  intros s Ready. destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & _ &
    (_ & (K & _ & _ & _ & Roots & _) & _) & _)] _].
  exact (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))).
Qed.

Theorem suspended_shape w md rt c cs s v ls floor :
  let base := call_machine c in let h := top_link s s in
  Validate.valid md = Some true -> ready w md c -> origin_links w rt -> backed c v ->
  surviving base v -> outer_mapped base v -> metadata_kept w base v ->
  chain md base cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  limit base - stack_slack <= floor <= stack s+8 ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  covered_shape w base v floor h (word_at v (h+8)).
Proof.
  intros base h Valid Ready Honest Map Links Outer Meta Chain. unfold h. clear h.
  induction Chain as [v|lf pd cs parent before u addr v links pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link].
  - intros _ Low _. destruct (outer_shape _ _ _ (initial_shape _ _ _ Ready) Links Outer Meta) as [Shape Cover].
    split; [apply (lower_floor _ _ _ (stack base+8)); [lia|exact Shape]|exact Cover].
  - intros All Low Apart. rewrite pushed_stack in Low by lia.
    remember (if rc_framed rc then frame_link rc parent :: links else links) as nodes eqn:Eq.
    destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
    destruct Head as (Fn & _ & Framed & which & Kind & Origin).
    pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
    destruct (Link Frame) as [NZ Away]. pose proof (body_frame _ _ _ _ _ Body) as Saved.
    assert (Head : top_link (push_address u addr) (push_address u addr) = frame_link rc parent).
    { unfold top_link at 1. rewrite pushed_tls,TLS. rewrite (frame_top _ _ _ Saved),Frame in Top. exact Top. }
    rewrite Head. apply add_row; [exact NZ| |].
    + eapply linked_row; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Ready|exact Map| | | |exact Apart].
      * eapply loaded_origin; eassumption.
      * rewrite <- (proj1 (proj2 Saved)). fold base. lia.
      * exact (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    + assert (Private : private_word rc parent (frame_link rc parent)).
      { right. left. exists (top_link parent parent). split; [|exact Away].
        right. right. right. right. right. rewrite Frame. left. split; reflexivity. }
      unfold prior_origin. assert (Prev : word_at v (frame_link rc parent) = top_link parent parent).
      { unfold word_at. rewrite (read_at_agree S64 _ _ _ (Keep _ Private)). now apply frame_parent. }
      rewrite Prev. apply IH; try assumption; lia.
Qed.

(** A function that cannot trigger collection may leave the thread
    link alone. In that case the collector starts with the caller and
    never sees the function's own slots. *)
Theorem body_shape w md rt c cs s v ls floor f pl rc :
  let base := call_machine c in let h := top_link base v in let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> ready w md c -> origin_links w rt -> backed c v ->
  surviving base v -> outer_mapped base v -> metadata_kept w base v ->
  chain md base cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  frame rc s v -> (rc_framed rc = true -> h <> 0 /\ loaded w v (word_at v (h+8)) (Amd64Survives.entry_plan f pl)) ->
  limit base - stack_slack <= floor <= at_slot s (depth rc) -> floor <= stack s+8 ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  covered_shape w base v floor h (word_at v (h+8)).
Proof.
  intros base h sy Valid Ready Honest Map Links Outer Meta Chain All Fn Plan Ctx Frame Record Range SP Apart.
  pose proof (suspended_shape _ _ _ _ _ _ _ _ _ Valid Ready Honest Map Links Outer Meta Chain All
    (conj (proj1 Range) SP) Apart) as Callers.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & _ & TLS).
  assert (Top : h = top_link s v) by (unfold h,top_link; now rewrite TLS).
  rewrite (frame_top _ _ _ Frame) in Top. destruct (rc_framed rc) eqn:Linked; [|now rewrite Top].
  destruct (Record eq_refl) as [NZ Loaded]. apply add_row; [exact NZ| |].
  - rewrite Top in Loaded |- *. exact (linked_row _ _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Ready Map Loaded Range High Apart).
  - unfold prior_origin. rewrite Top. unfold word_at at 1 3. now rewrite (frame_parent _ _ _ Frame Linked).
Qed.
