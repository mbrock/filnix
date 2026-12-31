(** A spill can overwrite a stack slot even if no instruction will
    read it again. We show that the allocator puts every payload
    outside the row of words the collector scans. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Fuse FrameSlots Abi Layout Regs Amd64Layout Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedOffsets Located LocatedAllocation.
From Backend Require RegsProof Amd64AllocatedOverlap Amd64AllocatedLayout Amd64EmitPools LocatedSlots SelectRoots.
Import ListNotations.
Local Open Scope Z_scope.

Definition payload_key k := k = KAux \/ exists n, k = KTmp n.

Lemma plain_source sy f pl k src : lower_function sy f = Some pl -> payload_key k ->
  let fr := pl_frame (entry_plan f pl) in
  offset_source (fr_aliases fr) k src -> ~ In src (fr_roots fr).
Proof.
  intros Lower Kind fr Source. unfold fr,entry_plan,share_param_lowers in *.
  assert (Base : offset_source (fr_aliases (pl_frame pl)) k src).
  { destruct (shared_flights f); [exact Source|]. destruct Kind as [->|[n ->]].
    - destruct Source as [Direct|Alias]; [now left|]. right.
      apply in_map_iff in Alias as [[q target] [Same Seen]].
      destruct q; try discriminate; try (now injection Same as <-).
      cbn [fst] in Same. repeat match type of Same with
      | (match ?v with _ => _ end) = _ => destruct v
      end; discriminate.
    - now apply Amd64AllocatedOverlap.shared_source in Source. }
  clear Source fr. replace (fr_roots _) with (fr_roots (pl_frame pl)) by (destruct (shared_flights f); reflexivity).
  unfold lower_function,Abi.frame_of in Lower; destruct (fused_blocks _ _) in Lower; [|discriminate];
    destruct (signature _ _) in Lower; [|discriminate]; destruct (return_protocol _) as [protocol|] in Lower; [|discriminate];
    destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Store in Lower; [|discriminate];
    destruct (all_some _ _) in Lower; [|discriminate]; destruct (public_object _) in Lower; [|discriminate];
    injection Lower as <-; cbn [pl_frame fr_roots fr_aliases] in *.
  assert (Shape : (src = k \/ exists p i, src = KStorage p i) /\
      (forall k, In k roots -> exists x, k = KLower x)).
  { unfold temp_storage in Store. destruct (setjmp_sites _) in Store.
    - destruct (temp_slots _ _ _) in Store; [|discriminate]. injection Store as <- <- <-. split.
      + destruct Base as [Direct|Alias]; [left; congruence|]. apply in_flat_map in Alias as [[m [p i]] [_ Pair]].
        right. exists p,i. destruct Kind as [->|[n ->]]; destruct p; cbn [fst snd In] in Pair; intuition congruence.
      + intros q H. apply in_map_iff in H as [x [Eq _]]. exists x. congruence.
    - destruct (_ || _) in Store; [discriminate|]. injection Store as <- <- <-. split.
      + destruct Base as [Direct|Bad]; [left; congruence|contradiction].
      + intros q H. apply in_flat_map in H as [[m t] [_ Pair]]. destruct t; cbn in Pair; intuition; subst; eauto. }
  destruct Shape as [Source Root]; intro Here; repeat rewrite in_app_iff in Here;
    destruct Here as [H|[H|[H|[H|H]]]];
    [destruct (Root _ H) as [x Eq]|apply in_flat_map in H as [[m t] [_ Pair]]; destruct t; cbn in Pair; try contradiction; destruct Pair as [Eq|Bad]; [|contradiction]
    |apply in_map_iff in H as [x [Eq _]]|apply in_map_iff in H as [x [Eq _]]|apply in_map_iff in H as [x [Eq _]]];
    destruct Source as [E|(p & i & E)]; destruct Kind as [->|[n ->]]; congruence.
Qed.

(** The allocator resolves aliases after it adds the roots to the
    slot table. A lookup for a payload still finds the offset that
    the allocator assigned before it added those roots. *)
Theorem payload_before md f pl rc k off :
  let sy := module_symbols md in let p := entry_plan f pl in
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  payload_key k -> slot (rc_cx rc) k = Some off ->
  off <= cx_base (rc_cx rc) - 16 - 8 * Zlength (fr_roots (pl_frame p)).
Proof.
  intros sy p Valid Fn Lower Ctx Kind Slot.
  pose proof (Amd64EmitPools.entry_locals _ _ _ _ Valid Fn Lower) as Sized.
  unfold allocated_context in Ctx. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection Ctx as <-.
  unfold slot in Slot. cbn [rc_cx] in Slot |- *. fold p in Slot,Sized |- *.
  unfold build_rctx in Slot |- *. cbn zeta in Slot |- *.
  assert (Empty : bounded_by nm_empty 0) by (intros q d E; rewrite nm_find_empty in E; discriminate).
  match goal with |- context [fold_left plain_slot ?ks _] =>
    pose proof (plain_slots_bounded ks nm_empty nm_empty 0
      ltac:(intros x size H; unfold rplain_keys in H; apply filter_In in H; exact (Sized x size (proj1 H)))
      ltac:(lia) eq_refl Empty) as Plain end.
  destruct (fold_left plain_slot _ _) as [[slots locals] used]. destruct Plain as [_ [_ Bound]].
  rewrite RegsProof.place_callee_saves_spec in Slot |- *. set (base := _ + sixteen + _) in *.
  cbn [rc_cx cx_base cx_slots] in Slot |- *.
  assert (Same : forall roots tab i src, ~ In src roots ->
    nm_find (key_term src) (fst (fold_left (lower_slot base) roots (tab,i))) = nm_find (key_term src) tab).
  { induction roots as [|x roots IH]; intros tab i src Miss; [reflexivity|]. cbn [fold_left lower_slot].
    rewrite IH by (intro Bad; apply Miss; now right). rewrite nm_find_add.
    destruct (name_eqb _ _) eqn:E; [|reflexivity]. apply term_eqb_eq,RegsProof.key_term_inj in E. subst. elim Miss. now left. }
  destruct (fold_left (lower_slot _) _ _) as [tab idx] eqn:Table in Slot |- *.
  cbn [rc_cx cx_base cx_slots] in Slot |- *.
  destruct (Amd64AllocatedOffsets.source_key _ _ _ _ Slot) as (src & Alias & Found).
  specialize (Same _ slots 0 src (plain_source _ _ _ _ _ Lower Kind Alias)). fold p in Same. rewrite Table in Same.
  cbn [fst] in Same. rewrite Same in Found. specialize (Bound _ _ Found). unfold base,eight,sixteen. lia.
Qed.
