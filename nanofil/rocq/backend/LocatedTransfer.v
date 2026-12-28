(** A temporary that disappears during lowering cannot have another
    definition elsewhere in a validated function. We collect the
    discarded results of every block and apply [[ssa]] to the whole
    list, including the parameters and the [[phi]] destinations.
    This discharges the register premise of each backwards scan. *)

From Stdlib Require Import List Bool Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines Amd64EmitAllocation
  Located LocatedAllocation LocatedLive LocatedCuts LocatedGraph LocatedScan LocatedBranch
  LocatedFlight LocatedStages LocatedFuse.
Import ListNotations.
Local Open Scope list_scope.

Definition original b := map (fun ph => match ph with Phi d _ _ => d end) (b_phis b) ++
  flat_map results (map source_event (b_insts b)).
Definition emitted eb := map (fun ph => match ph with Phi d _ _ => d end) (eb_phis eb) ++
  flat_map einst_defs (eb_insts eb).

Lemma original_names f : map fst (function_temps f) =
  map snd (body_params f) ++ flat_map original (fn_blocks f).
Proof.
  unfold function_temps. rewrite map_app, map_map. f_equal.
  induction (fn_blocks f) as [|b bs IH]; [reflexivity|].
  cbn [flat_map]. rewrite !map_app, IH. f_equal. unfold original. f_equal.
  - rewrite map_map. apply map_ext. now intros [].
  - induction (b_insts b) as [|i xs Step]; [reflexivity|].
    cbn [map flat_map]. now rewrite map_app, Step.
Qed.

Lemma planned_names pis : flat_map results (map plan_event pis) = flat_map pinst_defs pis.
Proof. induction pis; [reflexivity|]. cbn [flat_map map]. now rewrite IHpis. Qed.

Definition paired_block pm b eb := eb_label eb = b_label b /\ eb_phis eb = b_phis b /\
  ejump_targets (eb_jump eb) = jump_targets (b_jump b) /\ transfers pm b eb.

(** We derive the list of lost names without choosing a register
    assignment. Any two runs have the same losses up to permutation
    because the source and target definitions are fixed. *)
Lemma lower_one pm b pb reads r ret : pb_label pb = b_label b -> pb_phis pb = b_phis b ->
  pb_jump pb = lower_jump r ret (b_jump b) ->
  stage pm (map source_event (b_insts b)) (map plan_event (pb_insts pb)) ->
  let eb := build_eblock reads pb in exists gone,
    Permutation (original b) (emitted eb ++ gone) /\ (unplaced pm gone -> paired_block pm b eb).
Proof.
  intros L P J (ds & D & Expand) eb. rewrite planned_names in D.
  destruct (selected_header reads pb) as [Label Phis]. fold eb in Label, Phis.
  rewrite L in Label. rewrite P in Phis.
  destruct (plan_scan pm nm_empty (ZMap.empty hreg) [] (ZMap.empty _) (ZMap.empty _) reads pb [])
    as (Targets & cs & C & _). fold eb in Targets, C.
  exists (cs ++ ds). split.
  - unfold original, emitted. rewrite Phis, <- app_assoc. apply Permutation_app_head.
    rewrite app_assoc. eapply Permutation_trans; [exact D|]. now apply Permutation_app_tail.
  - intro Gone. split; [exact Label|]. split; [exact Phis|].
    destruct (lowered_jump r ret (b_jump b)) as [T U]. split; [now rewrite Targets, J|].
    intros tm rm bs ins outs before exit Run.
    destruct (plan_scan pm tm rm bs ins outs reads pb exit) as (_ & cs' & C' & Select).
    assert (Eq : Permutation cs' cs).
    { apply (Permutation_app_inv_l (flat_map einst_defs (eb_insts eb))).
      eapply Permutation_trans; [exact (Permutation_sym C')|exact C]. }
    apply Expand.
    + intros n hr R I. apply (Gone _ _ R). apply in_or_app. now right.
    + assert (Missing : unplaced pm cs').
      { intros n hr R I. apply (Gone _ _ R). apply in_or_app. left. exact (Permutation_in _ Eq I). }
      pose proof (Select Missing _ Run) as Scan. rewrite J in Scan.
      rewrite <- app_nil_r with (l:=map plan_event (pb_insts pb)).
      eapply append_scan; [exact Scan|]. intros n t N [Read|Out]; [left; now apply U|now right].
Qed.

Section Accounting.
Context (md : module) (V : valid md = Some true) (Plain : plain_module md)
  (Prepare : prepare_statement md) (Abi : abi_statement md).

Lemma lower_all f pl rc : In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  let pm := allocated_placement f pl rc in exists gone,
    Permutation (map fst (function_temps f)) (materialized f (allocated_blocks pl) ++ gone) /\
    (unplaced pm gone -> Forall2 (paired_block pm) (fn_blocks f) (allocated_blocks pl)).
Proof.
  intros M Lower C pm. destruct (lowering_source _ _ _ Lower) as (payload & fs & Fused & _ & Blocks).
  set (reads := plan_read_counts_acc (pl_blocks pl) nm_empty).
  assert (Fold : forall xs ys,
    Forall2 (block_lowered (module_symbols md) f (pl_return pl) payload (auxiliary_reads fs)) xs ys ->
    incl xs (fn_blocks f) -> exists gone,
      Permutation (flat_map original xs) (flat_map emitted (map (build_eblock reads) ys) ++ gone) /\
      (unplaced pm gone -> Forall2 (paired_block pm) xs (map (build_eblock reads) ys))).
  { intros xs ys Pairs. induction Pairs as [|b pb xs ys Head Tail IH]; intro All.
    - exists []. split; [reflexivity|constructor].
    - destruct Head as (L & P & J & fis & Fuse & Lowered).
      assert (Src : source_block md f pl rc fs b) by (repeat split; auto; apply All; now left).
      pose proof (fusion_preserves_scan _ V Plain _ _ _ _ _ _ Src Fuse) as Middle.
      pose proof (consecutive _ _ _ _ (Prepare _ _ _ _ _ Src) Middle) as First.
      pose proof (consecutive _ _ _ _ First (Abi _ _ _ _ _ _ _ _ Src Fuse Lowered)) as Pass.
      destruct (lower_one pm b pb reads _ _ L P J Pass) as (ds & D & H).
      destruct (IH ltac:(intros x X; apply All; now right)) as (cs & K & Rest).
      exists (ds ++ cs). split.
      + cbn [map flat_map]. eapply Permutation_trans; [exact (Permutation_app D K)|].
        rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app.
      + intro Gone. constructor.
        * apply H. intros n hr R I. apply (Gone _ _ R). apply in_or_app. now left.
        * apply Rest. intros n hr R I. apply (Gone _ _ R). apply in_or_app. now right. }
  destruct (Fold _ _ Blocks (incl_refl _)) as (gone & D & H).
  exists gone. rewrite original_names, allocated_blocks_map. split; [|exact H].
  unfold materialized. rewrite <- app_assoc. apply Permutation_app_head. exact D.
Qed.

Theorem transfer_from_stages : transfer_statement md.
Proof.
  intros f pl rc M L C. destruct (lower_all _ _ _ M L C) as (gone & D & Transfer).
  pose proof (Permutation_NoDup D (valid_function_temps _ _ V M)) as Unique.
  apply Transfer. intros n r R I. cbn [allocated_placement pm_home] in R.
  unfold temp_home in R. destruct (has_home _ _ _) eqn:Home; [|discriminate].
  apply andb_true_iff in Home as [Kept _]. apply existsb_exists in Kept as (x & X & E).
  apply term_eqb_eq in E. subst x. apply in_split in I as (prefix & suffix & ->).
  rewrite app_assoc in Unique. apply NoDup_remove_2 in Unique. apply Unique.
  apply in_or_app. left. apply in_or_app. now left.
Qed.

(** A retained name occurs exactly once on each side. This also
    establishes the multiplicity guard in the allocation statement. *)
Lemma single_result n xs : NoDup xs -> In n xs -> filter (name_eqb n) xs = [n].
Proof.
  intros Unique I. apply in_split in I as (pre & post & ->).
  apply NoDup_remove_2 in Unique.
  assert (Empty : filter (name_eqb n) (pre ++ post) = []).
  { destruct (filter _ _) as [|x rest] eqn:F; [reflexivity|].
    assert (X : In x (filter (name_eqb n) (pre ++ post))) by (rewrite F; now left).
    apply filter_In in X as [X E]. apply term_eqb_eq in E. subst x. contradiction. }
  rewrite filter_app in Empty. apply app_eq_nil in Empty as [P Q].
  rewrite filter_app, P. cbn [filter]. rewrite Q. unfold name_eqb. now rewrite term_eqb_refl.
Qed.

Theorem materialized_from_stages : fully_materialized md.
Proof.
  intros f pl rc M L C kept n I. destruct (lower_all _ _ _ M L C) as (gone & D & _).
  pose proof (valid_function_temps _ _ V M) as N.
  pose proof (Permutation_NoDup D N) as U. apply NoDup_app_remove_r in U.
  assert (J : In n (map fst (function_temps f))).
  { eapply Permutation_in; [exact (Permutation_sym D)|]. apply in_or_app. now left. }
  now rewrite (single_result _ kept U I), (single_result _ _ N J).
Qed.
End Accounting.
