(** We characterize when Nanofil turns a list of ordinary
    stores into a single check and stores at fixed offsets.
    The answer is the same in every optimizing check mode.
    A store must fit in the original word, even if the
    caller actually supplied a much larger object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs Checks Compile Amd64Compiled
  Amd64Patch Amd64Overlay Amd64OverlayPipeline Amd64OverlayReuse
  Amd64OverlayRenew Amd64OverlayNarrow Amd64OverlaySchedule.
From Backend Require CheckRenew CheckGuard CheckHoist HalfCheck Schedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma written_inside d es :
  Forall (contained d) es <-> Forall (inside 8) (map (written_field d) es).
Proof. rewrite Forall_map. reflexivity. Qed.

Theorem one_check mode x d es :
  mode <> CMReference -> Forall (contained d) es ->
  optimized_stores mode x d es = overlay x d es.
Proof.
  intros Optimize Good.
  pose proof (proj1 (written_inside d es) Good) as Fits.
  unfold optimized_stores.
  destruct mode.
  { contradiction. }
  all: cbv beta iota zeta delta [checks_module combined_module forwarded_module renewed_module reused_module];
       rewrite overlay_reused by exact Good.
  all: try reflexivity.
  all: unfold overlay, over_module;
       cbn [CheckRenew.renew_checks_module CheckRenew.renew_checks_item map];
       rewrite over_renewed.
  all: try reflexivity.
  all: cbn [HalfCheck.half_checks_module HalfCheck.half_checks_item
            CheckGuard.guard_checks_module CheckGuard.guard_checks_item
            CheckHoist.hoist_checks_module CheckHoist.hoist_checks_item
            Schedule.schedule_checks_module Schedule.schedule_checks_item map].
  all: first [rewrite over_guard | rewrite over_hoist | rewrite over_half |
              rewrite over_scheduled by exact Fits]; reflexivity.
Qed.

Lemma over_valid mode x d es :
  mode <> CMReference -> Forall (contained d) es ->
  valid (overlay x d es) = Some true.
Proof.
  intros Optimize Good.
  rewrite <- (one_check mode x d es Optimize Good).
  exact (proj1 (proj2 (ordinary_pipeline mode x d es))).
Qed.

(** ## The converse from validation

    A later store can ask the validator for the union of
    several checked intervals. Here the list contains just
    the one check. The arithmetic test is the same one as
    for a record update, even though the proof has a
    different name. *)

Lemma renamed_test once f :
  covered_access (over_store f) (TAtom "chk0") 0 8 Write 1 ||
  hull_covered (over_store f) (TAtom "chk0") (Tmp (TAtom "p")) 0 1 [first_fact] once =
  covered_access (write_field f) (TAtom "span") 0 8 Write 1 ||
  hull_covered (write_field f) (TAtom "span") (Tmp (TAtom "p")) 0 1 [authority 8] once.
Proof.
  unfold hull_covered. generalize pointer_distance. intro distance.
  cbn [over_store write_field raw_access]. rewrite field_size_align.
  cbn [flat_map authority first_fact f_p f_lo f_hi f_r].
  destruct f as [[] off v]; reflexivity.
Qed.

Lemma over_test s f fs :
  checked_inst_rest s (over_store f) (map over_store fs) [first_fact] =
    if covered_access (write_field f) (TAtom "span") 0 8 Write 1 ||
       hull_covered (write_field f) (TAtom "span") (Tmp (TAtom "p")) 0 1 [authority 8] (s_once s)
    then Some (map over_store fs,[first_fact]) else None.
Proof. rewrite <- renamed_test. destruct f as [[] off v]; reflexivity. Qed.

Lemma over_walk s fs fuel out :
  checked_insts s fuel (map over_store fs) [first_fact] = Some out ->
  Forall (inside 8) fs.
Proof.
  revert fuel. induction fs as [|f fs IH]; intros fuel Checked; [constructor|].
  destruct fuel as [|fuel]; [discriminate|].
  cbn [map checked_insts] in Checked.
  rewrite over_test in Checked. destruct (_ || _) eqn:Test; [|discriminate].
  constructor; [exact (field_test _ _ _ Test)|exact (IH _ Checked)].
Qed.

Theorem over_bounds x d fs :
  valid (over_module x d fs) = Some true -> Forall (inside 8) fs.
Proof.
  intro Valid.
  destruct (validated_evidence _ (over_function x d fs) Valid eq_refl (or_introl eq_refl))
    as (s & Pass).
  unfold evidence_pass in Pass.
  cbn [over_function fn_blocks fold_left b_insts] in Pass.
  destruct (checked_insts _ _ _ _) as [out|] eqn:Walk; [|discriminate].
  change (checked_insts s (S (List.length (over_insts x d fs)))
    (over_insts x d fs) [] = Some out) in Walk.
  change (checked_insts s (S (S (List.length (map over_store fs)))) (map over_store fs) [first_fact] = Some out)
    in Walk.
  eapply over_walk. exact Walk.
Qed.


Lemma overlay_valid_iff x d es :
  valid (overlay x d es) = Some true <-> Forall (contained d) es.
Proof.
  split.
  - intro Valid. apply written_inside. exact (over_bounds _ _ _ Valid).
  - apply (over_valid CMReuse); discriminate.
Qed.

Lemma reference_keeps_checks x d e es :
  inserted_module x d (e :: es) <> overlay x d (e :: es).
Proof.
  intro Same. unfold inserted_module, overlay, over_module in Same.
  assert (Len : List.length (checked_stores x d (e :: es)) =
    List.length (over_insts x d (map (written_field d) (e :: es)))).
  { assert (Eq : inserted_function x d (e :: es) =
                 over_function x d (map (written_field d) (e :: es))) by congruence.
    exact (f_equal (fun f => List.length
      (b_insts (hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks f)))) Eq). }
  rewrite overlay_counts in Len. cbn [List.length] in Len. lia.
Qed.

Theorem overlay_exact mode x d e es :
  final_module mode (ordinary_source x d (e :: es)) = Some (overlay x d (e :: es)) <->
  mode <> CMReference /\ Forall (contained d) (e :: es).
Proof.
  destruct (ordinary_pipeline mode x d (e :: es)) as (Final & Valid & Code).
  rewrite Final. split.
  - intro E. injection E as E. split.
    + intro Ref. subst mode. exact (reference_keeps_checks x d e es E).
    + apply (overlay_valid_iff x d). now rewrite <- E.
  - intros [Mode Good]. now rewrite (one_check mode x d _ Mode Good).
Qed.

Theorem overlay_pieces mode x d es :
  mode <> CMReference -> Forall (contained d) es ->
  compile_allocated_checks mode (ordinary_source x d es) =
    Pieces (module_code_allocated (overlay x d es)).
Proof.
  intros Mode Good. rewrite <- (one_check mode x d es Mode Good).
  exact (proj2 (proj2 (ordinary_pipeline mode x d es))).
Qed.
