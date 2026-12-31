(** A two-file program enters [main] through its public label with a caller
    that keeps the argument vector alive. Both safety theorems apply once
    we supply the instruction proofs for fixed frames.

    GNU Hello and bzip2 both match the entry ABI in native runs. Neither
    start meets the full entry premise yet. Their callers retain special
    objects that the heap model cannot represent, and Linux backs part of
    the required stack on demand. *)

From Stdlib Require Import List Bool ZArith Eqdep_dec.
From Backend Require Import SelectRuntime SelectTerms SelectCrossEdge ImageViews MainFiles MainReplay MainSpace MainAdmission.
From Backend Require JointFamilies JointLabel NextChoice Joint ImageExtended LinkedSafety.
From Backend Require Import MainGrants MainLinks MainHonest MainSupply.
From Backend Require ResolutionControl BufferedOrigin FixedActivation.
Lemma child : Joint.RuntimeAtChild raw units V providers locate relocate root first.
Proof. unfold Joint.RuntimeAtChild,Joint.RuntimeAtChild_roots. intros. apply runtime. Qed.
Lemma same : LinkedSafety.accepted linked choices H V first accepted_image = accepted.
Proof. apply (UIP_dec bool_dec). Qed.

(** The linked image passes the checker with the original caller frame in place. *)
Theorem instance : JointFamilies.FixedRows (extra:=nil) JointFamilies.disabled raw locate units relocate V providers root first ->
  ImageExtended.safe_extended files locate units relocate V (NextChoice.links files owner) root first.
Proof.
  intro Rows.
  pose proof (JointLabel.linked_memory_safe_at_label linked choices H V root first accepted_image) as Apply.
  cbn zeta in Apply. unfold LinkedSafety.files in Apply. rewrite same in Apply.
  exact (Apply Rows admitted_start eq_refl globals stack_space locals packet sound services
    (runtime root empty_frame) maps guarded child supplied).
Qed.
Lemma room : BufferedOrigin.room (program (files root)) first.
Proof.
  pose proof (FixedActivation.initial _ _ _ admitted_start) as Entry.
  exact (proj2 (proj1 (proj2 (FixedActivation.activation _ _ _ _ Entry eq_refl)))).
Qed.

(** We can also supply each check separately to the theorem for an explicit image. *)
Theorem direct : JointFamilies.FixedRows (extra:=nil) JointFamilies.disabled raw locate units relocate V providers root first ->
  ImageExtended.safe_extended files locate units relocate V (NextChoice.links files owner) root first.
Proof.
  intro Rows.
  destruct (LinkedSafety.checks linked choices H V root first accepted_image) as (Resolve & Place & Providers & Inventory & Checked).
  unfold LinkedSafety.files in *. rewrite same in *.
  exact (JointLabel.supplied_image_at_label T 0 source lines points 2 accepted choose H ResolutionControl.same patch nil V providers library provide marks root first
    Rows Resolve Place Providers Inventory Checked sound services (runtime root empty_frame) admitted_start eq_refl globals stack_space maps guarded locals packet child supplied).
Qed.
