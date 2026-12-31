(** A two-file program enters [main] through its public label with a caller
    that keeps the argument vector alive. The image passes the checker
    and meets the contracts with no private library [[root|roots]].

    GNU Hello and bzip2 both match the entry ABI in native runs. Neither
    start meets the full entry premise yet. Their callers retain special
    objects that the heap model cannot represent, and Linux backs part of
    the required stack on demand. *)

From Stdlib Require Import List Bool ZArith Eqdep_dec.
From Backend Require Import SelectRuntime SelectTerms SelectCrossEdge ImageViews MainFiles MainReplay MainSpace MainAdmission.
From Backend Require JointLabel NextChoice Joint ImageExtended LinkedSafety.
From Backend Require Import MainGrants MainLinks MainHonest MainSupply.
From Backend Require BufferedOrigin FixedActivation.
Lemma child : Joint.RuntimeAtChild raw units V providers locate relocate root first.
Proof. unfold Joint.RuntimeAtChild,Joint.RuntimeAtChild_roots. intros. apply runtime. Qed.
Lemma same : LinkedSafety.accepted linked choices H V first accepted_image = accepted.
Proof. apply (UIP_dec bool_dec). Qed.

(** The linked image passes the checker with the original caller frame in place. *)
Theorem instance : ImageExtended.safe_extended files locate units relocate V (NextChoice.links files owner) root first.
Proof.
  pose proof (JointLabel.linked_memory_safe_at_label (extra:=nil) linked choices H V root first accepted_image) as Apply.
  cbn zeta in Apply. unfold LinkedSafety.files in Apply. rewrite same in Apply.
  exact (Apply admitted_start eq_refl globals stack_space (fun p h => False_rect _ h) locals packet sound services
    (runtime root empty_frame) maps guarded child supplied).
Qed.
Lemma room : BufferedOrigin.room (program (files root)) first.
Proof.
  pose proof (FixedActivation.initial _ _ _ admitted_start) as Entry.
  exact (proj2 (proj1 (proj2 (FixedActivation.activation _ _ _ _ Entry eq_refl)))).
Qed.
