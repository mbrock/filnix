(** Only the root call enters the caller. The code in the second
    file may receive any arguments that its contract admits. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Syntax Semantics.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64File Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectDriver SelectTerms SelectRouting SelectFamilies SelectCrossEdge
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample ImageSelection OverrideSupply.
From Backend Require OverrideReplay LinkedIR ImageSafety ImageEnter OverrideLinks.
Import ListNotations.

Lemma root D c : ready (rebind shared D) md c ->
  ImageEnter.called pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup source_id call source_id D c ->
  D = registered_frame shared /\ c = call.
Proof.
  intros Ready (log & rest & p & Run & At & Why).
  destruct (proj1 (ready_at _ _ _ Ready)) as ([Member|[]] & spec & world & Spec & Label & _).
  injection Member as Eq. rewrite <- Eq in Spec.
  assert (Same : spec = SelectStubExample.spec) by
    (change (Some SelectStubExample.spec = Some spec) in Spec; now injection Spec).
  rewrite Label,Same in At. change (Some 5%nat = Some p) in At. injection At as <-.
  destruct (OverrideReplay.checkpoint _ _ _ Run eq_refl) as (_ & _ & Empty).
  specialize (Empty (Nat.le_0_l _)). subst log. inversion Why. now split.
Qed.

Definition E := LinkedIR.E_link SelectCrossPair.lookup.
Definition routed Linked Services := mode pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup source_id
  (registered_frame shared) Linked Services.
Lemma rows : (forall Linked Services, task E (routed Linked Services) fam_branch) ->
  (forall Linked Services, task E (routed Linked Services) (fam_outside md)) ->
  ImageSafety.rows_on pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup source_id call (fun _ => true).
Proof.
  intros Branch Outside _ Linked Services _ _ _ _ _ _ _ i D c Active A w [Honest [Either _]] Called.
  pose proof (ImagePoint.fixed_ready _ _ _ (OverrideLinks.fixed_files i) Either) as Ready.
  unfold w,A in *. destruct (either_file i) as [->| ->].
  - destruct (root _ _ Ready Called) as [-> ->].
    exact (source E (routed Linked (Services _ Active)) (fun _ _ => eq_refl) (Branch _ _) (Outside _ _)).
  - exact (leaf E (rebind shared D) c (mode pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup leaf_id D
      Linked (Services _ Active)) Honest (fun _ _ => eq_refl)).
Qed.
