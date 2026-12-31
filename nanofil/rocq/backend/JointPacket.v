(** The variadic function has a public adapter and a private body.
    The loader must locate both and keep the body address readable
    when the adapter enters. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Amd64Aux Gimso SelectRep SelectFootprint SelectRuntime SelectLocalSpace SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport.
From Backend Require DirectManifest NextChoice Ownership.
From Backend Require Import JointFiles JointWorld JointBase.
From Backend Require JointLinks.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma adapter (available : bool) : adapter_link (at_file V vi) ((files available) vi) Body.varg.
Proof.
  exists 34048. split; [reflexivity|]. split.
  - split; [reflexivity|]. split; [reflexivity|]. exists "v",1,(firstn 79 (lines 1)),(skipn 91 (lines 1)). split; reflexivity.
  - intros u m H. destruct (JointLinks.word u m 34048 H ltac:(lia)) as [M E]. split; [exact M|].
    intros pl pc Plan Pc. vm_compute in Plan. injection Plan as <-. vm_compute in Pc. injection Pc as <-. rewrite E. vm_compute. reflexivity.
Qed.
Lemma packet (available : bool) i site sig : NextChoice.loader (files available) (DirectManifest.owner providers) locate relocate V i site sig.
Proof.
  intros Check j base f q Owner Lower Found Label.
  assert (No : fast_object (at_file V i) (site_name site) = None).
  { unfold NextChoice.check in Check. cbn zeta in Check. rewrite Owner in Check.
    destruct (find_fn _ _); [discriminate|]. destruct (fast_object _ _); [discriminate|reflexivity]. }
  change (JointFiles.lower (site_name site) = Some base) in Lower. unfold JointFiles.lower in Lower.
  repeat match type of Lower with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
    match goal with H : name_eqb (site_name site) _ = true |- _ => apply term_eqb_eq in H; rewrite H in No,Owner,Found,Label end; try discriminate.
  vm_compute in Owner. injection Owner as <-. injection Lower as <-.
  change (Some (Semantics.Defined Body.varg) = Some (Semantics.Defined f)) in Found. injection Found as <-.
  change (Some 40%nat = Some q) in Label. injection Label as <-. split; [|exact (adapter available)].
  split; [vm_compute; easy|]. intros u m H. destruct (JointLinks.word u m (33968+16) H ltac:(lia)) as [M E],(JointLinks.word u m (33968+8) H ltac:(lia)) as [N F].
  rewrite E,F. split; [exact M|]. split; [reflexivity|]. split; [exact N|reflexivity].
Qed.
