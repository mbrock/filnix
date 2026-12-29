(** When the callee returns, the caller recovers the stack space that
    it lent to the call. The registered bytes account for the rest of
    the caller's frame, including its links to older frames. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit.
Import ListNotations.
Local Open Scope Z_scope.

Lemma retained_rebind w D s m v K ro arr : retained w s m v K ro arr <-> retained (rebind w D) s m v K ro arr.
Proof.
  split; intros [Hist Locks Caches Heap Data Apart Rules Meta]; constructor; try assumption.
  - now apply apart_same.
  - now apply rules_same.
  - exact (proj2 (apart_same w D _ _ _ _ _) Apart).
  - exact (proj2 (rules_same w D _ _ _ _ _) Rules).
Qed.

Theorem restore E w md origin c F thread D ge pc v o m :
  let a := call_machine origin in let s := call_machine c in
  ready w md origin -> stack_space w origin -> overflow_backed w origin -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered F w c -> surviving a s -> registered_at w thread c F D ->
  delivered_open_with E (initial_context c (fun _ => False) (fun _ => false)) (rebind w D) ge c pc v o m ->
  delivered_open_with E F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _)
    (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held).
  pose proof Entry as (Addr & _ & _ & _ & _ & Limit & Thread & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. split; [exact Start|]. split; [exact Neg|]. split; [exact Run|].
  split; [exact Empty|]. split; [exact Done|]. split; [exact Exit|]. split; [exact Free|]. split; [exact Out|].
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained w md origin c F Ready Base Entry Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin c F Base Entry v m K ro arr State D Overflow Loan Back _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        intros x Range Miss. apply Complete. right. rewrite Base. now split.
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact Held].
        unfold top_link. rewrite <- Thread. exact Slots.
Qed.
