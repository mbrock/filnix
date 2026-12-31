(** The adapter reads its arguments from a buffer, so it borrows no
    incoming stack slots. We use that smaller loan to recover the
    sender's saved pointers when the adapter returns. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep SelectCrossRestore SelectIndirectLink.
From Backend Require PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.

Definition erase F := Context (outer F) (loan F) (continuation F) (SelectContext.links F) (saved F)
  (SelectContext.kept F) (readonly F) (arrays F) [].
Definition physical c := let f := call_function c in mkFunctionCall (call_label c)
  (mkFunc (fn_name f) (fn_linkage f) (fn_ret f) [] (fn_blocks f)) [] (call_memory c) (call_machine c).
Lemma enter F w c args : entered_generic F w c args -> entered (erase F) w (physical c).
Proof.
  intros (A & B & C & D & E & G & H & I0 & J & K & L & M & N & O0 & P & _).
  do 4 (split; [assumption|]). split; [right; intros i []|].
  do 11 (split; [assumption|]). split; [constructor|intros n; exact I].
Qed.
Lemma physical_loan c x : PacketRoot.adapter c = true ->
  (PacketRoot.lent c x <-> lent (physical c) x).
Proof. intros A. unfold PacketRoot.lent,PacketRoot.stack_end. rewrite A. reflexivity. Qed.

Theorem restore E w md origin c F thread D ge pc v o m args :
  let a := call_machine origin in let s := call_machine c in
  ready w md origin -> stack_space w origin -> overflow_backed w origin -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered_generic F w c args -> surviving a s -> registered_generic w thread c F D ->
  PacketRoot.adapter c = true -> PacketRoot.generic_file_result E (rebind w D) ge c pc v o m ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F c v K m) F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles) Adapter
    [(fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held) _].
  pose proof Entry as (Addr & _ & _ & _ & Limit & Thread & High & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. do 8 (split; [assumption|]).
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained w md origin (physical c) (erase F) Ready Base (enter _ _ _ _ Entry) Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin (physical c) (erase F) Base (enter _ _ _ _ Entry) v D
          (Overflow v m (history _ _ _ _ _ _ _ State)) Loan _ _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        -- intros x X. exact (Back x (proj2 (physical_loan c x Adapter) X)).
        -- intros x Range Miss. apply Complete. right. rewrite Base. split; [exact Range|].
           intros [R|R]; apply Miss; [apply lent_stack; exact R|right; exact R].
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact Held].
        exact (compiled_entries w D (outer F) s v (SelectContext.kept F) (call_memory c) K m
          Thread Slots Pins (pins_held _ _ _ _ _ _ _ _ Held) Handles (handles_held _ _ _ _ _ _ _ _ Held)).
Qed.
