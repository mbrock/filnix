(** The adapter reads its arguments from a buffer, so it borrows no
    incoming stack slots. We use that smaller loan to recover the
    sender's saved pointers when the adapter returns. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep SelectCrossRestore SelectIndirectLink.
From Backend Require Import PacketTransfer.
From Backend Require PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.

(** The adapter can borrow less space than the caller reserved. The
    caller only needs the mapping on that smaller range to stay intact. *)
Lemma physical_loan c x : lent (physical c) x -> PacketRoot.lent c x.
Proof.
  intros [Range|Other]; [left|now right].
  change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8 * 0) in Range.
  unfold PacketRoot.stack_end. destruct (PacketRoot.adapter c); lia.
Qed.

(** We check the saved slots in the machine that actually returned.
    This avoids assuming that every machine maps the same stack. *)
Theorem restore_at_by E w origin c F thread D ge pc v o m args :
  let a := call_machine origin in let s := call_machine c in
  (exists K, caller_roots w K a (call_memory origin)) -> stack_space w origin -> slots_at origin v -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered_generic F w c args -> surviving a s -> registered_generic w thread c F D ->
  PacketRoot.generic_file_result E (rebind w D) ge c pc v o m ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F c v K m) F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles)
    [(fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held) _].
  pose proof Entry as (Addr & _ & _ & _ & Limit & Thread & High & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. do 8 (split; [assumption|]).
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained_by w origin (physical c) (erase F) Ready Base (enter _ _ _ _ Entry) Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin (physical c) (erase F) Base (enter _ _ _ _ Entry) v D
          Overflow Loan _ _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        -- intros x X. exact (Back x (physical_loan c x X)).
        -- intros x Range Miss. apply Complete. right. rewrite Base. split; [exact Range|].
           intros [R|R]; apply Miss; [apply lent_stack; exact R|right; exact R].
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact Held].
        exact (compiled_entries w D (outer F) s v (SelectContext.kept F) (call_memory c) K m
          Thread Slots Pins (pins_held _ _ _ _ _ _ _ _ Held) Handles (handles_held _ _ _ _ _ _ _ _ Held)).
Qed.

Theorem restore_at E w md origin c F thread D ge pc v o m args :
  let a := call_machine origin in let s := call_machine c in
  ready w md origin -> stack_space w origin -> slots_at origin v -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered_generic F w c args -> surviving a s -> registered_generic w thread c F D ->
  PacketRoot.generic_file_result E (rebind w D) ge c pc v o m ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F c v K m) F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready. exact (restore_at_by E w origin c F thread D ge pc v o m args
    (entry_frames _ _ _ (fixed_preservation _ _ _ Ready))).
Qed.
