(** When the callee returns, the caller recovers the stack space that
    it lent to the call. The registered bytes account for the rest of
    the caller's frame, including its links to older frames. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack SelectFootprint
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep.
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

(** The return map describes the words that the collector will see.
    Registration also identifies the objects that the caller saw. *)
Lemma compiled_entries w D base s v K m K' m' :
  tls s = tls base -> context_slots (rebind w D) s K' m' v (stack v) ->
  (forall i, SelectRuntime.pins D i <-> frozen (private D) s (Values.addr i) /\ present K m i) ->
  (forall i, SelectRuntime.pins D i -> present K' m' i) ->
  (forall k i, handle_pins D k i <-> frozen (private D) s (Values.addr i) /\ handles K k i) ->
  (forall k i, handle_pins D k i -> handles K' k i) ->
  all_slots (rebind w D) K' m' v (tls base) (stack v) (top_link base v) (word_at v (top_link base v+8)) /\
  kept_entries (rebind w D) s K m K' m'.
Proof.
  intros TLS [Shape [Words _]] Capture Held CaptureH HeldH. split.
  - unfold top_link in *. rewrite <- TLS. now split.
  - split.
    + intros b Word i r Eq I Found. apply Held,Capture. rewrite Eq. split; [exact Word|split; [exact I|now exists r]].
    + intros k i Word I. apply HeldH,CaptureH. now split.
Qed.

(** Restoring the lender needs its roots, not a particular definition of
    an IR run. We keep the callee's path and its output memory together. *)
Theorem restore_run run w origin c F thread D ge pc v o m :
  let a := call_machine origin in let s := call_machine c in
  (exists K,caller_roots w K a (call_memory origin)) -> stack_space w origin -> (represents_memory w v m -> slots_at origin v) ->
  outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered F w c -> surviving a s -> registered_at w thread c F D ->
  compiled_by run (rebind w D) ge c pc v o m ->
  delivered_by run F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles)
    (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held & Reserve).
  pose proof Entry as (Addr & _ & _ & _ & _ & Limit & Thread & High & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. split; [exact Start|]. split; [exact Neg|]. split; [exact Run|].
  split; [exact Empty|]. split; [exact Done|]. split; [exact Exit|]. split; [exact Free|]. split; [exact Out|].
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained_by w origin c F Ready Base Entry Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin c F Base Entry v D
          (Overflow (history _ _ _ _ _ _ _ State)) Loan Back _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        intros x Range Miss. apply Complete. right. rewrite Base. now split.
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact (conj Held Reserve)].
        exact (compiled_entries w D (outer F) s v (SelectContext.kept F) (call_memory c) K m
          Thread Slots Pins (pins_held _ _ _ _ _ _ _ _ Held) Handles (handles_held _ _ _ _ _ _ _ _ Held)).
Qed.

Theorem restore E w md origin c F thread D ge pc v o m :
  let a := call_machine origin in let s := call_machine c in
  ready w md origin -> stack_space w origin -> (represents_memory w v m -> slots_at origin v) ->
  outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered F w c -> surviving a s -> registered_at w thread c F D ->
  compiled_delivery E (rebind w D) ge c pc v o m ->
  delivered_open_with E F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready. exact (restore_run (Gimso.ir_runs E) w origin c F thread D ge pc v o m
    (entry_frames _ _ _ (fixed_preservation _ _ _ Ready))).
Qed.
