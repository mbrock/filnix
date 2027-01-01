(** A helper sees the adapter's physical loan, while the registered
    [[root]] slots belong to the public caller. Both calls start on
    the same machine, so the collector follows the same older links. *)
From Backend Require BufferedAccess BufferedBase FixedSender BufferedScan BufferedPins.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Checks Amd64NativeHeap Amd64File Located Gimso SelectRep SelectRuntime SelectRetained SelectGetter.
From Backend Require PacketRoot PacketTransfer ColdOrigin ImageOrigin.
Local Open Scope Z_scope.

Lemma helper_access w md c v t K m ro arrays K' m' ro' arrays' rt name :
  let d := PacketTransfer.physical c in
  BufferedAccess.ready w md c -> honest w rt -> checked_input w name v -> borrows w d name v ->
  call_helper rt name v = Some t -> helper_prefix c v -> metadata_kept w (call_machine c) v ->
  holds (registered_frame w) w c m v K ro arrays ->
  (separated (registered_frame w) K m arrays v -> separated (registered_frame w) K' m' arrays' t) ->
  (forall b, hidden (registered_frame w) b -> K' b -> K b) ->
  (forall lw cap, metadata_kept w v t -> home_lower w K m ro v lw cap -> home_lower w K' m' ro' t lw cap) ->
  holds (registered_frame w) w c m' t K' ro' arrays'.
Proof.
  intros d Ready H Valid Loan Call (SP & NZ & Low & ls & Prefix) Initial Held Space Back Move.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  destruct (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) as (_ & _ & _ & _ & Meta & Frames & _).
  eapply held_change_by; [exact Preserve|exact Held|apply (registered_ok _ _ H d name v t Valid Loan Call)|
    |apply Space; exact (space_held _ _ _ _ _ _ _ _ Held)|exact Back|intros; now apply Move].
  - exact (BufferedPins.away_access _ _ _ Ready).
  - exact (helper_surviving_by w md c name v t ls Preserve (links_held _ _ _ _ _ _ _ _ Held) SP NZ Low Prefix Frames Initial).
Qed.

(** The cache may add roots when a getter returns. It cannot claim a
    hidden stack object or change a previously retained permission. *)
Lemma publish_access w md c l K ro arrays v t name rt :
  BufferedAccess.ready w md c -> honest w rt -> checked_input w name v -> borrows w (PacketTransfer.physical c) name v ->
  call_helper rt name v = Some t -> helper_prefix c v -> retained_on w md c l v K ro arrays ->
  may_publish w name = true -> represents_memory w t (lc_mem l) -> private_heap (call_machine c) K (lc_mem l) ro arrays t ->
  exists (K' : SelectFootprint.tracked) (ro' : oid -> bool) arrays',
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arrays'.
Proof.
  intros Ready H Valid Loan Call Prefix [Hist Locks Apart Old Data Meta Shadows Initial Held Hidden] Kind Next Private.
  destruct (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) as (_ & _ & Preserve & _ & Saved & _ & _ & Effect).
  destruct (Preserve Locks Apart) as [Locks' Apart'].
  unfold cache_effect in Effect. rewrite Kind in Effect.
  destruct (Effect _ _ _ _ Hist Next Data Private Meta Shadows) as (K' & ro' & arrays' & More & Handles & Data' & Dead & Shadows' & New & Meta' & Space & StackOld).
  exists K',ro',arrays'. split; [exact (conj More (conj Handles (conj Dead StackOld)))|]. constructor; try assumption.
  - eapply keep_metadata; eassumption.
  - eapply helper_access; [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|exact Initial|exact Held|exact Space| |].
    + intros b B NewB. destruct (Hidden b B) as [e F]. exact (StackOld b _ NewB F eq_refl).
    + intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|exact More|exact Handles|exact Dead|exact Same].
Qed.

Definition helper w md c v t K m ro arrays K' m' ro' arrays' rt name R :=
  helper_access w md c v t K m ro arrays K' m' ro' arrays' rt name (BufferedAccess.ordinary _ _ _ R).
Definition publish w md c l K ro arrays v t name rt R :=
  publish_access w md c l K ro arrays v t name rt (BufferedAccess.ordinary _ _ _ R).
