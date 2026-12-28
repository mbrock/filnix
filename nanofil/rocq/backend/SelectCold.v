(** The first request for a global can run other getters while it
    fills the object's pointer slots. Before the runtime can trace
    those pointers, it must still find every [[root]] that the
    caller supplied when it started initialization. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## The next collection sees the same roots

    Begin may install a new [[origin]]. A relocation uses that origin
    from the frame instead of an argument register. We reconstruct
    the chain after the getter has restored the thread register. *)

Lemma slot_counts w v t o i : metadata_kept w v t -> listed w o (word_at v o) ->
  ordinary v (word_at v o) i -> word_at t o = word_at v o /\ ordinary t (word_at t o) i.
Proof.
  intros Keep Entry Range. assert (Word : word_at t o = word_at v o).
  { apply read_at_agree. intros j R. change (0 <= j < 8) in R. eapply proj1. apply Keep.
    exists o,(word_at v o). split; [exact Entry|left; lia]. }
  split; [exact Word|]. rewrite Word. set (info := word_at v o) in *.
  assert (Count : forall off, off = 16 \/ off = 36 \/ off = 40 ->
    read_at S32 (bytes t) (info+off) = read_at S32 (bytes v) (info+off)).
  { intros off Offset. apply read_at_agree. intros j R. change (0 <= j < 4) in R.
    eapply proj1. apply Keep. exists o,info. split; [exact Entry|lia]. }
  unfold ordinary. now rewrite !Count by auto.
Qed.

Theorem begin_roots w c v t u K m :
  borrowed_storage w c begin_name v t -> tls v = tls (call_machine c) ->
  (forall p o, linked_frame v (passed v) p o -> stack v <= p /\ word_at v p <> top v) ->
  bytes u = bytes t -> mapped u = mapped t -> top u = top v -> word_at u (top u + 8) = passed v ->
  rooted w K v (passed v) m -> rooted w K u (word_at u (top u + 8)) m.
Proof.
  intros (_ & _ & _ & _ & Meta & Frames & Caches) Thread Bounds Bytes Map Head Saved Roots.
  rewrite Saved. unfold frame_storage in Frames. rewrite <- Thread in Frames.
  assert (Chain : forall p o, linked_frame v (passed v) p o -> linked_frame u (passed v) p o).
  { intros p o Link. induction Link as [N|p o Link IH Nonzero].
    - unfold linked_frame. rewrite Head. now apply current.
    - destruct (Bounds _ _ Link) as [Low Apart].
      destruct (Frames _ _ _ Link Low) as [[Next _] _].
      pose proof (parent _ _ _ _ _ Link Nonzero) as Older.
      destruct (Frames _ _ _ Older (proj1 (Bounds _ _ Older))) as (_ & Origin & _).
      destruct (Origin (or_introl Apart)) as [Old _].
      assert (Same : word_at u p = word_at v p) by (unfold word_at; rewrite Bytes; exact Next).
      pose proof (parent _ _ _ _ _ IH ltac:(now rewrite Same)) as After. rewrite Same in After.
      replace (word_at u (word_at v p + 8)) with (word_at v (word_at v p + 8)) in After;
        [exact After|unfold word_at; rewrite Bytes; symmetry; exact Old]. }
  intros b obj Kept Found. specialize (Roots b obj Kept Found). clear Kept Found obj.
  induction Roots as [b Slot|n g flag Entry Hit|b obj a d target Trace IH Keep Region Pos Cap Other Live].
  - destruct Slot as (p & o & Link & Nonzero & Entry & i & Range & Read & Value).
    destruct (slot_counts _ _ _ _ _ Meta Entry Range) as [Info Count].
    destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as (_ & _ & Words).
    destruct (Words Entry i Range) as [Same Access]. apply direct. exists p,o.
    split; [now apply Chain|]. split; [exact Nonzero|].
    assert (Word : word_at u o = word_at v o) by (unfold word_at; rewrite Bytes; exact Info).
    rewrite Word. split; [exact Entry|]. exists i. split.
    + unfold ordinary. rewrite Bytes, <- Info. exact Count.
    + unfold accessible, word_at in *. rewrite Map,Bytes. now rewrite Access,Same.
  - eapply registered; [exact Entry|].
    assert (Stable : forall p, p = address g \/ p = address g+8 ->
      word_at u p = word_at v p /\ accessible S64 p u = accessible S64 p v).
    { intros p At. specialize (Caches n g flag Entry). split.
      - unfold word_at. rewrite Bytes. apply read_at_agree. intros i R. cbn in R.
        exact (proj1 (Caches (p+i) ltac:(lia))).
      - unfold accessible. rewrite Map. apply eq_true_iff_eq. rewrite !all_mapped_spec.
        split; intros M i R; specialize (M i R); cbn in R; rewrite (proj2 (Caches (p+i) ltac:(lia))) in *; exact M. }
    destruct (Stable _ (or_introl eq_refl)) as [Left A]. destruct (Stable _ (or_intror eq_refl)) as [Right B].
    unfold published, cache_pair. now rewrite Left,Right,A,B.
  - eapply through_shadow; eassumption.
Qed.
