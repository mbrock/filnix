(** A caller can pass a pointer to an object it has already freed.
    When the callee loads that pointer into a register, the collector
    must still keep the object's header. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics Identity.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64Aux Amd64NativeHeap
  Located SelectTerms SelectRep SelectFootprint SelectRuntime SelectRetained SelectShadowKeep SelectVariadicStep SelectSnapshotWords.
Import ListNotations.
Local Open Scope Z_scope.

Definition lower v b i := let a := Amd64Aux.aux_address (Amd64Machine.bytes v) b in
  if a =? 0 then 0 else read_at S64 (bytes v) (a + 8*Z.of_nat i).

(** Promotion allocates a fresh packet. Copying its arguments never
    creates a box, even when the allocator reused an old address. *)
Lemma direct_packet xs a m x : atomic_address m x = None ->
  atomic_address (snapshot_values xs a m) x = None.
Proof.
  revert a m. induction xs as [|y ys IH]; intros a m Empty; [exact Empty|].
  destruct y; cbn [snapshot_values]; apply IH; try exact Empty.
  cbn [atomic_address store_aux store_bytes]. now destruct (x =? a).
Qed.

Section Prefix.
Context (w : world) (md : Syntax.module) (c : function_call) (l : lconfig) (v : machine)
  (ro : oid -> bool) (m : mem) (xs : list word) (b : Z).
Hypothesis Mem : lc_mem l = promoted m xs b.
Hypothesis Fresh : xs <> [] -> fresh m (packet_request xs) b.

Lemma packet_root (K : SelectFootprint.tracked) : K (new_id m b) -> ro (new_id m b) = true -> xs <> [] ->
  lower_on K (lc_mem l) ro v b (Ro (Memory.new_id m b)).
Proof.
  intros Keep Flag Nonempty. left. left. split; [|right; exists (new_id m b); rewrite Flag; auto].
  replace (Ro (Memory.new_id m b)) with (object_cap (Memory.new_id m b) (ro (Memory.new_id m b))) by now rewrite Flag.
  rewrite Mem. eapply (RegionRoot _ _ (new_id m b)). exact (found m xs b (Fresh Nonempty) Nonempty).
Qed.

Lemma keep_prefix n K arrays : retained_on w md c l v K ro arrays ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> (n <= length xs)%nat ->
  exists (more : tracked) arr, (forall d, K d -> more d) /\ (forall k i, handles K k i -> handles more k i) /\
    (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) -> more d -> K d) /\
    retained_on w md c l v more ro arr /\
    forall i, (i < n)%nat -> home_lower w more (lc_mem l) ro v (lower v b i) (aux_at (lc_mem l) (b+8*Z.of_nat i)).
Proof.
  intros State Root. induction n as [|n IH]; intro Len.
  - exists K,arrays. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact State|intros; lia].
  - destruct (IH ltac:(lia)) as (mid & table & Sub & SubH & Prior & Held & Old).
    assert (Nonempty : xs <> []) by (intro E; rewrite E in Len; cbn in Len; lia).
    destruct (Root Nonempty) as [Member Flag]. specialize (Sub (new_id m b) Member) as Base.
    pose proof (packet_root mid Base Flag Nonempty) as Authority.
    pose proof (retained_heap _ _ _ _ _ _ _ _ Held) as Heap.
    pose proof (found m xs b (Fresh Nonempty) Nonempty) as Region. rewrite <- Mem in Region.
    destruct (bounds m xs b (Fresh Nonempty) n ltac:(lia)) as (Low & High & Align & Pass).
    rewrite <- Mem in Pass.
    pose proof (shadows_on _ _ _ _ _ Heap _ _ Base Region _ (conj Low (conj High Align))) as Slot.
    pose proof (proj2 (array_on _ _ _ _ _ Heap _ _ Base Region)) as Array.
    assert (Read : lower_on mid (lc_mem l) ro v (lower v b n) (aux_at (lc_mem l) (b+8*Z.of_nat n)) /\
      (aux_at (lc_mem l) (b+8*Z.of_nat n) = CNone \/ table (new_id m b) <> 0 /\
        resolved v (read_at S64 (bytes v) (table (new_id m b) + (b+8*Z.of_nat n-b))) = lower v b n)).
    { unfold lower,shadow_on in *. cbn [addr new_id] in Array,Slot. rewrite Array. replace (b+8*Z.of_nat n-b) with (8*Z.of_nat n) in * by lia.
      destruct (table (new_id m b) =? 0) eqn:Zero.
      - rewrite (proj1 Slot). split; [left; left; split; [constructor|now left]|now left].
      - destruct Slot as (_ & _ & _ & Pair & _ & L).
        assert (Empty : atomic_address (lc_mem l) (b+8*Z.of_nat n) = None).
        { rewrite Mem. destruct xs; [contradiction|]. unfold promoted. apply direct_packet.
          cbn [allocated atomic_address]. cbn [r_end] in High.
          rewrite (proj2 (Z.leb_le _ _) Low). destruct (_ <? _) eqn:E; [reflexivity|apply Z.ltb_ge in E; lia]. }
        unfold pair_entry in Pair. unfold resolved in L |- *. destruct (_ =? 0) in Pair,L |- *.
        + split; [exact L|right; split; [now apply Z.eqb_neq|reflexivity]].
        + destruct Pair as (_ & _ & _ & _ & _ & A). congruence. }
    destruct (retain_read w md c l v mid ro table (new_id m b) _ _ _ Held Authority ltac:(now rewrite Flag) Pass (proj1 Read) (proj2 Read))
      as (more & arr & Grow & Handles & Before & Next & Last).
    exists more,arr. split; [auto|]. split; [auto|]. split; [intros d e F M; apply (Prior d e F); exact (Before d _ F eq_refl M)|]. split; [exact Next|]. intros i I.
    destruct (Nat.eq_dec i n) as [->|Ne]; [exact Last|].
    eapply home_change; [apply Old; lia|reflexivity|auto|exact Handles|reflexivity|intros; now split].
Qed.
End Prefix.
