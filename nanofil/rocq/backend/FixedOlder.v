(** Copying arguments does not add a collector [[frame]]. The private
    entry sees the same ordinary slots, auxiliary arrays and registered
    globals as the public adapter. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64NativeHeap Gimso SelectTerms
  SelectRep SelectRuntime SelectHeap SelectFootprint SelectRetained SelectMap SelectMapKeep
  SelectCrossMap SelectInv Amd64Step Amd64Checks.
From Backend Require FixedSender FixedScan BufferedOrigin BufferEntry PacketRoot ProviderScan ProviderFrames.
Local Open Scope Z_scope.

Lemma sender w md c how : BufferedOrigin.fixed_ready w md c how -> FixedSender.ready w md c how.
Proof.
  intro Ready. pose proof Ready as (_ & site & xs & P & Tie).
  pose proof P as (_ & Fixed & Label & _). destruct how as [|ys raw].
  - split; [|trivial]. unfold BufferedOrigin.source,BufferedOrigin.fixed_buffer,BufferEntry.buffer,PacketRoot.adapter.
    rewrite Label,String.eqb_refl,Fixed. exact Ready.
  - destruct Tie as [-> ->]. split; [now apply (BufferedOrigin.source_ok _ _ _ site)|exact Ready].
Qed.

Section Older.
Context (w : world) (md : Syntax.module) (c : function_call) (how : BufferedOrigin.binding)
  (u : machine) (K : tracked) (m : mem).
Let s := call_machine c.
Hypothesis Ready : BufferedOrigin.fixed_ready w md c how.
Hypothesis Roots : caller_roots w K s m.
Hypothesis Map : mapped u = mapped s.
Hypothesis Above : forall x, stack s <= x -> bytes u x = bytes s x.
Hypothesis Head : top_link s u = top s.
Hypothesis TLS : tls u = tls s.
Hypothesis Meta : metadata_kept w s u.
Hypothesis Change : private_change s s u.

Lemma survives : surviving s u.
Proof.
  intros p o Link. pose proof (proj1 (proj2 Roots) p o Link) as (_ & _ & _ & _ & _ & High & _).
  assert (Same : forall q, stack s <= q -> word_at u q = word_at s q).
  { intros q Q. apply read_at_agree. intros i I. apply Above. change (0 <= i < 8) in I. lia. }
  split; [apply Same; lia|]. split; [apply Same; lia|]. intros q Q. split.
  - apply Same. eapply storage_floor; [| |exact Q]; lia.
  - unfold accessible. now rewrite Map.
Qed.

Lemma lift p o : linked_frame s (saved_origin s) p o -> linked_frame u (saved_origin u) p o.
Proof.
  intro L. pose proof (ProviderFrames.visible _ _ survives Head p o L) as V.
  assert (T : top u = top_link s u) by (change (top_link u u = top_link s u); unfold top_link; now rewrite TLS).
  assert (NZ : top u <> 0) by (rewrite T,Head; clear V; induction L; assumption).
  unfold linked_frame,saved_origin. now rewrite (proj2 (Z.eqb_neq _ _) NZ),T.
Qed.

Lemma source b : traced_slot w s (saved_origin s) (addr b) \/ aux_target w s (saved_origin s) (addr b) ->
  addr b <> 0 -> traced_slot w u (saved_origin u) (addr b) \/ aux_target w u (saved_origin u) (addr b).
Proof.
  intros [Slot|Array] NZ.
  - refine (proj1 (frozen_source w s u K m (saved_origin u) (fun x => stack s <= x) b Roots Meta survives
      (fun x X => conj (Above x X) (f_equal (fun f => f x) Map)) lift _) NZ).
    destruct Slot as (p & o & L & _ & _ & i & I & _ & Eq). exists p,o. split; [exact L|]. exists i. left.
    split; [exact I|]. split; [|exact Eq]. intros x X.
    pose proof (proj1 (proj2 Roots) p o L) as (_ & _ & _ & _ & _ & High & _). unfold ordinary in I. lia.
  - destruct Array as (p & o & L & _ & _ & i & I & _ & A & j & J & Eq & _).
    assert (F : frozen (fun _ => False) s (addr b)).
    { exists p,o. split; [exact L|]. exists i. right. exact (conj I (conj A (ex_intro _ j (conj J Eq)))). }
    exact (proj1 (frozen_source w s u K m (saved_origin u) _ b Roots Meta survives
      (fun _ X => False_rect _ X) lift F) NZ).
Qed.

Lemma trace b : traced w K s (saved_origin s) m b ->
  (forall i obj, K i -> object_region i (m_regions m) = Some obj -> addr i <> 0) ->
  addr b <> 0 -> traced w K u (saved_origin u) m b.
Proof.
  intros Path Nonzero. induction Path as [b Slot|b Array|n g flag Cache Pub|b obj a d target Path IH B O Pos Cap T Live]; intro NZ.
  - destruct (source b (or_introl Slot) NZ); auto using direct, auxiliary.
  - destruct (source b (or_intror Array) NZ); auto using direct, auxiliary.
  - apply (registered _ _ _ _ _ n g flag Cache). destruct Pub as (M & N & X & Y).
    assert (Same : forall p, SelectRuntime.address g <= p -> p+8 <= SelectRuntime.address g+16 -> word_at u p = word_at s p).
    { intros p Lo Hi. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      pose proof (entry_cache _ _ _ (FixedSender.preservation _ _ _ _ (sender _ _ _ _ Ready)) n g flag Cache (p+i) ltac:(lia)) as Away.
      fold s in Away. apply Change. unfold reserved,cc,cc_at in *. lia. }
    unfold published,cache_pair,accessible. unfold accessible in M,N. rewrite Map,!Same by lia. auto.
  - eapply through_shadow; [exact (IH (Nonzero b obj B O))|exact B|exact O|exact Pos|exact Cap|exact T|exact Live].
Qed.

Theorem scan ro arrays : validated md -> heap_on K m ro arrays s ->
  limit s - stack_slack <= stack u <= stack s ->
  caller_roots w K u m /\ (forall x, outer_word u x -> reserved s x \/ outer_word s x).
Proof.
  intros Valid Heap Range.
  destruct (ProviderScan.copy w c s u K m (proj1 (initial_map _ _ _ _ Roots))
    (ProviderScan.original _ _ _ _ Roots) (initial_slots _ _ _ _ Roots) eq_refl Head Map Meta Above) as [_ Slots].
  assert (Rows : rows w md s u (top u)).
  { change (rows w md s u (top_link u u)). unfold top_link. rewrite TLS. fold (top_link s u). rewrite Head. constructor. }
  assert (Back : FixedSender.backed c u) by (intros x _; now rewrite Map).
  destruct (FixedScan.cross_scan w md c how u K m Valid (sender _ _ _ _ Ready) Back survives Meta Range TLS Rows Slots)
    as (Scan & Aux & Cover). split; [|exact Cover]. apply import_map. split; [exact Scan|]. split; [|exact Aux].
  assert (NZ : forall i obj, K i -> object_region i (m_regions m) = Some obj -> addr i <> 0).
  { intros i obj B O. pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap i obj B O)). lia. }
  destruct (proj1 (proj2 (proj2 Roots))) as (Auth & Marks & Paths). split; [exact Auth|]. split.
  - intros k i Held. destruct (special_headers _ _ _ _ _ Heap k i Held) as [[RangeH _] _].
    destruct (Marks k i Held) as [Slot|[Array|(b & obj & a & Path & B & O & Rest)]].
    + destruct (source i (or_introl Slot) ltac:(lia)); [now left|right; now left].
    + destruct (source i (or_intror Array) ltac:(lia)); [now left|right; now left].
    + right. right. exists b,obj,a. exact (conj (trace b Path NZ (NZ b obj B O)) (conj B (conj O Rest))).
  - intros b obj B O. exact (trace b (Paths b obj B O) NZ (NZ b obj B O)).
Qed.
End Older.
