(** The private entry inherits the caller's registered [[root]] slots.
    Neither a stack argument nor a saved register changes the index
    that the collector uses to find one of those slots. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Gimso SelectTerms
  SelectRep SelectHeap SelectFootprint SelectRuntime SelectRetained SelectMapKeep.
From Backend Require BufferBody BufferEntry FixedOlder SelectCollect.
Local Open Scope Z_scope.

Lemma numbers w md c u : let s := call_machine c in let D := registered_frame w in
  preservation w md c -> surviving s u -> metadata_kept w s u ->
  frame_unchanged D s u -> (forall p o, linked_frame s (saved_origin s) p o -> linked_frame u (saved_origin u) p o) ->
  numbered_roots D w u.
Proof.
  intros s D Stable Old Meta Keep Lift p cap Root.
  destruct (entry_slots _ _ _ Stable p cap Root) as (Span & M & Index).
  fold s in M,Index. split; [exact Span|]. split.
  - apply all_mapped_spec. intros i I. rewrite (proj2 (Keep _ (Span (p+i) ltac:(cbn in I; lia)))).
    exact (proj1 (all_mapped_spec _ _ _) M i I).
  - assert (Eq : word_at u p = word_at s p).
    { apply read_at_agree. intros i I. apply Keep,Span. cbn in I. lia. }
    rewrite Eq. intro NZ. destruct (Index NZ) as [(a & o & i & L & List & I & P)|(a & o & i & j & L & List & I & A & J & P)].
    + left. exists a,o,i. split; [exact (Lift _ _ L)|].
      destruct (counts_kept _ _ _ _ Meta List) as (E & _ & C). rewrite E.
      split; [exact List|]. split; [|exact P]. unfold ordinary.
      rewrite (proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))). exact I.
    + right. exists a,o,i,j. split; [exact (Lift _ _ L)|].
      destruct (SelectCollect.numbered_array_by w md c u a o i j Stable Old Meta L List I A J)
        as (New & Slot & _ & Same & Range). split; [exact New|]. split; [exact Slot|].
      rewrite Same. exact (conj A (conj Range P)).
Qed.

Theorem carry w md c b K ro : let s := call_machine c in let u := call_machine b in
  let m := call_memory c in let D := registered_frame w in
  preservation w md c -> caller_roots w K s m -> BufferBody.registration D w c K ro ->
  call_memory b = m -> (forall x, lent b x -> BufferEntry.loan c x) ->
  mapped u = mapped s -> (forall x, stack s <= x -> bytes u x = bytes s x) ->
  top_link s u = top s -> tls u = tls s -> metadata_kept w s u -> private_change s s u ->
  protected_apart w s K m (arrays_of s) s -> heap_on K m ro (arrays_of s) u ->
  registration D w b K ro.
Proof.
  intros s u m D Stable Roots (Space & _ & Sep & Typed & Pins & HPins & Hidden & Active)
    Mem Loan Map Above Head TLS Meta Change Apart Heap.
  pose proof (FixedOlder.survives w c u K m Roots Map Above) as Old.
  pose proof (FixedOlder.lift w c u K m Roots Map Above Head TLS) as Lift.
  assert (Keep : frame_unchanged D s u).
  { intros x X. apply Change. pose proof (entry_private _ _ _ Stable x X) as Away. fold s in Away.
    unfold reserved,cc,cc_at in *. lia. }
  unfold registration. cbn zeta. rewrite Mem. fold u. split.
  - intros x X. destruct (Space x X) as [Out Cache]. split; [intro L; exact (Out (Loan _ L))|exact Cache].
  - split; [exact (numbers w md c u Stable Old Meta Keep Lift)|]. split.
    + intros x X. split; [exact (proj1 (Sep x X))|].
      intros i obj B O. destruct (proj2 (Sep x X) i obj B O) as (Payload & Array & Boxes).
      unfold in_array,box_at,arrays_of. rewrite (proj2 (array_on _ _ _ _ _ Heap i obj B O)).
      split; [exact Payload|]. split; [exact Array|]. intros a q Box. apply Boxes with a.
      eapply same_box; [reflexivity| |exact Box]. intros r R y Y. exact (private_shadow _ _ _ _ _ _ _ Apart Change i r B R y (or_introl Y)).
    + split.
      * intros p cap Root. assert (Eq : word_at u p = word_at s p).
        { apply read_at_agree. intros i I. apply Keep. apply (proj1 (entry_slots _ _ _ Stable p cap Root)). cbn in I. lia. }
        rewrite Eq. eapply home_change; [exact (Typed p cap Root)|reflexivity|auto|auto|auto|exact Meta].
      * split.
        -- intros i Pin. destruct (Pins i Pin) as [F P]. split; [|exact P].
           exact (proj2 (frozen_trace w s u K m K m _ _ i Roots Meta Old Keep Lift F) eq_refl).
        -- split; [|exact (conj Hidden Active)]. intros k i Pin. destruct (HPins k i Pin) as [F P]. split; [|exact P].
           exact (proj2 (frozen_source w s u K m _ _ i Roots Meta Old Keep Lift F) eq_refl).
Qed.
