(** A function can trigger garbage collection while its caller waits
    for it to return. We show that the collector can still find the
    caller's pointers after the machine enters another file. *)
From Backend Require BufferedAccess BufferedBase BufferedPins BufferedOrigin BufferBody PacketTransfer SelectCold
  SelectInv SelectFramedSafety PacketRoot SelectMapKeep SelectAuxKeep.
From Backend Require Import SelectFootprint.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Single.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome Located LocatedAllocation LocatedNeed
  Gimso SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver SelectCollect SelectFramed.
From Backend Require Import SelectMapOrigin SelectAuxLayout SelectAuxIndex.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectProjection.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Located LocatedAllocation Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectInv SelectProjection.
Local Open Scope Z_scope.
From Backend Require Import SelectStubRoots SelectImport SelectFramedSafety.
Lemma numbered_array w md c v a o i j : let s := call_machine c in
  BufferedAccess.ready w md c -> surviving s v -> metadata_kept w s v ->
  linked_frame s (saved_origin s) a o -> listed w o (word_at s o) ->
  aux_index s (word_at s o) i -> word_at s (a+16+8*i) <> 0 ->
  0 <= j < word_at s (word_at s (a+16+8*i)) ->
  listed w o (word_at v o) /\ aux_index v (word_at v o) i /\
  valid_aux v 0 a (word_at v o) (a+16+8*i) /\
  word_at v (a+16+8*i) = word_at s (a+16+8*i) /\
  0 <= j < word_at v (word_at s (a+16+8*i)).
Proof.
  intros s Ready Old Meta Link List I NZ J.
  destruct (BufferedAccess.callers _ _ _ Ready) as (k & _ & _ & _ & Rows & _).
  pose proof (proj1 (proj2 (Rows _ _ Link) i I)) as Valid. fold s in Valid.
  assert (Keep : forall q, aux_locations s (a+16+8*i) q -> same_word s v q).
  { intros q Q. apply (proj2 (proj2 (Old _ _ Link))). exists i. auto. }
  destruct (SelectMapKeep.counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  rewrite Eq. split; [exact List|]. split.
  - unfold aux_index. now rewrite (proj1 (Counts 16 ltac:(auto))),
      (proj1 (Counts 36 ltac:(auto))), (proj1 (Counts 40 ltac:(auto))).
  - split.
    + refine (proj1 (SelectAuxKeep.array_kept s v 0 a (word_at s o) _
        (proj1 (Counts 16 ltac:(auto))) _ Keep)).
      destruct Valid as [Read [Zero|[_ [Size Rest]]]]; [contradiction|].
      split; [exact Read|]. right. split; [left; exact (proj1 Size)|auto].
    + split; [exact (proj1 (Keep _ (or_introl eq_refl)))|].
      now rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))).
Qed.
Lemma suspend_numbered md cs ls parent c D w K m ro arrays chain_tail (loan : Z -> Prop) :
  let s := call_machine parent in let v := call_machine c in
  BufferedAccess.ready w md parent -> numbered_roots D w s -> holds D w parent m v K ro arrays -> metadata_kept w s v ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) chain_tail ->
  registered w v ls (local_projection md cs ls (call_memory c) s v) ->
  (forall p cap, SelectRuntime.roots (local_projection md cs ls (call_memory c) s v) p cap -> forall x, p <= x < p+8 -> ~ loan x) ->
  numbered_roots (snapshot md cs ls parent c D loan K) w v.
Proof.
  intros s v Ready Old [Same _ _ Links] Meta NZ Tail New Away p cap [Older|Fresh].
  - destruct (Old _ _ Older) as (Span & Access & Find).
    split; [intros x X; left; now apply Span|]. split.
    + apply all_mapped_spec. intros i I.
      rewrite (proj2 (Same _ (Span (p+i) ltac:(change (0 <= i < 8) in I; lia)))).
      exact (proj1 (all_mapped_spec _ _ _) Access i I).
    + assert (Eq : word_at v p = word_at s p).
      { apply read_at_agree. intros i I. apply Same,Span. change (0 <= i < 8) in I. lia. }
      rewrite Eq. intro Nonzero. destruct (Find Nonzero) as
        [(a & o & i & Link & Listed & Ord & At)|(a & o & i & j & Link & Listed & I & Nonnull & J & At)].
      2: { right. destruct (numbered_array w md parent v a o i j Ready Links Meta Link Listed I Nonnull J)
             as (List & Idx & _ & SameSlot & Range).
           exists a,o,i,j. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
           split; [exact List|]. split; [exact Idx|]. cbn zeta. rewrite SameSlot. auto. }
      left.
      destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed Ord) as [Info Now].
      exists a,o,i. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
      split; [now rewrite Info|auto].
  - destruct (New _ _ Fresh) as (Span & Access & a & o & i & InList & Link & Nonzero & Listed & Index).
    split.
    + intros x X. right. split; [replace x with (p+(x-p)) by lia; apply Span; lia|exact (Away _ _ Fresh x X)].
    + split; [exact Access|]. intro. destruct Index as [Ord|[I [NZ' (j & J & At)]]].
      * left. exists a,o,i. auto.
      * right. exists a,o,i,j. auto 6.
Qed.
(** The caller's entry bounds the words that older frames kept private.
    A packet crossing supplies this interval before the body starts. *)
Definition bounded w c := let base := call_machine c in
  exists thread, stack base <= stack thread /\ forall x, private (registered_frame w) x -> stack base + 8 <= x < stack thread + 8.

Lemma bounded_entry w md c : BufferedBase.ready w md c -> bounded w c.
Proof.
  intro Ready. destruct (BufferedBase.cases _ _ _ Ready) as [G|(how & _ & site & xs & (_ & _ & _ & _ & _ & _ & _ & _ & (thread & Upper & Bound) & _) & _)].
  - destruct (PacketRoot.Generic.registered_confined _ _ _ G) as (thread & Upper & Bound). exists thread. split; [exact Upper|intros x X; exact (proj1 (Bound x X))].
  - unfold BufferedOrigin.lender in Bound. rewrite (proj1 Ready) in Bound. exists thread. split; [exact Upper|intros x X; exact (proj1 (Bound x X))].
Qed.

Lemma register_access w md c b inner l cs entry link ls K ro arrays (loan : Z -> Prop) :
  let base := call_machine c in let child := call_machine inner in
  let D := snapshot md cs (link::ls) c inner (registered_frame w) loan K in
  BufferedAccess.setup w md c b -> bounded w c -> retained_on w md c l child K ro arrays ->
  chain md (call_machine b) cs entry child (link::ls) -> top_link base child = top_link entry entry ->
  Forall2 (waiting w md K (lc_mem l) ro child) cs (link::ls) ->
  call_memory inner = lc_mem l -> local_rows md cs (link::ls) (lc_mem l) K base entry ->
  registered w child (link::ls) (local_projection md cs (link::ls) (lc_mem l) base child) ->
  limit base - stack_slack <= stack child <= stack entry -> tls child = tls base ->
  (forall x, loan x -> x < stack entry + 8 \/ lent (PacketTransfer.physical c) x) ->
  (forall x, stack entry + 8 <= x < stack base + 8 -> ~ loan x) ->
  (exists thread, forall x, private D x -> stack child+8 <= x < stack thread+8 /\ ~ loan x) /\ numbered_roots D w child /\
  (forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) ->
    x < address g \/ address g+16 <= x) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live).
Proof.
  intros base child D Start Conf Heap Chain Top All Mem [Rows Bounds] New Range TLS Loan Away.
  rewrite <- Mem in New,Bounds.
  pose proof (BufferedAccess.public _ _ _ _ Start) as Ready. pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Start)) as Less. fold base in Less.
  destruct (BufferedAccess.private_root _ _ _ _ Start) as (_ & _ & Thread0 & _ & Head0 & _).
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (entry_slots _ _ _ Preserve) as Numbers.
  destruct Conf as (thread & Upper & Bound). fold base in Bound.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold base in Upper.
  split.
  { exists thread. intros x [Older|[Fresh Skip]].
    - pose proof (Bound _ Older) as Span. pose proof (BufferedPins.away_access _ _ _ Ready x Older) as Skip. fold base in Span. split; [fold child; lia|].
      intro Lent. destruct (Loan x Lent) as [Low|Thread]; [lia|now apply Skip].
    - change (stack child+8 <= x < stack base+8) in Fresh. split; [fold child; lia|exact Skip]. }
  split.
  - pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Top in Prefix.
    replace (top_link (call_machine b) (call_machine b)) with (top base) in Prefix by (unfold top_link,base in *; rewrite Thread0; now symmetry).
    replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
    destruct Prefix as [Eq [NZ Tail]]. change (top child = link) in Eq. subst link.
    refine (suspend_numbered md cs _ c inner _ w K _ ro arrays ls loan Ready Numbers
      (outside_at _ _ _ _ _ _ _ _ Heap) (metadata_at _ _ _ _ _ _ _ _ Heap) NZ Tail New _).
    intros p cap [Fresh|Fresh] x X; apply Away.
    + pose proof (proj1 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All p cap Fresh)) as Slot. lia.
    + specialize (Bounds _ _ Fresh). lia.
  - split.
    2: { split; intros id [B|Fresh].
         - exact (rows_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap) id B).
         - exact (proj1 (Rows id Fresh)).
         - exact (hidden_at _ _ _ _ _ _ _ _ Heap id B).
         - exact (proj2 (Rows id Fresh)). }
    assert (old_cache : forall x, private (registered_frame w) x -> forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g + 16 <= x).
    { destruct Ready as (_ & _ & _ & _ & [G|[_ Body]]).
      - destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & k & flags & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Old & _)). intros x X. exact (proj2 (Old x X)).
      - destruct (BufferBody.roots _ _ _ Body) as (J & flags & Old & _). intros x X. exact (proj2 (Old x X)). }
    intros x [Older|[Fresh _]]; [exact (old_cache x Older)|].
    change (stack child+8 <= x < stack base+8) in Fresh. intros n g flag Row.
    destruct (Z_lt_ge_dec x (address g)); [now left|]. destruct (Z_lt_ge_dec x (address g+16)); [|right; lia].
    exfalso. apply (entry_cache _ _ _ Preserve n g flag Row x ltac:(lia)). left. fold base. lia.
Qed.

Definition register_call w md c b inner l cs entry link ls K ro arrays loan setup :=
  register_access w md c b inner l cs entry link ls K ro arrays loan (BufferedAccess.prepared _ _ _ _ setup)
    (bounded_entry _ _ _ (BufferedBase.public _ _ _ _ setup)).
