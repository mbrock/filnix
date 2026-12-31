(** Reading a pointer argument may require two memory reads. The
    function can read the address from its copy of the arguments.
    The runtime supplies permission to read the bounds from a separate
    [[aux]] array when one exists. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Identity.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux Amd64NativeHeap
  Located SelectTerms SelectRep SelectFootprint SelectRuntime SelectRetained SelectScalar SelectShadow
  SelectVariadicStep SelectSnapshotWords SelectSnapshotKeep SelectSnapshotArgs.
Import ListNotations.
Local Open Scope Z_scope.

Definition reads c lo l v b n := forall i, (i < n)%nat ->
  let lf := lc_frame l in let p := b+8*Z.of_nat i in let a := Amd64Aux.aux_address (Amd64Machine.bytes v) b in
  let slot := a+8*Z.of_nat i in
  0 <= p < size_modulus S64 /\ accessible S64 p v = true /\
  read_at S64 (bytes v) p = read_at S64 (m_bytes (lc_mem l)) p /\
  snapshot_read (lf_fn lf) (lf_at lf) (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l) p 8 Read /\
  (a <> 0 -> 0 <= slot < size_modulus S64 /\ accessible S64 slot v = true /\
    forall u, bytes u = bytes v -> mapped u = mapped v -> FileCall.owned c (lc_mem l) u slot 8 Read).

Lemma access w md c lo l v K ro arrays m xs b label :
  let lf := lc_frame l in let f := lf_fn lf in let n := length (fn_params f) in
  retained_on w md c l v K ro arrays -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  (n <= length xs)%nat -> variadic_func f = true -> lf_at lf = Enter label None ->
  (xs <> [] -> lookup va_snapshot (view (lo_place lo f) (lf_store lf)) = Some (WPtr (mkPtr b (Ro (Memory.new_id m b))))) ->
  reads c lo l v b n.
Proof.
  intros lf f n Held Mem Fresh Root Len Var Entered Ptr i I frame p a slot.
  assert (Nonempty : xs <> []) by (intro E; rewrite E in Len; cbn in Len; lia).
  destruct (Root Nonempty) as [Member Flag]. pose proof (Fresh Nonempty) as Grant.
  pose proof (found m xs b Grant Nonempty) as Region. rewrite <- Mem in Region.
  pose proof (retained_heap _ _ _ _ _ _ _ _ Held) as Heap.
  pose proof (packet_root l v ro m xs b Mem Fresh K Member Flag Nonempty) as Authority.
  destruct (bounds m xs b Grant i ltac:(lia)) as (Low & High & Align & Pass). rewrite <- Mem in Pass.
  pose proof (headers_on _ _ _ _ _ Heap _ _ Member Region) as Header.
  pose proof (lower_range _ _ _ _ Header) as Base.
  cbv [addr new_id] in Header,Base.
  pose proof (read_at_range S64 (bytes (set_reg S64 RCX b v)) (b-16)) as End.
  rewrite (end_word _ _ _ _ Header) in End. cbv [new_id addr] in High,End. split; [unfold p; lia|].
  split; [exact (proj1 (retained_load _ _ _ _ _ _ _ _ _ _ _ S64 Heap Authority (Z.le_refl _) Pass))|].
  split.
  - apply read_at_agree. intros j J. change (0 <= j < 8) in J.
    apply (payload_on _ _ _ _ _ Heap _ _ Member Region). cbv [new_id addr p]; lia.
  - split.
    + unfold frame. fold lf. rewrite Entered,Mem. exact (prefix m xs b Grant f label _ i Var (Ptr Nonempty) (conj I Len)).
    + intro NZ. pose proof (proj2 (array_on _ _ _ _ _ Heap _ _ Member Region)) as Array.
      change (a = arrays (new_id m b)) in Array. unfold slot. rewrite Array in NZ |- *.
      pose proof (shadows_on _ _ _ _ _ Heap _ _ Member Region _ (conj Low (conj High Align))) as Slot.
      unfold shadow_on in Slot; cbn [addr new_id] in Slot, NZ |-* . rewrite (proj2 (Z.eqb_neq _ _) NZ) in Slot. cbn zeta in Slot.
      replace (8*Z.of_nat i) with (b+8*Z.of_nat i-b) by lia.
      destruct Slot as (Start & Stop & Map & _). split; [lia|]. split; [exact Map|].
      intros u B M. exact (shadow_owned _ _ _ _ _ _ _ _ (new_id m b) _ _ _ _ _ u Held Authority ltac:(now rewrite Flag) (Z.le_refl _) Pass NZ B M).
Qed.

(** Each stack write leaves the [[snapshot]] and its [[aux]] array
    untouched. The adapter can therefore read the remaining words
    with the same authority and obtain the same pointer bounds. *)
Lemma after_spill_by w md c lo l v K ro arrays m xs b label :
  let lf := lc_frame l in let f := lf_fn lf in let n := length (fn_params f) in
  preservation w md c -> retained_on w md c l v K ro arrays -> lc_mem l = promoted m xs b ->
  (xs <> [] -> fresh m (packet_request xs) b) -> (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) ->
  (n <= length xs)%nat -> variadic_func f = true -> lf_at lf = Enter label None ->
  (xs <> [] -> lookup va_snapshot (view (lo_place lo f) (lf_store lf)) = Some (WPtr (mkPtr b (Ro (Memory.new_id m b))))) ->
  forall u, mapped u = mapped v -> private_change (call_machine c) v u ->
    reads c lo l u b n /\ ((0 < n)%nat -> Amd64Aux.aux_address (Amd64Machine.bytes u) b = Amd64Aux.aux_address (Amd64Machine.bytes v) b) /\
    forall op z, fetch v b (lc_mem l) n op z -> fetch u b (lc_mem l) n op z.
Proof.
  intros lf f n Ready Held Mem Fresh Root Len Var At Ptr u Map Change.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Ready Held Map Change) as New.
  split; [exact (access _ _ _ lo _ _ _ _ _ _ _ _ _ New Mem Fresh Root Len Var At Ptr)|].
  assert (Array : forall t, retained_on w md c l t K ro arrays -> (0 < n)%nat -> Amd64Aux.aux_address (Amd64Machine.bytes t) b = arrays (Memory.new_id m b)).
  { intros t State Pos. assert (Ne : xs <> []) by (intros E; rewrite E in Len; cbn in Len; lia).
    pose proof (found m xs b (Fresh Ne) Ne) as Region. rewrite <- Mem in Region.
    exact (proj2 (array_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ (proj1 (Root Ne)) Region)). }
  split; [intros Pos; now rewrite (Array u New Pos),(Array v Held Pos)|].
  intros op z Word. destruct Word as [i k I Kind|i I|]; [now constructor| |constructor].
  replace (lower v b i) with (lower u b i); [now constructor|].
  unfold lower. rewrite (Array u New ltac:(lia)),(Array v Held ltac:(lia)).
  destruct (Z.eqb_spec (arrays (Memory.new_id m b)) 0) as [|NZ]; [reflexivity|].
  assert (Ne : xs <> []) by (intros E; rewrite E in Len; cbn in Len; lia).
  pose proof (found m xs b (Fresh Ne) Ne) as Region. rewrite <- Mem in Region.
  destruct (bounds m xs b (Fresh Ne) i ltac:(lia)) as (Low & High & _).
  apply read_at_agree. intros j J. change (0 <= j < 8) in J. eapply proj1. apply Change.
  intro Inside. assert (R : reserved (call_machine c) (arrays (Memory.new_id m b) + 8*Z.of_nat i+j)) by
    (unfold reserved,cc,cc_at in *; lia).
  apply (proj2 (protected_at _ _ _ _ _ _ _ _ Held _ (protect_reserved _ _ _ _ _ _ _ R) _ _ (proj1 (Root Ne)) Region)).
  unfold SelectHeap.in_array. split; [exact NZ|cbn [addr new_id]; lia].
Qed.

Definition after_spill w md c lo l v K ro arrays m xs b label (ready : ready w md c) :=
  after_spill_by w md c lo l v K ro arrays m xs b label (fixed_preservation w md c ready).
