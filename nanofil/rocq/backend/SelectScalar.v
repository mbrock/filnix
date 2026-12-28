(** A checked scalar access can use a smaller heap than the one the
    IR records. The [[capability]] that the instruction reads keeps
    its object in the machine heap. If the collector instead redirected
    a freed pointer, the empty replacement must fail the same check. *)

From Stdlib Require Import ZArith Bool Lia List.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64NativeHeap Amd64Procedure SelectHeap SelectFootprint
  Located SelectRep SelectTerms SelectRetained.
Local Open Scope Z_scope.

(** The frame supplies the physical [[lower]]. The retained roots tell
    us which object it names and whether that object is read-only. *)
Lemma retained_operand K m ro st h lw cap :
  lowers K m ro st -> st h = CCap cap -> encodes (st h) lw ->
  native_root m ro lw cap /\ (cap = CNone \/ K lw).
Proof.
  intros Roots Cell Bits. rewrite Cell in Bits. destruct (Roots _ _ Cell) as [Need Origin].
  pose proof (encoded_root _ _ _ _ Bits Origin) as Root. split; [exact Root|].
  destruct Root as [|b obj Found]; [now left|]. right.
  unfold object_cap in Need. destruct (ro b); now destruct Need as [? [_ ?]].
Qed.

(** The null test precedes both header reads. For a nonzero lower,
    the current heap must still contain the header, even after free. *)
Lemma header_owned w md c l v K ro arrays lw cap u a n :
  retained_on w md c l v K ro arrays -> native_root (lc_mem l) ro lw cap ->
  (cap = CNone \/ K lw) -> lw <> 0 -> bytes u = bytes v -> mapped u = mapped v ->
  lw - 16 <= a -> a+n <= lw -> FileCall.owned c (lc_mem l) u a n Read.
Proof.
  intros H [|b obj Found] Live NZ B M Lo Hi; [contradiction|].
  destruct Live as [Bad|Live]; [destruct (ro b); discriminate|].
  right. right. right. exists b,obj. split; [exact Found|]. split; [|left; auto].
  exists K,ro,arrays. split; [|exact Live]. apply (objects_at _ _ _ _ _ _ _ _ H u M).
  intros x _. now rewrite B,M.
Qed.

(** A positive span cannot fit in an empty object. Thus a successful
    check identifies an original object whose bytes the heap still owns. *)
Lemma retained_range K m ro arrays v lw c a n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m a c n r al = Some ok ->
  exists obj, K lw /\ object_region lw (m_regions m) = Some obj /\
    lw <= a /\ a+n <= r_end obj /\ c = object_cap lw (ro lw).
Proof.
  intros _ [[Root Live]|(b & obj & Found & _ & End & -> & _)] Positive Pass.
  - destruct Root as [|b obj Found]; [discriminate|]. exists obj.
    split; [destruct Live as [E|L]; [destruct (ro b); discriminate|exact L]|].
    destruct (access_bounds _ _ _ _ _ _ _ _ Found Pass). auto.
  - rewrite (empty_access _ _ _ _ _ _ _ _ Found End Positive) in Pass. discriminate.
Qed.

(** The check can cover more bytes than the load. Only the bytes
    the processor reads have to contribute to the result. *)
Lemma retained_load K m ro arrays v lw c a n r al z :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  Z.of_nat (size_bytes z) <= n -> access_res m a c n r al = Some ok ->
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Size Pass. assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (obj & Live & Found & Lo & Hi & _).
  split.
  - apply all_mapped_spec. intros i R. apply (mapped_on _ _ _ _ _ H _ _ Live Found). lia.
  - pose proof (payload_on _ _ _ _ _ H _ _ Live Found) as Data.
    transitivity (read_at z (m_bytes m) a).
    + apply read_at_agree. intros i R. apply Data. lia.
    + apply read_at_load_bytes. intros i R. apply Data. lia.
Qed.

(** The processor reads only the first bytes of the checked span.
    A [[flight]] can change the address, so we use the original
    pointer for authority and the computed address for the bounds. *)
Lemma payload_read K m ro arrays v lw cap a n r al z e uses q raw :
  heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  In q uses -> lookup q e = Some (WPtr (mkPtr raw cap)) ->
  Z.of_nat (size_bytes z) <= n -> access_res m a cap n r al = Some ok ->
  access_through e m uses a (Z.of_nat (size_bytes z)) Read /\
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Use Value Size Pass. split.
  2: exact (retained_load _ _ _ _ _ _ _ _ _ _ _ _ H Root Size Pass).
  exists q,raw,cap. split; [exact Use|]. split; [exact Value|].
  assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (obj & _ & Found & Lo & Hi & ->).
  assert (Bound : a + Z.of_nat (size_bytes z) <= r_end obj) by lia.
  unfold access_res, object_cap. destruct (ro lw); cbn [cap_access_res]; rewrite Found,
    (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le _ _) Bound);
    unfold readonly_access_res, aligned_res; now rewrite Z.mod_1_r.
Qed.

(** Loading the address and lower changes scratch registers but leaves
    the header intact. A null lower branches before any header read. *)
Theorem retained_check K m ro arrays v lw c cx u n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> let k := mkKind n (rights_write r) al in
  exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (access_check cx k) u (check_fail_label cx k) pass.
Proof.
  intros H [[Root Live]|(b & obj & Found & _ & End & -> & Cases)] B M L N k.
  - destruct Root as [|b obj Found].
    + exists false. split; [reflexivity|now apply null_check_fails].
    + apply (access_check_correct cx u m b obj (ro b) n r al); try assumption.
      apply (header_reloaded _ _ _ _ _ B M L). apply (headers_on _ _ _ _ _ H b obj); [|exact Found].
      destruct Live as [E|T]; [destruct (ro b); discriminate|exact T].
  - exists false. rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 N))).
    split; [reflexivity|]. destruct Cases as [[-> Header]|[_ [Header _]]].
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) End N).
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) eq_refl N).
Qed.

(** The reporter receives the address and the lower in different
    registers from the check. Replaying the check on these words
    must recover the same trap reason that the IR reported. *)
Lemma reported_failure w md c l v K ro arrays lw cap a n r al why u :
  retained_on w md c l v K ro arrays -> native_root (lc_mem l) ro lw cap ->
  (cap = CNone \/ K lw) -> supported_check n al ->
  access_res (lc_mem l) a cap n r al = Some (RTrap why) ->
  mapped u = mapped v -> private_change (call_machine c) v u ->
  get_reg S64 RDI u = a -> get_reg S64 RSI u = lw ->
  FileCall.result c AccessFailure u (Semantics.Trap why) (lc_mem l).
Proof.
  intros H Root Live Check Trap Map Private Address Lower.
  exists K,ro,arrays. split; [exact (objects_at _ _ _ _ _ _ _ _ H u Map Private)|].
  exists cap,n,r,al. rewrite Address,Lower. split; [left; auto|auto].
Qed.
