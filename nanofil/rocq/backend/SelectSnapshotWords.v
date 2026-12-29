(** A [[snapshot]] stores eight bytes for each argument. The adapter
    can read only the fixed prefix through the hidden read-only pointer.
    We recover the payload and capability of each word in that prefix. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Identity Coverage.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64NativeHeap
  Located SelectTerms SelectFootprint SelectRep SelectVariadicStep.
Import ListNotations.
Local Open Scope Z_scope.

Lemma earlier xs a m p : p < a ->
  m_bytes (snapshot_values xs a m) p = m_bytes m p /\ aux_at (snapshot_values xs a m) p = aux_at m p.
Proof.
  revert a m. induction xs as [|x xs IH]; intros a m Low; [now split|].
  destruct x; cbn [snapshot_values]; match goal with |- context [snapshot_values xs _ ?t] =>
    destruct (IH (a+8) t ltac:(lia)) as [Data Cap] end.
  all: rewrite Data,Cap; unfold aux_at; cbn [store_aux store_bytes m_bytes m_aux];
    rewrite ?(proj2 (Z.leb_gt a p) Low),?(proj2 (Z.eqb_neq p a) ltac:(lia)); now split.
Qed.

Definition stored m p x := match x with
  | WInt z => read_at S64 (m_bytes m) p = wrap S64 z
  | WPtr q => read_at S64 (m_bytes m) p = wrap S64 (ptr_addr q) /\ aux_at m p = ptr_cap q
  | _ => False end.

Lemma stored_word xs i x a m : nth_error xs i = Some x -> snapshot_word x = true ->
  stored (snapshot_values xs a m) (a+8*Z.of_nat i) x.
Proof.
  revert i a m. induction xs as [|y xs IH]; intros [|i] a m At Good; try discriminate.
  - injection At as ->. rewrite Z.mul_0_r,Z.add_0_r.
    assert (Read : forall t, read_at S64 (m_bytes (snapshot_values xs (a+8) t)) a = read_at S64 (m_bytes t) a).
    { intro t. apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply earlier; lia. }
    destruct x; try discriminate; cbn [snapshot_values stored].
    + rewrite Read. apply read_write_at_same.
    + split; [rewrite Read; apply read_write_at_same|].
      rewrite (proj2 (earlier xs (a+8) _ a ltac:(lia))). unfold aux_at. cbn [store_aux m_aux]. now rewrite Z.eqb_refl.
  - rewrite Nat2Z.inj_succ. replace (a+8*Z.succ (Z.of_nat i)) with (a+8+8*Z.of_nat i) by lia.
    destruct y; cbn [snapshot_values]; now apply IH.
Qed.

Section Packet.
Context (m : mem) (xs : list word) (b : Z).
Let q := packet_request xs.
Let next := promoted m xs b.
Let obj := mkRegion (new_id m b) (b + req_extent q) Heap Live.
Hypothesis Grant : fresh m q b.

Lemma found : xs <> [] -> object_region (new_id m b) (m_regions next) = Some obj.
Proof.
  intro Nonempty. unfold next,promoted. destruct xs; [contradiction|].
  rewrite snapshot_values_regions. cbn [allocated m_regions object_region r_id]. now rewrite oid_eqb_refl.
Qed.

Lemma bounds i : (i < length xs)%nat -> let p := b+8*Z.of_nat i in
  b <= p /\ p+8 <= r_end obj /\ p mod 8 = 0 /\ access_res next p (Ro (Memory.new_id m b)) 8 Read 8 = Some ok.
Proof.
  intros I p. pose proof Grant as (_ & Align & _).
  change (b mod 16 = 0) in Align. apply Z.mod_divide in Align as [k Eq]; [|lia].
  assert (Aligned : p mod 8 = 0) by (apply Z.mod_divide; [lia|exists (2*k+Z.of_nat i); unfold p; lia]).
  assert (End : p+8 <= r_end obj).
  { change (b+8*Z.of_nat i+8 <= b+(8*Z.of_nat (length xs)+15)/16*16).
    pose proof (Z.div_mod (8*Z.of_nat (length xs)+15) 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound (8*Z.of_nat (length xs)+15) 16 ltac:(lia)). lia. }
  split; [lia|]. split; [exact End|]. split; [exact Aligned|]. unfold access_res. cbn [cap_access_res].
  rewrite found by (intro E; rewrite E in I; cbn in I; lia).
  cbn [addr new_id]. rewrite (proj2 (Z.leb_le b p) ltac:(lia)),(proj2 (Z.leb_le _ _) End). cbn [andb readonly_access_res aligned_res].
  unfold aligned_res. now rewrite Aligned.
Qed.

Lemma prefix f label e i : variadic_func f = true -> lookup va_snapshot e = Some (WPtr (mkPtr b (Ro (Memory.new_id m b)))) ->
  (i < length (fn_params f) <= length xs)%nat ->
  snapshot_read f (Enter label None) e next (b+8*Z.of_nat i) 8 Read.
Proof.
  intros Var Word Index. destruct (bounds i ltac:(lia)) as (Low & High & Align & Pass).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Var|]. exists label,(new_id m b),i.
  split; [reflexivity|]. split; [exact Word|]. split; [lia|]. split; [reflexivity|]. split; [exact Align|].
  split; [lia|]. split.
  - exact (cap_access_align_one _ _ _ _ _ _ Pass).
  - exists (new_id m b),obj. split; [now right|]. split; [apply found; intro E; rewrite E in Index; cbn in Index; lia|reflexivity].
Qed.
End Packet.
