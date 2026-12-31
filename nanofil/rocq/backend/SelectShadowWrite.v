(** A pointer store changes one word in the object's shadow array.
    The processor uses the same offset for that word and the address
    in the object. Two aligned addresses cannot overlap, even if the
    array itself starts at an unaligned address. *)

From Stdlib Require Import ZArith Lia Bool.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux
  Amd64Published Amd64NativeHeap SelectHeap SelectFootprint SelectRuntime SelectStoreHeap.
Local Open Scope Z_scope.

Section Write.
Context (K : SelectFootprint.tracked) (m : mem) (ro : oid -> bool) (arrays : oid -> Z) (v t : machine)
  (base : oid) (obj : region) (a lw addr : Z).
Hypothesis Heap : heap_on K m ro arrays v.
Hypothesis Keep : K base.
Hypothesis Found : object_region base (m_regions m) = Some obj.
Hypothesis Pos : pointer_position (Values.addr base) obj a.
Hypothesis NZ : arrays base <> 0.
Let slot := arrays base + (a-Values.addr base).
Hypothesis Store : forall x, bytes t x = write_at S64 (write_at S64 (bytes v) slot lw) a addr x.

Lemma slot_inside x : slot <= x < slot+8 -> in_array arrays base obj x.
Proof. unfold slot,in_array,pointer_position in *. lia. Qed.

Lemma shadow_written b r p : K b -> object_region b (m_regions m) = Some r ->
  pointer_position (Values.addr b) r p -> arrays b <> 0 ->
  read_at S64 (bytes t) (arrays b + (p-Values.addr b)) =
    if p =? a then wrap S64 lw else read_at S64 (bytes v) (arrays b + (p-Values.addr b)).
Proof.
  intros B R P Array. unfold pointer_position in Pos,P.
  assert (Data : read_at S64 (bytes t) (arrays b + (p-Values.addr b)) =
      read_at S64 (write_at S64 (bytes v) slot lw) (arrays b + (p-Values.addr b))).
  { apply read_at_agree. intros i Bound. change (0 <= i < 8) in Bound. rewrite Store. apply write_bytes_outside.
    change (arrays b + (p-Values.addr b) + i < a \/ a+8 <= arrays b + (p-Values.addr b) + i).
    pose proof (space_on _ _ _ _ _ Heap b r B R (arrays b + (p-Values.addr b) + i)
      ltac:(unfold in_array; lia) base obj Keep Found). lia. }
  rewrite Data. destruct (oid_eqb b base) eqn:Diff; [apply oid_eqb_eq in Diff; subst b|apply oid_eqb_neq in Diff].
  - destruct (Z.eqb_spec p a) as [->|Ne]; [apply read_write_at_same|].
    apply read_write_at_apart. unfold slot. cbn. pose proof (Z.div_mod a 8 ltac:(lia)).
    pose proof (Z.div_mod p 8 ltac:(lia)). lia.
  - pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ B Keep R Found Diff).
    destruct (Z.eqb_spec p a); [lia|]. apply read_at_agree. intros i Bound. change (0 <= i < 8) in Bound.
    apply write_bytes_outside. pose proof (proj2 (space_on _ _ _ _ _ Heap b r B R (arrays b + (p-Values.addr b) + i)
      ltac:(unfold in_array; lia) base obj Keep Found) Diff) as Apart.
    destruct (Z_lt_ge_dec (arrays b + (p-Values.addr b) + i) slot); [now left|]. right.
    change (slot+8 <= arrays b + (p-Values.addr b) + i). destruct (Z_le_gt_dec (slot+8) (arrays b + (p-Values.addr b) + i)); [assumption|].
    exfalso. apply Apart,slot_inside. lia.
Qed.

Lemma outside_pair x : (x < a \/ a+8 <= x) -> ~ in_array arrays base obj x -> bytes t x = bytes v x.
Proof.
  intros Out Away. rewrite Store. unfold write_at. rewrite !write_bytes_outside; try reflexivity; try exact Out.
  change (x < slot \/ slot+8 <= x). destruct (Z_lt_ge_dec x slot); [now left|]. right.
  destruct (Z_le_gt_dec (slot+8) x); [assumption|]. exfalso. apply Away,slot_inside. lia.
Qed.

(** The new direct lower cannot name a box. Every box that remains
    belongs to a slot that the store did not touch. *)
Lemma box_before cap : wrap S64 lw = lw -> lw mod 2 = 0 -> forall b p q, K b ->
  box_at (store_aux (store_bytes m a 8 addr) a cap) arrays t b p q -> box_at m arrays v b p q.
Proof.
  intros Wrap Even b p q B (r & R & P & Array & Align & Tag).
  rewrite (shadow_written _ _ _ B R P Array) in Tag. destruct (p =? a) in Tag.
  - rewrite Wrap in Tag. pose proof (Z.div_mod q 16 ltac:(lia)). pose proof (Z.div_mod lw 2 ltac:(lia)). lia.
  - exists r. auto 6.
Qed.

Lemma pair_words b r p : K b -> object_region b (m_regions m) = Some r ->
  pointer_position (Values.addr b) r p -> arrays b <> 0 ->
  let tag := read_at S64 (bytes v) (arrays b + (p-Values.addr b)) in
  resolved t tag = resolved v tag /\
  ((tag mod 2 =? 0) = false -> read_at S64 (bytes t) (tag-1) = read_at S64 (bytes v) (tag-1)).
Proof.
  intros B R P Array tag. unfold resolved. destruct (tag mod 2 =? 0) eqn:E; [easy|].
  pose proof (shadows_on _ _ _ _ _ Heap b r B R p P) as S. unfold shadow_on in S.
  rewrite (proj2 (Z.eqb_neq _ _) Array) in S. destruct S as (_ & _ & _ & Pair & _).
  unfold pair_entry in Pair. fold tag in Pair. rewrite E in Pair. destruct Pair as (_ & Align & _).
  assert (Box : box_at m arrays v b p (tag-1)).
  { exists r. split; [exact R|]. split; [exact P|]. split; [exact Array|]. split; [exact Align|unfold tag; lia]. }
  pose proof (proj1 (boxes_on _ _ _ _ _ Heap b p _ B Box) base obj) as Sep.
  split; [|intros _]; apply read_at_agree; intros i I; change (0 <= i < 8) in I;
    match goal with |- bytes t ?x = _ => destruct (Sep x Keep Found ltac:(lia)) as [Away Out] end;
    apply outside_pair; [unfold pointer_position in Pos; lia|exact Out|unfold pointer_position in Pos; lia|exact Out].
Qed.

Lemma resolved_written b r p : wrap S64 lw = lw -> lw mod 2 = 0 -> K b -> object_region b (m_regions m) = Some r ->
  pointer_position (Values.addr b) r p -> arrays b <> 0 ->
  resolved t (read_at S64 (bytes t) (arrays b + (p-Values.addr b))) =
    if p =? a then lw else resolved v (read_at S64 (bytes v) (arrays b + (p-Values.addr b))).
Proof.
  intros Wrap Even B R P Array. rewrite (shadow_written _ _ _ B R P Array),Wrap.
  destruct (p =? a); [unfold resolved; now rewrite Even|exact (proj1 (pair_words _ _ _ B R P Array))].
Qed.

(** The writes leave all headers intact. For a pointer elsewhere in
    the heap, the proof also needs the header that its old shadow
    names, even if the collector no longer retains that object. *)
Theorem paired_heap cap : mapped t = mapped v -> wrap S64 lw = lw -> lw mod 2 = 0 ->
  lower_on K m ro t lw cap ->
  (forall b r, K b -> object_region b (m_regions m) = Some r -> forall p, pointer_position (Values.addr b) r p ->
    arrays b <> 0 -> let d := resolved v (read_at S64 (bytes v) (arrays b + (p-Values.addr b))) in
    forall x, d-16 <= x < d -> (x < Values.addr base \/ r_end obj <= x) /\ ~ in_array arrays base obj x) ->
  heap_on K (store_aux (store_bytes m a 8 addr) a cap) ro arrays t.
Proof.
  intros Map Wrap Even Source Away. unfold pointer_position in Pos.
  assert (Heads : forall b r, K b -> object_region b (m_regions m) = Some r ->
    forall x, Values.addr b-16 <= x < Values.addr b -> bytes t x = bytes v x).
  { intros b r B R x X. apply outside_pair.
    - destruct (oid_eqb b base) eqn:n; [apply oid_eqb_eq in n; subst; lia|apply oid_eqb_neq in n]. pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ B Keep R Found n). lia.
    - intro I. pose proof (space_on _ _ _ _ _ Heap _ _ Keep Found x I b r B R). lia. }
  constructor; cbn [store_aux store_bytes m_regions].
  - intros b r B R. apply (header_same _ _ _ _ _ Map (Heads _ _ B R)). exact (headers_on _ _ _ _ _ Heap _ _ B R).
  - exact (disjoint_on _ _ _ _ _ Heap).
  - intros b r B R x X. change (bytes t x = write_at S64 (m_bytes m) a addr x /\
      0 <= write_at S64 (m_bytes m) a addr x < 256). rewrite Store.
    unfold write_at. unfold write_bytes at 1 3 4 5.
    destruct (_ && _)%bool; [split; [reflexivity|unfold byte_of; apply Z.mod_pos_bound; lia]|].
    rewrite write_bytes_outside; [exact (payload_on _ _ _ _ _ Heap _ _ B R _ X)|].
    change (x < slot \/ slot+8 <= x). destruct (Z_lt_ge_dec x slot); [now left|]. right.
    destruct (Z_le_gt_dec (slot+8) x); [assumption|].
    pose proof (space_on _ _ _ _ _ Heap _ _ Keep Found x (slot_inside x ltac:(lia)) b r B R). lia.
  - rewrite Map. exact (mapped_on _ _ _ _ _ Heap).
  - intros b r B R. destruct (array_on _ _ _ _ _ Heap _ _ B R) as [M A].
    split; [unfold accessible; now rewrite Map|]. unfold aux_address in *. rewrite <- A. f_equal.
    apply read_at_agree. intros i I. cbn in I. apply (Heads _ _ B R). lia.
  - exact (space_on _ _ _ _ _ Heap).
  - intros b r B R p P. pose proof (shadows_on _ _ _ _ _ Heap _ _ B R p P) as Old.
    unfold shadow_on in *. unfold aux_at,pair_entry. cbn [store_aux store_bytes m_aux atomic_address].
    destruct (Z.eqb_spec (arrays b) 0) as [Zero|Array].
    + destruct (Z.eqb_spec p a); [|exact Old]. assert (b <> base) by congruence.
      pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ B Keep R Found H). unfold pointer_position in P. lia.
    + cbn zeta. rewrite (resolved_written _ _ _ Wrap Even B R P Array),(shadow_written _ _ _ B R P Array).
      destruct Old as (Lo & Hi & M & Pair & E & Root).
      split; [exact Lo|]. split; [exact Hi|]. split; [unfold accessible; now rewrite Map|].
      destruct (Z.eqb_spec p a).
      * rewrite Wrap,Even,Z.eqb_refl. split; [reflexivity|]. split; [reflexivity|]. eapply (lower_same _ m _ t t _ _ _); [reflexivity|reflexivity|intros; reflexivity|exact Source].
      * split.
        { unfold pair_entry in Pair. destruct (_ =? 0) eqn:Odd in Pair |- *; [exact Pair|].
          unfold accessible. rewrite Map,(proj2 (pair_words _ _ _ B R P Array) Odd). exact Pair. }
        split; [exact E|]. eapply (lower_same _ m _ v t _ _ _); [reflexivity|exact Map| |exact Root].
        intros x X. destruct (Away _ _ B R _ P Array x X). apply outside_pair; [lia|assumption].
  - exact (ends_aligned _ _ _ _ _ Heap).
  - intros b p q B Box. destruct (boxes_on _ _ _ _ _ Heap b p q B (box_before cap Wrap Even _ _ _ B Box)) as [Space Unique].
    split; [exact Space|]. intros d y n D Q. exact (Unique d y n D (box_before cap Wrap Even _ _ _ D Q)).
  - intros k i Held. pose proof (special_headers _ _ _ _ _ Heap _ _ Held) as Head.
    assert (Same : forall d, d = 8 \/ d = 16 ->
      read_at S64 (bytes t) (Values.addr i-d) = read_at S64 (bytes v) (Values.addr i-d)).
    { intros d D. apply read_at_agree. intros j J. cbn in J.
      assert (Word : handle_word K (Values.addr i-d+j)) by (exists k,i; split; [exact Held|lia]).
      destruct (special_space _ _ _ _ _ Heap _ Word base obj Keep Found) as (Out & Array & _).
      apply outside_pair; [unfold pointer_position in Pos; lia|exact Array]. }
    unfold handle_header,header_target,accessible. rewrite Map,!Same by auto. exact Head.
  - exact (special_unique _ _ _ _ _ Heap).
  - intros x Word b r B R. destruct (special_space _ _ _ _ _ Heap x Word b r B R) as (Out & Array & Boxes).
    split; [exact Out|]. split; [exact Array|]. intros p q Box. exact (Boxes p q (box_before cap Wrap Even _ _ _ B Box)).
Qed.
End Write.
