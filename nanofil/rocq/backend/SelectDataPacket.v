(** A data return copies the suffix of an object into the thread's
    call buffers. Each word carries an address and its [[lower]], even
    when the IR loaded an integer with no [[capability]]. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64Aux
  Amd64NativeHeap SelectFootprint SelectRep SelectRuntime.
Local Open Scope Z_scope.

Lemma length_words m a n : List.length (data_words m a n) = n.
Proof. revert a. induction n; intro a; cbn; auto. Qed.

Lemma word_at_index m a n i x : nth_error (data_words m a n) i = Some x ->
  let p := a + 8 * Z.of_nat i in x = WPtr (mkPtr (load_bytes m p 8) (aux_at m p)).
Proof.
  revert a i. induction n as [|n IH]; intros a [|i] N; try discriminate.
  - injection N as <-. cbn zeta. now rewrite Z.add_0_r.
  - cbn zeta. rewrite Nat2Z.inj_succ. replace (a + 8 * Z.succ (Z.of_nat i)) with (a+8 + 8 * Z.of_nat i) by lia.
    now apply (IH (a+8) i).
Qed.

(** The epilogue unlinks the frame. Both outline pointers lie beyond
    the link in the thread record, so they still locate the same slots. *)
Lemma packet_after thread t v off shadow :
  (forall p, p < thread+16 \/ thread+24 <= p -> bytes v p = bytes t p) ->
  FileCall.packet v thread off shadow = FileCall.packet t thread off shadow.
Proof.
  intros Same. unfold FileCall.packet.
  assert (Keep : forall p, thread+24 <= p -> read_at S64 (bytes v) p = read_at S64 (bytes t) p).
  { intros p P. apply read_at_agree. intros i I. apply Same. lia. }
  destruct (off <? 256); [reflexivity|].
  rewrite Keep; [reflexivity|destruct shadow; unfold thread_cc_outline_buffer,thread_cc_outline_aux_buffer; lia].
Qed.

(** A missing auxiliary array gives every word a null lower. Otherwise
    the source slot still holds the lower that the helper copied, so
    the heap after the epilogue supplies its current meaning. *)
Theorem copied w s K m ro arrays u t v b obj a :
  heap_on K m ro arrays u -> heap_on K m ro arrays v -> protected_apart w s K m arrays t ->
  K b -> object_region b (m_regions m) = Some obj -> r_life obj = Live ->
  objects_fit (m_regions m) -> addr b <= a < r_end obj -> a mod 8 = 0 ->
  reg64_at u RSI = a -> reg64_at u RDX = addr b -> reg64_at u RDI = tls s ->
  return_data w u t -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = reg64_at t RAX ->
  (forall p, p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes t p) ->
  FileCall.data_result K ro m (tls s) v (data_words m a (Z.to_nat (Z.max 0 (r_end obj - a) / 8))).
Proof.
  intros Heap After Apart Keep Found LiveObj Fit Range Align A B T (_ & _ & Count & Copy) Flag D Same.
  cbn zeta in Count,Copy. rewrite A,B in Count. rewrite A,B,T in Copy.
  pose proof (headers_on _ _ _ _ _ Heap b obj Keep Found) as Header.
  assert (End : word_at u (addr b-16) = r_end obj) by exact (end_word _ _ _ _ Header).
  rewrite End in Count. pose proof (ends_aligned _ _ _ _ _ Heap b obj Keep Found LiveObj) as Al.
  specialize (Fit _ _ Found). unfold FileCall.data_result. rewrite length_words,Z.max_r by lia.
  assert (Size : 8 * Z.of_nat (Z.to_nat ((r_end obj-a)/8)) = r_end obj-a).
  { rewrite Z2Nat.id by (apply Z.div_pos; lia). pose proof (Z.div_mod (r_end obj-a) 8 ltac:(lia)) as Q.
    rewrite Zminus_mod,Al,Align in Q. change ((0-0) mod 8) with 0 in Q. now rewrite Z.add_0_r in Q. }
  split; [exact Flag|]. split; [lia|]. split; [lia|]. intros i x N.
  assert (Bound : (i < List.length (data_words m a (Z.to_nat ((r_end obj-a)/8))))%nat).
  { apply nth_error_Some. rewrite N. discriminate. }
  rewrite length_words in Bound. rewrite (word_at_index _ _ _ _ _ N).
  set (off := 8 * Z.of_nat i). assert (I : 0 <= off /\ a+off+8 <= r_end obj) by (unfold off; lia).
  assert (Aligned : off mod 8 = 0) by (unfold off; rewrite Z.mul_comm; now apply Z.mod_mul).
  destruct (Copy off ltac:(lia) Aligned) as (Raw & Low & Source & Away).
  assert (Slot : forall shadow, word_at v (FileCall.packet v (tls s) off shadow) = word_at t (packet t (tls s) off shadow)).
  { intro shadow. rewrite (packet_after _ _ _ _ _ Same). apply read_at_agree. intros j J.
    change (0 <= j < 8) in J. specialize (Away shadow). apply Same. lia. }
  unfold FileCall.packet_word. cbn [ptr_addr ptr_cap]. fold off. unfold word_at in Slot,Raw,Low.
  rewrite !Slot,Raw,Low. split.
  - transitivity (read_at S64 (m_bytes m) (a+off)).
    + apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply (payload_on _ _ _ _ _ Heap _ _ Keep Found). lia.
    + apply (read_at_load_bytes S64). intros j J. change (0 <= j < 8) in J. apply (payload_on _ _ _ _ _ Heap _ _ Keep Found). lia.
  - pose proof (proj2 (array_on _ _ _ _ _ Heap b obj Keep Found)) as Array.
    rewrite Array in Source |- *.
    assert (Pos : addr b <= a+off /\ a+off+8 <= r_end obj /\ (a+off) mod 8 = 0).
    { split; [lia|]. split; [lia|now rewrite Zplus_mod,Align,Aligned]. }
    pose proof (shadows_on _ _ _ _ _ After b obj Keep Found (a+off) Pos) as Shadow.
    unfold shadow_on in Shadow. destruct (arrays b =? 0) eqn:Zero.
    + rewrite Shadow. left. left. split; [constructor|now left].
    + apply Z.eqb_neq in Zero. fold (word_at u (arrays b + (a-addr b) + off)). rewrite <- (Source Zero).
      set (slot_addr := arrays b + (a+off-addr b)).
      replace (arrays b + (a-addr b) + off) with slot_addr by (unfold slot_addr; lia).
      destruct Shadow as (_ & _ & _ & _ & Root). replace (word_at t slot_addr) with (word_at v slot_addr); [exact Root|].
      apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply Same.
      destruct (Z_lt_ge_dec (slot_addr+j) (tls s + 16)); [now left|]. right.
      destruct (Z_le_gt_dec (tls s + 24) (slot_addr+j)); [assumption|].
      assert (Reserved : reserved s (slot_addr+j)) by (right; left; lia).
      exfalso. apply (proj2 (Apart _ (protect_reserved _ _ _ _ _ _ _ Reserved) _ _ Keep Found)).
      split; [exact Zero|lia].
Qed.
