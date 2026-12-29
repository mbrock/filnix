(** A pointer store leaves two words for a later load to find.
    The object holds the address. Its [[aux]] array holds the
    [[lower]] bound at the same offset. A load must still be able
    to read the object header, find the array and interpret that
    second word as a plain lower bound.

    We start after the write barrier has returned. At that point
    the array exists and we can say exactly which two words the
    machine will change. We compare those writes with the updates
    to the IR's primary bytes and shadow map. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Frame Amd64Checks Amd64Access Amd64Aux Amd64Shadow Amd64Publish.
Local Open Scope Z_scope.

(** ## The destination and its shadow

    The destination lies in the object's data. The matching shadow
    word lies outside the object, its header and the current frame.
    For the store itself, only this one shadow slot has to be mapped. *)

Record publish_space (cx : ctx) (s : machine) (m : Memory.mem)
    (base : Z) (r : region) (ro : bool) (a aux : Z) : Prop := {
  publish_header : header_at (set_reg S64 RCX base s) base r ro;
  publish_payload : payload cx s m base r;
  publish_bounds : base <= a /\ a + 8 <= r_end r;
  publish_mapped : accessible S64 (base - 8) s = true;
  publish_aux : aux_address (bytes s) base = aux;
  publish_nonzero : aux <> 0;
  publish_shadow_range : 0 <= aux + (a - base) < size_modulus S64;
  publish_shadow_mapped : accessible S64 (aux + (a - base)) s = true;
  publish_apart : aux + (a - base) + 8 <= base - 16 \/ r_end r <= aux + (a - base);
  publish_frame_apart : aux + (a - base) + 8 <= regs s RBP - cx_size cx \/
                        regs s RBP <= aux + (a - base)
}.

(** Every data byte is mapped, including the eight destination bytes. *)
Lemma publish_ready cx s m base r ro a aux :
  publish_space cx s m base r ro a aux -> accessible S64 a s = true.
Proof.
  intros [_ Data Bounds]. exact (proj1 (payload_ready cx s m base r a S64 Data Bounds)).
Qed.

(** The two stores leave every byte outside their words unchanged. *)
Local Lemma unchanged_byte b a shadow addr lower x :
  (x < a \/ a + 8 <= x) -> (x < shadow \/ shadow + 8 <= x) ->
  write_at S64 (write_at S64 b shadow lower) a addr x = b x.
Proof.
  intros A S. unfold write_at. rewrite write_bytes_outside by exact A.
  now apply write_bytes_outside.
Qed.

(** All frame slots survive these two stores. A caller can use this
    fact even for slots that hold pointers or runtime bookkeeping. *)
Lemma published_frame cx s t m base r ro a aux addr lower :
  publish_space cx s m base r ro a aux ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr ->
  forall x, regs s RBP - cx_size cx <= x < regs s RBP -> bytes t x = bytes s x.
Proof.
  intros [_ [Frame _] Bounds _ _ _ _ _ _ Shadow] B x H.
  rewrite B. apply unchanged_byte; lia.
Qed.

(** Neither word can overlap the header. In particular the runtime's
    installed array address survives the update to the shadow slot. *)
Lemma published_header cx s t m base r ro a aux addr lower :
  publish_space cx s m base r ro a aux ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr ->
  mapped t = mapped s ->
  header_at (set_reg S64 RCX base t) base r ro /\ aux_address (bytes t) base = aux.
Proof.
  intros [H _ Bounds _ Aux _ _ _ Apart _] B M.
  assert (Keep : forall z x, base - 16 <= x -> x + Z.of_nat (size_bytes z) <= base ->
     read_at z (bytes t) x = read_at z (bytes s) x).
  { intros z x Lo Hi. apply read_at_agree. intros i I.
    rewrite B. apply unchanged_byte; lia. }
  split.
  - destruct H as [L Range EndMap End FlagMap Free Readonly Freed].
    constructor; try assumption.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact End.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact Free.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact Readonly.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact data_tag.
  - unfold aux_address. rewrite Keep by (cbn; lia). exact Aux.
Qed.

(** The auxiliary write is invisible to the IR's primary bytes.
    The second write changes those bytes exactly as [store_bytes] does. *)
Lemma published_payload cx s t m base r ro a aux addr lower c :
  publish_space cx s m base r ro a aux ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr ->
  mapped t = mapped s -> regs t RBP = regs s RBP ->
  payload cx t (store_aux (store_bytes m a 8 addr) a c) base r.
Proof.
  intros [_ [Frame Data] _ _ _ _ _ _ Apart _] B M R. split; [now rewrite R|].
  intros x X. destruct (Data x X) as [Mapped [Byte Range]].
  split; [now rewrite M|].
  assert (K : write_at S64 (bytes s) (aux + (a - base)) lower x = m_bytes m x).
  { rewrite <- Byte. apply write_bytes_outside. cbn. lia. }
  rewrite B. unfold write_at at 1. unfold write_bytes at 1.
  cbn [store_aux store_bytes m_bytes]. rewrite K.
  change (Z.of_nat (size_bytes S64)) with 8.
  destruct ((a <=? x) && (x <? a + 8)); split; try reflexivity; [|exact Range].
  apply Z.mod_pos_bound. lia.
Qed.

(** The address and lower bound in the machine agree with both
    updates in the IR. The new lower bound is even, so a later
    load cannot mistake it for a tagged pointer to a box. *)
Theorem published_correct cx s t m base r ro a aux symbols addr c :
  publish_space cx s m base r ro a aux ->
  encodable_cap symbols c -> 0 <= addr < size_modulus S64 ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base))
              (native_lower symbols c)) a addr ->
  mapped t = mapped s -> regs t RBP = regs s RBP ->
  let m' := store_aux (store_bytes m a 8 addr) a c in
  header_at (set_reg S64 RCX base t) base r ro /\ payload cx t m' base r /\
  shadow_at t base a (native_lower symbols (aux_at m' a)) /\
  read_at S64 (bytes t) a = addr.
Proof.
  intros Space [L [Even _]] A B M R m'.
  destruct (published_header _ _ _ _ _ _ _ _ _ _ _ Space B M) as [Header Aux].
  split; [exact Header|]. split; [eapply published_payload; eassumption|].
  destruct Space as [_ _ Bounds Mapped _ Nonzero Range Shadow Apart _].
  assert (Pair : a + 8 <= aux + (a - base) \/ aux + (a - base) + 8 <= a) by lia.
  assert (Size : 0 <= native_lower symbols c < size_modulus S64).
  { change (0 <= native_lower symbols c < 2 ^ 64). lia. }
  destruct (publish_readback (bytes s) _ _ _ _ Pair A Size) as [Address Word].
  rewrite <- B in Address, Word. split; [|exact Address].
  assert (Stored : aux_at m' a = c).
  { unfold m', aux_at. cbn [store_aux m_aux]. now rewrite Z.eqb_refl. }
  rewrite Stored. unfold shadow_at, accessible. rewrite Aux, M.
  split; [exact Mapped|]. rewrite (proj2 (Z.eqb_neq _ _) Nonzero).
  split; [exact Range|]. split; [exact Shadow|].
  unfold entry_lower. now rewrite Word, Even.
Qed.

(** ## The other shadow slots

    Two distinct aligned pointers have disjoint address words.
    Their shadow words are equally far apart. A shadow entry
    that points to a box also needs its second word to survive. *)

(** An aligned pointer fits completely inside the object. *)
Definition pointer_position (base : Z) (r : region) (x : Z) :=
  base <= x /\ x + 8 <= r_end r /\ x mod 8 = 0.

(** Plain entries need no extra storage. A tagged entry depends
    on a second word in a separate box. That word must avoid both
    writes at the destination of this store. *)
Definition box_away (word a shadow : Z) :=
  word mod 2 <> 0 ->
  let p := word - 1 + 8 in
  (p + 8 <= a \/ a + 8 <= p) /\ (p + 8 <= shadow \/ shadow + 8 <= p).

(** When a word avoids both writes, it can still supply the lower
    bound for a different slot. *)
Local Lemma entry_preserved s t a shadow addr lower word old :
  bytes t = write_at S64 (write_at S64 (bytes s) shadow lower) a addr ->
  mapped t = mapped s -> box_away word a shadow ->
  entry_lower s word old -> entry_lower t word old.
Proof.
  intros B M Box. unfold entry_lower. destruct (word mod 2 =? 0) eqn:Tag; [auto|].
  apply Z.eqb_neq in Tag. destruct (Box Tag) as [Data Aux].
  unfold accessible. rewrite M, B.
  rewrite read_write_at_apart by exact Data.
  now rewrite read_write_at_apart by exact Aux.
Qed.

(** The array starts at a fixed displacement from the data. Thus
    disjoint aligned words in the data give disjoint shadow words
    even without an alignment assumption on the array itself. *)
Lemma published_other_shadow cx s t m base r ro a aux addr lower x old :
  publish_space cx s m base r ro a aux ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base)) lower) a addr ->
  mapped t = mapped s ->
  a mod 8 = 0 -> pointer_position base r x -> x <> a ->
  (aux + (r_end r - base) <= base \/ r_end r <= aux) ->
  box_away (read_at S64 (bytes s) (aux + (x - base))) a (aux + (a - base)) ->
  shadow_at s base x old -> shadow_at t base x old.
Proof.
  intros Space B M Align [Lo [Hi Aligned]] Diff Apart Box.
  destruct (published_header _ _ _ _ _ _ _ _ _ _ _ Space B M) as [_ Aux'].
  destruct Space as [_ _ Bounds _ Aux Nonzero _ _ _ _].
  assert (Slots : x + 8 <= a \/ a + 8 <= x).
  { pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.div_mod x 8 ltac:(lia)). lia. }
  assert (K : read_at S64 (bytes t) (aux + (x - base)) =
              read_at S64 (bytes s) (aux + (x - base))).
  { rewrite B. rewrite read_write_at_apart by (cbn; lia).
    apply read_write_at_apart. cbn. lia. }
  unfold shadow_at, accessible. rewrite Aux, Aux', M, (proj2 (Z.eqb_neq _ _) Nonzero), K.
  intros [H [Range [Mapped Entry]]]. split; [exact H|].
  split; [exact Range|]. split; [exact Mapped|].
  eapply entry_preserved; eassumption.
Qed.

(** A load can look up the IR capability at any aligned slot after
    the store. Only the other slots need to have been readable before
    it. The store overwrites the destination's entire entry. *)
Theorem published_array cx s t m base r ro a aux symbols addr c :
  publish_space cx s m base r ro a aux ->
  encodable_cap symbols c -> 0 <= addr < size_modulus S64 ->
  bytes t = write_at S64 (write_at S64 (bytes s) (aux + (a - base))
              (native_lower symbols c)) a addr ->
  mapped t = mapped s -> regs t RBP = regs s RBP ->
  a mod 8 = 0 ->
  (aux + (r_end r - base) <= base \/ r_end r <= aux) ->
  (forall x, pointer_position base r x -> x <> a ->
     shadow_at s base x (native_lower symbols (aux_at m x)) /\
     box_away (read_at S64 (bytes s) (aux + (x - base))) a (aux + (a - base))) ->
  let m' := store_aux (store_bytes m a 8 addr) a c in
  forall x, pointer_position base r x -> shadow_at t base x (native_lower symbols (aux_at m' x)).
Proof.
  intros Space Cap A B M R Align Apart Old m' x Pos.
  destruct (Z.eq_dec x a) as [->|Diff].
  - destruct (published_correct _ _ _ _ _ _ _ _ _ _ _ _ Space Cap A B M R)
      as [_ [_ [Here _]]]. exact Here.
  - destruct (Old x Pos Diff) as [Entry Box].
    assert (K : aux_at m' x = aux_at m x).
    { unfold m', aux_at. cbn [store_aux store_bytes m_aux].
      now rewrite (proj2 (Z.eqb_neq _ _) Diff). }
    rewrite K. eapply published_other_shadow; eassumption.
Qed.
