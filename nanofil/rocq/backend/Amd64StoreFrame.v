(** While a pointer store prepares its writes, it can call two
    runtime helpers and save one word in its frame. The helpers
    may change the heap and their scratch registers. We require
    that they return to the same frame and preserve its contents.

    The saved word is the address of the [[aux]] array. We show
    that saving it leaves the destination and the value available
    for the reload, and that the frame still represents the live
    integer temporaries in their own slots. *)

From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Frame Amd64Checks Amd64Access Amd64Flight Amd64Reload Amd64Aux Amd64Published.
Local Open Scope Z_scope.

(** ## The frame across calls

    We compare the frame before the store with the frame after
    the reload. The only difference is the word that the generated
    code saves between the two possible calls. *)

(** The runtime may change mappings outside the caller's frame. *)
Definition helper_frame cx s t :=
  regs t RBP = regs s RBP /\ frame_placed cx t /\
  forall x, regs s RBP - cx_size cx <= x < regs s RBP -> bytes t x = bytes s x.

(** The auxiliary slot contains the address supplied by the object
    header or the allocation helper. Every other frame byte keeps
    its value. *)
Definition store_frame cx s t off aux :=
  regs t RBP = regs s RBP /\ frame_placed cx t /\
  forall x, regs s RBP - cx_size cx <= x < regs s RBP ->
    bytes t x = write_at S64 (bytes s) (slot_address off s) aux x.

(** Saving the address after the first helper accounts for the one
    permitted change in the frame. *)
Lemma store_frame_save cx s u t off aux :
  helper_frame cx s u -> regs t RBP = regs u RBP -> mapped t = mapped u ->
  bytes t = write_at S64 (bytes u) (slot_address off u) aux ->
  store_frame cx s t off aux.
Proof.
  intros [R [F Same]] BP M B.
  split; [congruence|]. split; [eapply frame_placed_preserved; eassumption|].
  intros x H. rewrite B. unfold slot_address, write_at, write_bytes.
  now rewrite R, (Same x H).
Qed.

(** The saved word survives the barrier and the final two writes
    when each leaves the frame intact. *)
Lemma store_frame_keep cx s u t off aux :
  store_frame cx s u off aux -> helper_frame cx u t -> store_frame cx s t off aux.
Proof.
  intros [R [_ B]] [T [F Same]]. split; [congruence|]. split; [exact F|].
  intros x H. rewrite R in Same. rewrite (Same x H). now apply B.
Qed.

(** A later instruction can still read any other slot, including
    a slot that holds a pointer's [[lower]] bound. *)
Lemma store_frame_read cx s t off aux k i :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux ->
  slot cx k = Some i -> slot cx KAux <> slot cx k ->
  read_at S64 (bytes t) (slot_address i t) = read_at S64 (bytes s) (slot_address i s).
Proof.
  intros L O [R [_ B]] K D.
  assert (A : slot_address i t = slot_address i s).
  { unfold slot_address. now rewrite R. }
  rewrite A, <- (read_other_slot cx s KAux k off i (bytes s) aux L O K) by congruence.
  apply read_at_agree. intros j J. apply B.
  destruct (L _ _ K). unfold slot_address. cbn in J. lia.
Qed.

(** Keeping every live integer out of the scratch slot preserves
    the frame relation for the same environment. *)
Lemma store_frame_represents cx s t off aux live e :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux ->
  (forall n, live n -> slot cx KAux <> slot cx (KTmp n)) ->
  represents cx live e s -> represents cx live e t.
Proof.
  intros L O F Away Rep n v i Live V K.
  rewrite (store_frame_read _ _ _ _ _ _ _ L O F K (Away n Live)).
  exact (Rep n v i Live V K).
Qed.

(** The address and the root slot of a live pointer must both
    differ from the scratch slot. *)
Lemma store_frame_pointer cx s t off aux p a base :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux -> away_from_flight cx p KAux ->
  pointer_slot cx s p a base -> pointer_slot cx t p a base.
Proof.
  intros L O F [N D] [i [j [I [J [A B]]]]].
  exists i, j. split; [exact I|]. split; [exact J|].
  rewrite (store_frame_read _ _ _ _ _ _ _ L O F I N),
          (store_frame_read _ _ _ _ _ _ _ L O F J D). auto.
Qed.

(** The reload can still get the value to store. Constants need
    neither a stack slot nor a root. *)
Lemma store_frame_source cx s t off aux v addr lower :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux -> source_away_from_aux cx v ->
  stored_pointer cx s v addr lower -> stored_pointer cx t v addr lower.
Proof.
  intros L O F V. destruct v; try exact (fun H => H).
  apply (store_frame_pointer cx s t off aux _ _ _ L O F V).
Qed.

(** The barrier uses the thread slot only when both tests succeed. *)
Lemma store_frame_thread cx s t off aux thread :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux -> slot cx KAux <> slot cx KThread ->
  thread_slot cx s thread -> thread_slot cx t thread.
Proof.
  intros L O F D [i [I T]]. exists i. split; [exact I|].
  now rewrite (store_frame_read _ _ _ _ _ _ _ L O F I D).
Qed.

(** A read at the saved offset recovers the array address. *)
Lemma store_frame_aux cx s t off aux :
  slots_laid_out cx -> slot cx KAux = Some off ->
  store_frame cx s t off aux -> 0 <= aux < size_modulus S64 ->
  saved_aux cx t aux.
Proof.
  intros L O [R [_ B]] Range. exists off. split; [exact O|].
  assert (A : slot_address off t = slot_address off s).
  { unfold slot_address. now rewrite R. }
  rewrite A, <- (wrap_small S64 aux Range) at 1.
  rewrite <- (read_write_at_same S64 (bytes s) (slot_address off s)).
  apply read_at_agree. intros i I. apply B.
  destruct (L _ _ O). unfold slot_address. cbn in I. lia.
Qed.

(** ## Keeping the object through the save

    A write to the frame must leave the object's header and data
    alone. The header includes the pointer to the auxiliary array,
    so the reload must agree with the value a later load will find. *)

(** The checks for publishing a pointer depend on the frame pointer,
    the mappings and the bytes of this object. Contents of the
    overwritten shadow slot are irrelevant. *)
Lemma publish_space_transport cx s t m base r ro a aux :
  regs t RBP = regs s RBP -> mapped t = mapped s ->
  (forall x, base - 16 <= x < r_end r -> bytes t x = bytes s x) ->
  publish_space cx s m base r ro a aux -> publish_space cx t m base r ro a aux.
Proof.
  intros BP M B [H [Frame Data] Bounds Map Address Nonzero Range Shadow Apart Gap].
  assert (Keep : forall z x, base - 16 <= x -> x + Z.of_nat (size_bytes z) <= base ->
     read_at z (bytes t) x = read_at z (bytes s) x).
  { intros z x Lo Hi. apply read_at_agree. intros i I. apply B. lia. }
  constructor; try assumption.
  - destruct H as [L Low EndMap End FlagMap Free Readonly Freed].
    constructor; try assumption.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact End.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact Free.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact Readonly.
    + unfold accessible. now rewrite mapped_set_reg, M.
    + rewrite bytes_set_reg, Keep by (cbn; lia). exact data_tag.
  - split; [now rewrite BP|]. intros x X.
    rewrite M, B by lia. now apply Data.
  - unfold accessible. now rewrite M.
  - unfold aux_address. rewrite Keep by (cbn; lia). exact Address.
  - unfold accessible. now rewrite M.
  - now rewrite BP.
Qed.

(** The scratch slot can change without altering the object's
    header or data. No constraint is needed on unrelated memory. *)
Lemma publish_space_save cx s t m base r ro a aux off :
  (slot_address off s + 8 <= base - 16 \/ r_end r <= slot_address off s) ->
  regs t RBP = regs s RBP -> mapped t = mapped s ->
  bytes t = write_at S64 (bytes s) (slot_address off s) aux ->
  publish_space cx s m base r ro a aux -> publish_space cx t m base r ro a aux.
Proof.
  intros Apart BP M B. apply publish_space_transport; try assumption.
  intros x H. rewrite B. apply write_bytes_outside. cbn. lia.
Qed.
