(** A [[flight-pointer|pointer in flight]] has two parts. Before a
    heap access the backend loads its address into `%rax` and its
    [[lower]] bound into `%rcx`. When an instruction produces a
    pointer, the backend saves both registers in the destination's
    slots. We follow the two words in both directions. *)

From Stdlib Require Import String ZArith List Lia.
From Nanofil Require Import Term Syntax Maps.
From Nanofil Require Values Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Loading a pointer

    The backend keeps the two words of a pointer in separate slots.
    The code that checks the pointer needs both words in registers
    before it examines the object header. *)

(** The ordinary slot holds the address. The collector can find the
    lower bound in the root slot, even if several pointers share it. *)
Definition pointer_slot (cx : ctx) (s : machine) (p : name) (a base : Z) : Prop :=
  exists off root,
    slot cx (KTmp p) = Some off /\
    slot cx (KLower (KTmp p)) = Some root /\
    read_at S64 (bytes s) (slot_address off s) = a /\
    read_at S64 (bytes s) (slot_address root s) = base.

(** Both loads use the same instruction with different displacements
    and destination registers. A placed frame supplies all eight bytes
    at each displacement. *)
Lemma load_pointer_word cx s k off r g h :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx k = Some off -> sized_register S64 (reg r) = Some g ->
  check_step h (ins "mov" "q" [mem (- off) "rbp"; reg r]) s =
    Some (None, set_reg S64 g (read_at S64 (bytes s) (slot_address off s)) s).
Proof.
  intros L E F S R.
  assert (D : decode_line (ins "mov" "q" [mem (- off) "rbp"; reg r]) =
              Some (ILoad S64 (slot_operand off) g)).
  { change (decode_move S64 (mem (- off) "rbp") (reg r) =
            Some (ILoad S64 (slot_operand off) g)).
    unfold decode_move. rewrite (slot_operand_decodes _ _ _ L E S), R. reflexivity. }
  cbn [check_step ins]. rewrite D. cbn [step].
  rewrite (slot_effective_address _ _ _ _ L F S), (slot_accessible _ _ _ _ _ L F S).
  reflexivity.
Qed.

(** The address load leaves the frame and its base register untouched.
    The second load can therefore read the lower bound from the same
    frame before the check uses both registers. *)
Theorem flight_load_correct cx s p a base hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base ->
  exists t,
    run_check hs (flight_load cx (Tmp p)) s = Some (None, t) /\
    get_reg S64 RAX t = a /\ get_reg S64 RCX t = base /\
    bytes t = bytes s /\ mapped t = mapped s /\
    (forall r, r <> RAX -> r <> RCX -> regs t r = regs s r).
Proof.
  intros L E F [off [root [P [Q [A B]]]]].
  set (u := set_reg S64 RAX a s).
  assert (U : regs u RBP = regs s RBP) by reflexivity.
  pose proof (frame_placed_preserved cx s u F U eq_refl) as F'.
  assert (B' : read_at S64 (bytes u) (slot_address root u) = base) by exact B.
  exists (set_reg S64 RCX base u).
  split.
  - unfold flight_load, load, lower_load, slot_load, with_slot.
    rewrite P, Q.
    cbn [class_half class_suffix reg_name reg64 List.app run_check].
    rewrite (load_pointer_word _ _ _ _ (reg64 "a") RAX _ L E F P eq_refl), A.
    fold u.
    rewrite (load_pointer_word _ _ _ _ "rcx" RCX _ L E F' Q eq_refl), B'.
    reflexivity.
  - unfold u. repeat split.
    + rewrite get_set_reg_other by discriminate.
      rewrite get_set_reg_same by reflexivity.
      apply wrap_small. rewrite <- A. apply read_at_range.
    + rewrite get_set_reg_same by reflexivity.
      apply wrap_small. rewrite <- B. apply read_at_range.
    + intros r H K. rewrite !regs_set_reg_other by assumption. reflexivity.
Qed.

(** ## Saving a pointer

    A pointer result arrives in the same two registers. The backend
    writes the address first, then the lower bound. The two slots
    must be distinct so the second store preserves the address. *)

(** Each store moves all eight bytes of its register to a slot.
    The displacement must fit the instruction, and the frame must
    lie in mapped memory. *)
Lemma slot_store_word cx s k off r g hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx k = Some off -> sized_register S64 (reg r) = Some g ->
  run_check hs (slot_store cx r k) s =
    Some (None, set_bytes
      (write_at S64 (bytes s) (slot_address off s) (get_reg S64 g s)) s).
Proof.
  intros L E F S R.
  unfold slot_store, with_slot. rewrite S.
  assert (D : decode_line (ins "mov" "q" [reg r; mem (- off) "rbp"]) =
              Some (IStore S64 g (slot_operand off))).
  { change (decode_move S64 (reg r) (mem (- off) "rbp") =
            Some (IStore S64 g (slot_operand off))).
    unfold decode_move. rewrite (slot_operand_decodes _ _ _ L E S), R. reflexivity. }
  cbn [run_check check_step ins]. rewrite D. cbn [step].
  rewrite (slot_effective_address _ _ _ _ L F S), (slot_accessible _ _ _ _ _ L F S).
  reflexivity.
Qed.

(** The address goes into the ordinary slot and the lower bound
    goes into the root slot. Every other byte keeps its value. *)
Definition flight_bytes (s : machine) (off root a base : Z) : byte_map :=
  write_at S64 (write_at S64 (bytes s) (slot_address off s) a)
    (slot_address root s) base.

(** The frame places different slots at least eight bytes apart.
    A store to one slot preserves a whole word in the other. *)
Lemma read_other_slot cx s k k' off off' b v :
  slots_laid_out cx -> slot cx k = Some off -> slot cx k' = Some off' ->
  off <> off' ->
  read_at S64 (write_at S64 b (slot_address off s) v) (slot_address off' s) =
  read_at S64 b (slot_address off' s).
Proof.
  intros L P Q N. apply read_write_at_apart.
  pose proof (slots_apart _ _ _ _ _ L P Q N).
  cbn. unfold slot_address. lia.
Qed.

(** After [flight_store] writes both slots, [flight_load] can recover
    both parts of the pointer. Neither store changes the registers. *)
Theorem flight_store_correct cx s d off root hs :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  off <> root ->
  exists t,
    run_check hs (flight_store cx d) s = Some (None, t) /\
    pointer_slot cx t d (get_reg S64 RAX s) (get_reg S64 RCX s) /\
    bytes t = flight_bytes s off root (get_reg S64 RAX s) (get_reg S64 RCX s) /\
    mapped t = mapped s /\ regs t = regs s.
Proof.
  intros L E F P Q N.
  set (u := set_bytes
    (write_at S64 (bytes s) (slot_address off s) (get_reg S64 RAX s)) s).
  pose proof (frame_placed_preserved cx s u F eq_refl eq_refl) as U.
  exists (set_bytes (flight_bytes s off root (get_reg S64 RAX s) (get_reg S64 RCX s)) s).
  split.
  - unfold flight_store. rewrite run_check_app.
    rewrite (slot_store_word _ _ _ _ "rax" RAX _ L E F P eq_refl). fold u.
    rewrite (slot_store_word _ _ _ _ "rcx" RCX _ L E U Q eq_refl).
    reflexivity.
  - split; [|repeat split].
    exists off, root. split; [exact P|]. split; [exact Q|].
    rewrite bytes_set_bytes. unfold flight_bytes.
    split.
    + rewrite (read_other_slot cx s _ _ root off _ _ L Q P) by congruence.
      rewrite read_write_at_same. apply wrap_small, get_reg_range.
    + rewrite read_write_at_same. apply wrap_small, get_reg_range.
Qed.

(** ## Keeping the other temporaries

    The backend can reuse a slot after its value dies. When a
    pointer result takes two slots, we keep the old values whose
    slots differ from both of them. *)

(** The slot of a key must differ from the address slot and from
    the root of the new pointer. *)
Definition away_from_flight (cx : ctx) (d : name) (k : key) :=
  slot cx k <> slot cx (KTmp d) /\ slot cx k <> slot cx (KLower (KTmp d)).

(** A read from such a slot returns the same word after both stores.
    Other instructions may have changed registers besides the frame
    pointer before the stores. *)
Lemma read_after_flight cx s t d off root a base k pos :
  slots_laid_out cx ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  regs t RBP = regs s RBP -> bytes t = flight_bytes s off root a base ->
  slot cx k = Some pos -> away_from_flight cx d k ->
  read_at S64 (bytes t) (slot_address pos t) =
  read_at S64 (bytes s) (slot_address pos s).
Proof.
  intros L P Q R B K [N M].
  assert (A : slot_address pos t = slot_address pos s).
  { unfold slot_address. now rewrite R. }
  rewrite B, A. unfold flight_bytes.
  rewrite (read_other_slot cx s _ k root pos _ _ L Q K) by congruence.
  apply (read_other_slot cx s _ k off pos _ _ L P K). congruence.
Qed.

(** The destination joins the live set. We drop any old integer
    whose slot the two stores could overwrite. *)
Definition live_after_flight (cx : ctx) (live : name -> Prop) (d n : name) :=
  n = d \/ (live n /\ away_from_flight cx d (KTmp n)).

(** The integer part of the frame still represents the environment
    after the IR binds the destination to a pointer. The separate
    predicate [pointer_slot] describes the two words of the result. *)
Lemma represents_after_flight cx s t d off root a base live e ptr :
  slots_laid_out cx ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  regs t RBP = regs s RBP -> bytes t = flight_bytes s off root a base ->
  represents cx live e s ->
  represents cx (live_after_flight cx live d) (put d (Values.WPtr ptr) e) t.
Proof.
  intros L P Q R B Rep n v pos Live Val K.
  rewrite lookup_put_name in Val.
  destruct (name_eqb n d) eqn:E; [discriminate|].
  destruct Live as [-> | [H A]].
  - rewrite term_eqb_refl in E. discriminate.
  - rewrite (read_after_flight cx s t d off root a base _ _ L P Q R B K A).
    exact (Rep n v pos H Val K).
Qed.

(** Another pointer survives when neither its address nor its lower
    bound shares a slot with the destination pair. *)
Lemma pointer_slot_after_flight cx s t d off root a base p x lower :
  slots_laid_out cx ->
  slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root ->
  regs t RBP = regs s RBP -> bytes t = flight_bytes s off root a base ->
  away_from_flight cx d (KTmp p) -> away_from_flight cx d (KLower (KTmp p)) ->
  pointer_slot cx s p x lower -> pointer_slot cx t p x lower.
Proof.
  intros L P Q R B A C [i [j [I [J [X Y]]]]].
  exists i, j. split; [exact I|]. split; [exact J|].
  rewrite (read_after_flight cx s t d off root a base _ _ L P Q R B I A).
  rewrite (read_after_flight cx s t d off root a base _ _ L P Q R B J C).
  split; assumption.
Qed.
