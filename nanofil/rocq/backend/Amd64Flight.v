(** A [[flight-pointer|pointer in flight]] has two parts. Before a
    heap access the backend loads its address into `%rax` and its
    [[lower]] bound into `%rcx`. We follow both loads from the
    temporary's frame slots to the registers that the check uses. *)

From Stdlib Require Import String ZArith List.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks.
Import ListNotations.
Local Open Scope Z_scope.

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
Local Lemma load_pointer_word cx s k off r g h :
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  slot cx k = Some off -> sized_register S64 (reg r) = Some g ->
  check_step h (ins "mov" "q" [mem (- off) "rbp"; reg r]) s =
    Some (None, set_reg S64 g (read_at S64 (bytes s) (slot_address off s)) s).
Proof.
  intros L E F S R.
  assert (D : decode_line (ins "mov" "q" [mem (- off) "rbp"; reg r]) =
              Some (ILoad S64 (slot_operand off) g)).
  { change (decode_move S64 (mem (- off) "rbp") (reg r) = Some (ILoad S64 (slot_operand off) g)).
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
