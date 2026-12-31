(** Fil-C can store an address even when it has no authority over
    the object at that address. The matching [[aux]] slot supplies
    the [[lower]] bound. If a previous store was atomic, this slot
    can instead hold a tagged pointer to a box.

    The ordinary load must find the lower bound in either layout.
    It must also handle an object that has never needed an auxiliary
    array. In that case the address still comes from the object,
    but the lower bound is zero. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Aux.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lower bound in memory

    The IR identifies objects and unnamed functions by their lower bounds.
    The link environment supplies the lower bounds for symbols. The
    address bits in the object play no part in this choice. *)

Definition native_lower (symbols : name -> Z) (c : cap) : Z :=
  match c with
  | CNone => 0
  | Obj base | Ro base => addr base
  | Fn n | External n => symbols n
  | OpaqueFn b => b
  | Special _ i => addr i
  end.

(** The low bit of a plain lower must be free for the box tag.
    Only a null capability has a zero lower. *)
Definition encodable_cap symbols c :=
  let lower := native_lower symbols c in
  0 <= lower < 2 ^ 48 /\ lower mod 2 = 0 /\ (lower = 0 -> c = CNone).

(** A box contains the lower in its second word. The first word
    does not supply the address of an ordinary pointer load. *)
Definition entry_lower (s : machine) (word lower : Z) :=
  if word mod 2 =? 0 then lower = word
  else let p := word - 1 + 8 in
       0 <= p < size_modulus S64 /\ accessible S64 p s = true /\
       lower = read_at S64 (bytes s) p.

(** A shadow slot sits at the same byte offset as the primary
    word. The whole header word must be mapped even when the
    masked address turns out to be zero. *)
Definition shadow_at s base a lower :=
  let aux := aux_address (bytes s) base in
  accessible S64 (base - 8) s = true /\
  if aux =? 0 then lower = 0
  else let slot := aux + (a - base) in
       0 <= slot < size_modulus S64 /\ accessible S64 slot s = true /\
       entry_lower s (read_at S64 (bytes s) slot) lower.

Lemma shadow_kept s t base a lower :
  bytes t = bytes s -> mapped t = mapped s ->
  shadow_at s base a lower -> shadow_at t base a lower.
Proof.
  unfold shadow_at, entry_lower, accessible. intros B M. now rewrite B, M.
Qed.

(** The test of the low byte gives the parity of the full word. *)
Lemma test_tag s word :
  get_reg S64 RSI s = word ->
  (Z.land (get_reg S8 RSI s) 1 =? 0) = (word mod 2 =? 0).
Proof.
  intros <-. unfold get_reg, wrap, size_modulus.
  change ((Z.land (regs s RSI mod 2 ^ 8) (Z.ones 1) =? 0) =
          ((regs s RSI mod 2 ^ 64) mod 2 ^ 1 =? 0)).
  rewrite Z.land_ones by lia.
  now rewrite <- !Z.land_ones, <- !Z.land_assoc by lia.
Qed.

(** Clearing the tag with a sign-extended immediate subtracts
    exactly one from an odd 64-bit word. *)
Lemma clear_tag word :
  0 <= word < size_modulus S64 -> (word mod 2 =? 0) = false ->
  Z.land word (wrap S64 (-2)) = word - 1.
Proof.
  intros Range Tag. apply Z.eqb_neq in Tag.
  change (Z.land word (Z.land (Z.ones 64) (Z.lnot (Z.ones 1))) = word - 1).
  rewrite Z.land_assoc, Z.land_ones, Z.mod_small by assumption || lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (word / 2 * 2 = word - 1).
  pose proof (Z.div_mod word 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound word 2 ltac:(lia)). lia.
Qed.
