(** After a pointer store calls the runtime, the code reloads the
    destination and the value. Register allocation affects both
    addresses. Their [[lower]] bounds still come from the roots in
    the frame, or from zero for a constant value. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs Amd64Word
  Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks
  Amd64Reload Amd64AllocatedHome Amd64AllocatedCheck Amd64Callee.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Loading a constant address

    A small nonnegative constant needs only a 32-bit move, which
    clears the top half of the register. A negative signed 32-bit
    immediate needs a quadword move to sign-extend it. Other values
    use the full eight-byte immediate. *)

Local Lemma short_address hs s (half : bool) v n dst g :
  let z := if half then S32 else S64 in
  sized_register z (reg dst) = Some g ->
  immediate_fits z v = true -> wrap z v = wrap S64 n ->
  run_check hs [ins "mov" (class_suffix half) [imm v; reg dst]] s =
    Some (None, set_reg S64 g (wrap S64 n) s).
Proof.
  intros z R Fit Value.
  assert (D : decode_line (ins "mov" (class_suffix half) [imm v; reg dst]) =
              Some (IMov z (SImm v) g)).
  { transitivity (decode_move z (imm v) (reg dst)); [destruct half; reflexivity|].
    unfold decode_move. rewrite R. unfold sized_source, imm. now rewrite Fit. }
  cbn [run_check check_step ins]. rewrite D. cbn [step source_value].
  unfold set_reg. unfold z in *. destruct half; cbn [merge_reg];
    now rewrite !wrap_wrap, Value.
Qed.

Lemma allocated_constant_address rc n s hs r g :
  sized_register S64 (reg (reg64 r)) = Some g ->
  sized_register S32 (reg (reg32 r)) = Some g ->
  run_check hs (rload rc (Const n) L r) s =
    Some (None, set_reg S64 g (wrap S64 n) s).
Proof.
  intros R64 R32.
  cbn [rload class_half]. unfold load_const_reg.
  set (v := if n mod two64 >=? two63 then n mod two64 - two64 else n mod two64).
  assert (Bits : wrap S64 v = wrap S64 n).
  { unfold v. rewrite Z.geb_leb. apply wrap_signed_at. }
  destruct ((0 <=? v) && (v <? two31)) eqn:Pos.
  - rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Pos. unfold two31 in Pos.
    apply (short_address hs s true v n _ _ R32).
    + unfold immediate_fits. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. cbn. lia.
    + rewrite <- Bits, !wrap_small by (cbn; lia). reflexivity.
  - destruct ((- two31 <=? v) && (v <? 0)) eqn:Neg.
    + rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Neg. unfold two31 in Neg.
      apply (short_address hs s false v n _ _ R64); [|exact Bits].
      unfold immediate_fits, fits_signed. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
      cbn. lia.
    + exact (constant_address (rc_cx rc) n s hs r g R64).
Qed.

(** ## Reloading both pointers

    The write barrier needs only the lower bound of the value. The
    final two moves need both parts again, since either helper may
    have overwritten the temporary argument registers. *)

Lemma allocated_source_lower_load rc s v addr lower hs r g :
  sized_register S64 (reg r) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_source rc s v addr lower ->
  run_check hs (rlower_load rc v r) s = Some (None, set_reg S64 g lower s).
Proof.
  intros R Layout E F V. destruct v as [p|n|].
  - exact (allocated_lower_load rc s p lower hs r g R Layout E F (proj2 V)).
  - exact (stored_lower_load_to _ _ (Const n) addr _ _ _ _ R Layout E F V).
  - contradiction.
Qed.

Lemma allocated_source_load rc s v addr lower hs r g :
  sized_register S64 (reg (reg64 r)) = Some g ->
  sized_register S32 (reg (reg32 r)) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_source rc s v addr lower ->
  run_check hs (rload rc v L r) s = Some (None, set_reg S64 g addr s).
Proof.
  intros R64 R32 Layout E F V. destruct v as [p|n|].
  - exact (allocated_address_load rc s p addr hs r g R64 Layout E F (proj1 V)).
  - destruct V as [-> _]. now apply allocated_constant_address.
  - contradiction.
Qed.

(** The reload computes the index from the destination before it
    reads the stored value. None of its scratch registers can be
    the home of the source temporary. *)
Theorem allocated_rooted_reload_correct rc b index s p a base aux v addr lower hs :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_pointer rc s p a base -> saved_aux (rc_cx rc) s aux ->
  allocated_source rc s v addr lower ->
  exists t,
    run_check hs (rpointer_store_effect rc b index v (Tmp p) RootedReload) s =
      Some (None, t) /\ reload_result s t a base aux addr lower.
Proof.
  intros Layout E F P Aux V.
  apply (rooted_reload_after_load (rc_cx rc) s a base aux addr lower hs
           (rflight_load rc (Tmp p)) (rlower_load rc v "rsi" ++ rload rc v L "r9")
           Layout E F Aux (allocated_source_range _ _ _ _ _ V)).
  - now apply allocated_flight_load.
  - intros y h Fy B G.
    assert (Vy : allocated_source rc y v addr lower).
    { eapply allocated_source_kept; [apply G; discriminate|exact B| |exact V].
      intro r. apply G; destruct r; discriminate. }
    rewrite run_check_app, (allocated_source_lower_load _ _ _ _ _ _ "rsi" RSI
                              eq_refl Layout E Fy Vy).
    set (u := set_reg S64 RSI lower y).
    pose proof (frame_placed_preserved _ y u Fy eq_refl eq_refl) as U.
    apply (allocated_source_load rc u v addr lower _ "r9" R9 eq_refl eq_refl Layout E U).
    apply (allocated_source_kept rc y u v addr lower eq_refl eq_refl); [|exact Vy].
    intro r. apply regs_set_reg_other. destruct r; discriminate.
Qed.
