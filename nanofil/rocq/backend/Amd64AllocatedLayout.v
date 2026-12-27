(** The register allocator reserves space in the stack frame for
    callee-saved registers between the spill slots and the roots.
    We show that the extra space preserves the alignment of every
    slot and keeps the frame's [[origin]] below the root table. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan PlanTerm Layout Regs Amd64Frame Amd64Layout.
From Backend Require RegsProof.
Local Open Scope Z_scope.

(** The allocator can remove slots for register operands. The
    remaining plain slots still obey the same size restrictions. *)
Local Lemma allocated_locals p reg :
  locals_sized p ->
  forall x size, In (KLocal x size) (rplain_keys reg (pl_frame p)) -> 0 <= size.
Proof.
  intros L x size H. unfold rplain_keys in H. apply filter_In in H.
  exact (L x size (proj1 H)).
Qed.

(** The saved registers occupy a whole number of eight-byte words.
    Their slots push the roots down without moving any spill slot. *)
Theorem allocated_frame_layout p names cmap rm :
  let cx := rc_cx (build_rctx p names cmap rm) in
  locals_sized p -> slots_laid_out cx /\ origin_layout cx.
Proof.
  intros cx Locals.
  assert (Empty : bounded_by nm_empty 0).
  { intros n off Find. rewrite nm_find_empty in Find. discriminate. }
  set (reg := build_name_reg_map names O rm nm_empty).
  set (fr := pl_frame p).
  pose proof (plain_slots_bounded (rplain_keys reg fr) nm_empty nm_empty 0
    (allocated_locals p reg Locals) ltac:(lia) eq_refl Empty) as Plain.
  unfold cx, build_rctx. fold fr reg.
  destruct (fold_left plain_slot (rplain_keys reg fr) (nm_empty, nm_empty, 0))
    as [[slots1 locals] used].
  destruct Plain as [Nonneg [Align Slots]].
  set (saved := collect_used_cs_acc callee_saved_hregs (ZMap.elements rm) nil).
  rewrite RegsProof.place_callee_saves_spec.
  set (plain := used + eight * Z.of_nat (List.length saved)).
  set (base := plain + sixteen + eight * Zlength (fr_roots fr)).
  assert (Base : 0 <= used <= plain /\ plain <= base - 16).
  { unfold base, plain, sixteen, eight. rewrite Zlength_correct. lia. }
  assert (Aligned : plain mod 8 = 0).
  { unfold plain, eight. rewrite Z.add_mod, Z.mul_mod, Align by lia. reflexivity. }
  pose proof (bounded_by_weaken _ used (base - 16) ltac:(lia) Slots) as Below.
  pose proof (lower_slots_bounded (fr_roots fr) base plain slots1 0
    ltac:(lia) Aligned ltac:(lia) ltac:(unfold base, sixteen, eight; lia) Below) as Roots.
  destruct (fold_left (lower_slot base) (fr_roots fr) (slots1, 0)) as [slots2 idx].
  cbn [fst] in Roots.
  pose proof (RegsProof.add_alias_slots_bounds (fr_aliases fr) slots2 slots2
    (fun off => 8 <= off <= base - 16 /\ off mod 8 = 0) Roots Roots) as Bound.
  pose proof (round16_bounds base) as Rounded.
  unfold slots_laid_out, origin_layout, slot.
  cbn [rc_cx cx_base cx_size cx_slots].
  split.
  - intros k off Find. specialize (Bound (key_term k) off Find). cbn beta in Bound. lia.
  - split; [lia|]. intros k off Find. specialize (Bound (key_term k) off Find). cbn beta in Bound. lia.
Qed.
