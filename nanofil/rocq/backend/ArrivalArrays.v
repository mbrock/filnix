(** The collector reads each array slot in a new [[frame]] before the
    callee can fill it. We show that the prologue cleared every slot
    and that each read stays inside the public caller's stack. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Asm
  Amd64Survives Amd64StaticUsesLines Amd64Step Gimso SelectTerms SelectRep SelectRuntime
  SelectMap SelectMapOrigin SelectInstall SelectMapEntry SelectReturn SelectAuxLayout SelectAuxIndex
  SelectAuxRow SelectLocalState SelectLocalInit.
Local Open Scope Z_scope.
From Backend Require PacketRoot.
From Backend Require Import SelectAuxEntry.

Lemma stack_array_word_by c v q : let s := call_machine c in inline_space c ->
  (tls s+24 <= limit s-stack_slack \/ stack s+8 <= tls s) ->
  limit s-stack_slack <= q -> q+8 <= stack s -> 0 <= q -> q mod 8 = 0 -> accessible S64 q v = true ->
  aux_readable v q /\ aux_apart (tls s) q /\ forall x, q <= x < q+8 -> reserved s x \/ outer_word s x.
Proof.
  intros s Ready Sep Low High Pos Align Read. pose proof (get_reg_range S64 RSP s) as Bound.
  change (0 <= stack s < 2^64) in Bound. split.
  { split; [exact Pos|]. split; [exact (Z.le_trans _ _ _ High (Z.lt_le_incl _ _ (proj2 Bound)))|now split]. }
  split; [split; [lia|]|intros; left; left; lia].
  intros x X Buffer. apply (proj2 (proj2 Ready x Buffer)). fold s. lia.
Qed.

Definition stack_array_word w md c v q ready :=
  stack_array_word_by c v q (PacketRoot.Generic.initial_cc w md c ready).

(** The entry image tells us which stack words the prologue cleared. *)
Lemma entry_arrays_by w c K m f pl rc rt inner im src v o :
  let s := call_machine inner in let base := call_machine c in
  inline_space c -> (tls base+24 <= limit base-stack_slack \/ stack base+8 <= tls base) ->
  stack s <= stack base -> limit s = limit base -> stack s mod 16 = 8 ->
  exit_area rc s v -> agrees rt rc inner im v -> check_entry_slots rc pl im src = true ->
  rc_framed rc = true -> SelectMapOrigin.loaded w v o (entry_plan f pl) ->
  array_row w base K m v (frame_link rc s) o.
Proof.
  intros s base Ready Sep High Limit Align Area Image Test F (_ & _ & _ & _ & Total & Sites & Locals).
  unfold array_row,aux_index. rewrite Total,Sites,Locals. unfold entry_plan,share_param_lowers.
  destruct (shared_flights f); cbn [pl_frame fr_roots pl_sites pl_nlocals].
  all: split; [intros; exact (direct_count _ _ _ _ _ _ Area Test F)|]; intros i (_ & Size & Range);
    destruct (fresh_slot _ _ _ _ _ _ _ i Image Test F ltac:(lia) Range) as [Good Zero];
    set (d := cx_base (rc_cx rc)-16-8*i) in *;
    replace (frame_link rc s+16+8*i) with (at_slot s d) by (unfold frame_link,at_slot,d; lia);
    change (word_at v (at_slot s d) = 0) in Zero;
    unfold slot_test in Good; rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Good;
    pose proof (exit_low _ _ _ Area); pose proof (exit_limit _ _ _ Area);
    assert (Read : accessible S64 (at_slot s d) v = true) by (apply (exit_map _ _ _ Area); left; unfold at_slot; lia);
    pose proof (Z.div_mod (stack s) 16 ltac:(lia)); pose proof (Z.div_mod d 8 ltac:(lia));
    destruct (stack_array_word_by c v (at_slot s d) Ready Sep ltac:(unfold stack_slack,at_slot,base,s in *; lia)
      ltac:(unfold at_slot,base,s in *; lia) ltac:(unfold at_slot,s in *; lia)
      ltac:(apply Z.mod_divide; [lia|exists (2*(stack s/16)-d/8); unfold at_slot; lia]) Read) as [Word Safe];
    split; [split; [exact Word|now left]|]; split; [intros q [->|[Bad _]]; [exact Safe|contradiction]|contradiction].
Qed.

Definition entry_arrays w md c K m f pl rc rt inner im src v o ready :=
  entry_arrays_by w c K m f pl rc rt inner im src v o (PacketRoot.Generic.initial_cc w md c ready).
