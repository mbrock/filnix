(** A local allocation replaces a zero in the [[frame]]'s stack map with a
    counted array. Its count and every entry occupy aligned words above
    the frame's last root. The collector can read the entire array. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Asm
  Amd64Survives Amd64StaticUsesLines Amd64Step Located LocatedAllocation Gimso SelectTerms
  SelectRep SelectRuntime SelectMap SelectMapOrigin SelectMapKeep SelectReturn SelectMoves
  SelectAuxRow SelectAuxPrivate SelectAuxEntry SelectLocalState SelectLocalInit SelectLocalRow SelectDriver SelectCopy SelectLocalHomes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma clear_word v a : (forall i, 0 <= i < 8 -> bytes v (a+i) mod 256 = 0) -> word_at v a = 0.
Proof.
  intro Clear. change (read_bytes (Z.to_nat 8) (bytes v) a = 0).
  assert (Go : forall n x, a <= x -> x + Z.of_nat n <= a+8 -> read_bytes n (bytes v) x = 0).
  { induction n as [|n IH]; intros x Low High; [reflexivity|].
    rewrite Nat2Z.inj_succ in High. cbn [read_bytes]. rewrite IH by lia.
    specialize (Clear (x-a) ltac:(lia)). replace (a+(x-a)) with x in Clear by lia. now rewrite Clear. }
  apply Go; lia.
Qed.

Theorem local_arrays w md c K ro f pl rc st locals cs b rest j m fuel s u v :
  let outer := call_machine c in let sy := module_symbols md in
  ready w md c -> validated md -> In (IFunc f) md -> lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> exit_area rc s v -> stack s mod 16 = 8 ->
  stack s <= stack outer /\ limit s = limit outer -> get_reg S64 RBP v = stack s - 8 ->
  (tls outer+24 <= limit outer-stack_slack \/ stack outer+8 <= tls outer) -> metadata_kept w u v ->
  headers f pl rc s u -> SelectLocalState.live w md c (at_inst f st locals cs b rest j m fuel) v ->
  local_homes w md c (at_inst f st locals cs b rest j m fuel) v K ro ->
  preserves_arrays w outer K m s f pl rc u v.
Proof.
  intros outer sy Ready Valid Fn Plan Ctx Area Align [Hi Lim] BP Sep Meta Heads State Homes F o Loaded Old.
  unfold SelectLocalState.live in State. rewrite BP in State.
  pose proof Loaded as (_ & _ & List & _ & Total & _).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & C).
  unfold array_row,aux_index. rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))).
  split; [exact (proj1 Old)|]. intros i I.
  destruct (array_name w md f pl rc s u o i Valid Fn Plan Ctx Heads F Loaded I)
    as (x & n & obj & root & Member & Test & X & Slot & _).
  rewrite Slot. destruct (checked_slots _ _ _ _ _ _ _ _ _ Test X Area) as (Count & Root & Cells).
  assert (Safe : forall d, slot_ok rc s v d -> aux_readable v (at_slot s d) /\
    aux_apart (tls outer) (at_slot s d) /\ forall y, at_slot s d <= y < at_slot s d+8 -> reserved outer y \/ outer_word outer y).
  { intros d [Range Al _ Low Limit Read _ _]. pose proof (Z.div_mod (stack s) 16 ltac:(lia)). pose proof (Z.div_mod d 8 ltac:(lia)).
    refine (stack_array_word w md c v _ Ready Sep _ _ Low _ Read); fold outer; unfold at_slot,stack_slack in *; try lia.
    apply Z.mod_divide; [lia|exists (2*(stack s/16)-d/8); lia]. }
  destruct (State ltac:(intro Bad; change (local_objects f = []) in Bad; now rewrite Bad in Member)) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
  destruct (All pl rc Plan Ctx x n Member) as [_ Data]. cbn [at_inst lc_frame lf_at remaining] in Data.
  destruct (existsb _ _) in Data.
  { pose proof (proj2 Data F obj root X) as Zero. change (word_at v (at_slot s root) = 0) in Zero.
    split; [split; [exact (proj1 (Safe _ Root))|now left]|].
    split; [intros q [->|[Bad _]]; [exact (proj2 (Safe _ Root))|contradiction]|contradiction]. }
  destruct Data as (base & At & _ & _ & _ & _ & _ & other & d & Obj & _ & R & Ptr & Size & _).
  specialize (Homes pl rc Plan Ctx F x n base obj root Member At Test X). rewrite BP in Homes.
  assert (Same : storage rc x = Some (other,d)) by (unfold storage; now rewrite Obj,R).
  rewrite X in Same. injection Same as <- <-.
  change (word_at v (at_slot s root) = at_slot s (ls_aux obj)) in Ptr.
  change (word_at v (at_slot s (ls_aux obj)) = ls_padded obj/8) in Size.
  pose proof (proj1 (outside_row _ _ _ _ _ _ _ s Valid Fn Plan Ctx X)) as Above.
  unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[[[_ Fits] _] _] _] _] _]. apply fits_signed_iff in Fits.
  change (-2147483648 <= ls_padded obj/8 < 2147483648) in Fits.
  assert (Addr : forall k, at_slot s (ls_aux obj)+8+8*k = at_slot s (ls_aux obj-8-8*k)) by (intros; unfold at_slot; lia).
  unfold array_slot,valid_aux,aux_locations. cbn zeta. rewrite Ptr,Size.
  split.
  - split; [exact (proj1 (Safe _ Root))|]. right. split; [right; now rewrite (proj1 (C 16 ltac:(auto))),Total|].
    split; [exact (proj1 (Safe _ Count))|]. split; [lia|]. intros k J. rewrite Addr. exact (proj1 (Safe _ (proj2 (Cells k J)))).
  - split.
    + intros q [->|[_ [->|(k & J & ->)]]]; [exact (proj2 (Safe _ Root))|exact (proj2 (Safe _ Count))|].
      rewrite Addr. exact (proj2 (Safe _ (proj2 (Cells k J)))).
    + intros _ k J. rewrite Addr. exact (classify_home _ _ _ _ _ _ _ (Homes k J)).
Qed.
