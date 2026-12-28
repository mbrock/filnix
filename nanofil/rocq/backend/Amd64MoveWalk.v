(** We run a word move as two instructions. The first
    computes the address and the second reads or writes
    eight bytes. The event records the address in the
    machine, which we prove equals the requested offset
    from the caller's pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Regs Amd64AuditWorld Amd64AuditArea
  Amd64AuditEffect Amd64AuditAccess Amd64ReadbackCheck Amd64LocationEntry
  Amd64CursorProgress Amd64EmitReuse Amd64EmitLinear Amd64EmitWalk Amd64PatchCode
  Amd64WordMoves Amd64MovesFuse Amd64MovesCode Amd64MovesIR
  Amd64BufferCaller Amd64BufferImage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition move_match w st v :=
  byte_frame w v /\
  get_reg S64 R10 v = buffer_base w /\
  get_reg S64 R11 v = wrap S64 (buffer_word st) /\
  payload_image w (buffer_mem st) v.

Definition move_event w m := Access (move_address w m) 8 (direction m).
Definition move_mapped w m := accessible S64 (move_address w m) (initial w) = true.

Lemma buffer_lea rt (hs : nat -> nat -> havoc) code tick pc w v d :
  nth_error code pc = Some (address_line HR10 d) ->
  -2147483648 <= d <= 2147483647 ->
  0 <= buffer_base w + d < size_modulus S64 ->
  get_reg S64 R10 v = buffer_base w ->
  walk rt hs code tick pc v [] (S tick) (S pc) (set_reg S64 RAX (buffer_base w + d) v).
Proof.
  intros At Signed Range Base.
  assert (Fits : fits_signed S32 d = true).
  { change ((-2147483648 <=? d) && (d <? 2147483648) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. lia. }
  eapply walk_silent; [exact At|exact (decode_home _ _ Fits)| |reflexivity].
  change (Some (Continue None,set_reg S64 RAX (wrap S64 (get_reg S64 R10 v + d)) v) =
          Some (Continue None,set_reg S64 RAX (buffer_base w + d) v)).
  now rewrite Base, wrap_small.
Qed.

Lemma move_prepare rt hs code tick pc n w st v m :
  nth_error code pc = Some (address_line HR10 (displacement m)) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> move_match w st v ->
  exists u, walk rt hs code tick pc v [] (S tick) (S pc) u /\
    move_match w st u /\ get_reg S64 RAX u = move_address w m.
Proof.
  intros At Layout Grant Size Fits (Frame & Base & Word & Image).
  pose proof (move_address_range _ _ _ Layout Grant Fits) as Bounds.
  assert (Range : 0 <= move_address w m < size_modulus S64) by lia.
  exists (set_reg S64 RAX (move_address w m) v).
  split; [exact (buffer_lea _ _ _ _ _ _ _ _ At (move_disp _ _ Size Fits) Range Base)|].
  split; [exact (conj Frame (conj Base (conj Word Image)))|].
  rewrite get_set_reg_same by reflexivity. now apply wrap_small.
Qed.


Lemma move_observe w u m :
  get_reg S64 RAX u = move_address w m ->
  payload_events (data_op (direction m) HR11) u = [move_event w m].
Proof.
  intro Addr. unfold move_event.
  destruct (direction m); cbn [data_op payload_events touches ordinary_footprint];
    now rewrite base_operand, Addr.
Qed.

Lemma move_transfer rt h n w st u m :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  fits_move n m -> move_match w st u -> get_reg S64 RAX u = move_address w m ->
  move_mapped w m ->
  exists v, audit_step rt h (data_op (direction m) HR11) u = Some (Continue None,v) /\
    move_match w (move_at (buffer_base w) st m) v.
Proof.
  intros Layout Grant Fits (Frame & Base & Word & Image) Addr Present.
  assert (Mapped : accessible S64 (move_address w m) u = true).
  { unfold accessible. rewrite (proj1 Frame). exact Present. }
  unfold move_at. fold (move_address w m).
  destruct (direction m);
    cbn [data_op audit_step step]; rewrite base_operand, Addr, Mapped.
  - eexists. split; [reflexivity|]. split; [exact Frame|].
    split; [exact Base|]. split; [|exact Image].
    rewrite get_set_reg_same by reflexivity.
    rewrite (image_read _ _ _ S64 (move_address w m) Image (move_cells _ _ _ Layout Grant Fits)).
    reflexivity.
  - change (Amd64AllocatedHome.home_register HR11) with R11. rewrite Word. eexists. split; [reflexivity|].
    split; [exact Frame|]. split; [exact Base|]. split; [exact Word|].
    refine (image_write w (buffer_mem st) u _ S64 (move_address w m)
      (wrap S64 (buffer_word st)) Image _). reflexivity.
Qed.


(** ## Sequences of moves

    Each load establishes what the temporary contains.
    A store uses that value and leaves it available for
    later stores. A load that follows a store can read
    some or all of the bytes it wrote. *)

Lemma walk_move rt hs code tick pc n w st v m :
  placed code pc (move_lines m) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> move_mapped w m ->
  move_match w st v ->
  exists t, walk rt hs code tick pc v [move_event w m] (S (S tick)) (S (S pc)) t /\
    move_match w (move_at (buffer_base w) st m) t.
Proof.
  intros (Lea & Data & _) Layout Grant Size Fits Mapped Before.
  destruct (move_prepare rt hs code tick pc n w st v m Lea Layout Grant Size Fits Before)
    as (u & Start & Ready & Addr).
  destruct (move_transfer rt (hs (S tick) (S pc)) _ _ _ _ _
    Layout Grant Fits Ready Addr Mapped) as (t & Step & After).
  exists t. split; [|exact After]. rewrite <- (move_observe _ _ _ Addr).
  exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start
    (walk_instruction rt hs code (S tick) (S pc) u _ _ _ _ _ Data
      (decode_data _ _) Step eq_refl)).
Qed.

Theorem walk_moves rt hs code tick pc n w st v ms :
  placed code pc (flat_map move_lines ms) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> Forall (fits_move n) ms -> Forall (move_mapped w) ms ->
  move_match w st v ->
  exists k t, walk rt hs code tick pc v (map (move_event w) ms) k
    (pc + List.length (flat_map move_lines ms)) t /\
    move_match w (move_all (buffer_base w) st ms) t.
Proof.
  intros At Layout Grant Size Good. revert tick pc st v At.
  induction Good as [|m ms Fits Rest IH]; intros tick pc st v At Mapped Before.
  - exists tick,v. cbn [map flat_map List.length].
    rewrite Nat.add_0_r. split; [constructor|exact Before].
  - apply Forall_cons_iff in Mapped as (Mapped & More).
    cbn [flat_map] in At. apply placed_append in At as (First & Later).
    destruct (walk_move rt hs _ tick _ _ _ _ _ _ First Layout Grant Size Fits Mapped Before)
      as (u & Start & Ready).
    rewrite Nat.add_comm in Later.
    destruct (IH (S (S tick)) _ _ _ Later More Ready) as (k & t & Path & After).
    exists k,t. split; [|exact After].
    cbn [flat_map]. rewrite length_app, Nat.add_assoc, (Nat.add_comm pc).
    exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path).
Qed.
