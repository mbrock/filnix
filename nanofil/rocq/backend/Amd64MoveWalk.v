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
From Backend Require Export Amd64MoveRegisters.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition move_match w st v :=
  byte_frame w v /\
  get_reg S64 R10 v = buffer_base w /\
  get_reg S64 R11 v = wrap S64 (buffer_word st) /\
  payload_image w (buffer_mem st) v.

Lemma match_homes w st v :
  move_match w st v -> home_state True w HR10 HR11 st v.
Proof. intros ([Map _] & Base & Word & Image). split; [exact Map|auto]. Qed.

Lemma homes_match w st st' v t :
  move_match w st v -> home_state True w HR10 HR11 st' t ->
  other_regs HR11 v t -> move_match w st' t.
Proof.
  intros [[_ Frame] _] (Map & Base & Data) Other.
  split; [|exact (conj Base (Data I))]. split; [exact Map|].
  now rewrite (Other RBP ltac:(discriminate) ltac:(discriminate)).
Qed.

Lemma buffer_lea rt (hs : nat -> nat -> havoc) code tick pc w v d :
  nth_error code pc = Some (address_line HR10 d) ->
  -2147483648 <= d <= 2147483647 ->
  0 <= buffer_base w + d < size_modulus S64 ->
  get_reg S64 R10 v = buffer_base w ->
  walk rt hs code tick pc v [] (S tick) (S pc) (set_reg S64 RAX (buffer_base w + d) v).
Proof.
  exact (home_lea rt hs code tick pc w v HR10 d).
Qed.

Lemma move_prepare rt hs code tick pc n w st v m :
  nth_error code pc = Some (address_line HR10 (displacement m)) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> move_match w st v ->
  exists u, walk rt hs code tick pc v [] (S tick) (S pc) u /\
    move_match w st u /\ get_reg S64 RAX u = move_address w m.
Proof.
  intros At Layout Grant Size Fits Before.
  destruct (home_prepare rt hs code tick pc n True w HR10 HR11 st v m
    At Layout Grant Size Fits (match_homes _ _ _ Before)) as (u & Walk & Ready & Addr & Kept).
  exists u. exact (conj Walk (conj (homes_match _ _ _ _ _ Before Ready Kept) Addr)).
Qed.


Lemma move_observe w u m :
  get_reg S64 RAX u = move_address w m ->
  payload_events (data_op (direction m) HR11) u = [move_event w m].
Proof.
  exact (home_observe HR11 w u m).
Qed.

Lemma move_transfer rt h n w st u m :
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  fits_move n m -> move_match w st u -> get_reg S64 RAX u = move_address w m ->
  move_mapped w m ->
  exists v, audit_step rt h (data_op (direction m) HR11) u = Some (Continue None,v) /\
    move_match w (move_at (buffer_base w) st m) v.
Proof.
  intros Layout Grant Fits Before Addr Mapped.
  destruct (home_transfer rt h n True w HR10 HR11 st u m ltac:(discriminate)
    Layout Grant Fits (match_homes _ _ _ Before) Addr Mapped) as (v & Step & After & Kept).
  exists v. exact (conj Step (homes_match _ _ _ _ _ Before After Kept)).
Qed.


(** ## Sequences of moves

    The straight-line emitter keeps the base in R10 and
    the word in R11. Neither register aliases the frame
    pointer, which the epilogue needs for the return. *)

Lemma walk_move rt hs code tick pc n w st v m :
  placed code pc (move_lines m) ->
  well_placed patch_bounds_abi w -> buffer_check n w = Some ok ->
  n <= 2147483647 -> fits_move n m -> move_mapped w m ->
  move_match w st v ->
  exists t, walk rt hs code tick pc v [move_event w m] (S (S tick)) (S (S pc)) t /\
    move_match w (move_at (buffer_base w) st m) t.
Proof.
  intros At Layout Grant Size Fits Mapped Before.
  destruct (walk_home_move rt hs code tick pc n True w HR10 HR11 st v m At ltac:(discriminate)
    Layout Grant Size Fits Mapped (match_homes _ _ _ Before)) as (t & Walk & After & Kept).
  exists t. exact (conj Walk (homes_match _ _ _ _ _ Before After Kept)).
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
  intros At Layout Grant Size Fits Mapped Before.
  destruct (walk_home_moves rt hs code tick pc n True w HR10 HR11 st v ms At ltac:(discriminate)
    Layout Grant Size Fits Mapped (match_homes _ _ _ Before)) as (k & t & Walk & After & Kept).
  exists k,t. exact (conj Walk (homes_match _ _ _ _ _ Before After Kept)).
Qed.
