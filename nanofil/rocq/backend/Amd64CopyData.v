(** The same transfer proof handles the registers
    in the loop and the ones in a straight sequence
    of moves. The loop keeps the pointer in RBX and
    the current word in R10. A trip leaves the
    counter in R12 until the last move has finished. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64Poll Amd64EmitPrepared Amd64EmitPrivate Amd64EmitAttempts.
From Backend Require Import Amd64WordMoves Amd64CopyBody Amd64CopyCode Amd64CopyEntry
  Amd64CopyBackedge Amd64CopyPositions Amd64BufferCaller Amd64CopyCaller Amd64EmitResume
  Amd64PatchBody Amd64EmitLinear Amd64EmitSpan Amd64BufferGuard Amd64CopyGuard Amd64CopyStart
  Regs Amd64PatchCode Amd64MovesFuse Amd64MovesIR Amd64BufferImage Amd64CopyBranch
  Amd64CopyLoop Amd64CopyEvidence Amd64MoveRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition trip_state track w := home_state track w HRbx HR10.

Lemma copy_to_moves n ms w rt hs tick v (track : Prop) memory :
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick 24 v ->
  buffer_check n w = Some ok ->
  (track -> payload_image w memory v) ->
  exists k t seed,
    walk rt hs (copy_listing n ms) tick 24 v [] k 37 t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    trip_state track w (BufferState memory seed) t.
Proof.
  intros Checked Seen Grant Image.
  assert (Decision : access_decision (buffer_check n w) = Some true) by now rewrite Grant.
  destruct (copy_test _ _ _ _ _ _ _ _ Checked Seen Decision)
    as (k & t & Front & Same & Count & Base & _).
  exists k,t,(get_reg S64 R10 t).
  split; [exact Front|]. split; [exact Count|]. split.
  - exact (prepared_map _ _ _ _ _ _ _ _ _ (copy_prepared _ _ _ _ Checked)
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Front Seen)).
  - split; [exact Base|]. intro Track. split.
    + symmetry. apply wrap_small, get_reg_range.
    + intros x Cell. rewrite (Same _ Cell). now apply Image.
Qed.

Lemma copy_to_prefix n ms w rt hs tick v (track : Prop) memory prefix rest :
  checked_copy n ms w rt -> copy_seen n ms w rt hs tick 24 v ->
  buffer_check n w = Some ok -> Forall (fits_move n) ms ->
  ms = prefix ++ rest -> Forall (move_mapped w) prefix ->
  (track -> payload_image w memory v) ->
  exists k t seed,
    walk rt hs (copy_listing n ms) tick 24 v (map (move_event w) prefix) k (turn_pc prefix) t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    trip_state track w (move_all (buffer_base w) (BufferState memory seed) prefix) t.
Proof.
  intros Checked Seen Grant All Split Mapped Image.
  pose proof (copy_frame_fits _ (checked_layout _ _ _ _ Checked)) as Layout.
  pose proof (checked_span _ _ _ _ Checked) as Size.
  destruct (copy_to_moves _ _ _ _ _ _ _ _ _ Checked Seen Grant Image)
    as (j & u & seed & Front & Count & Ready).
  rewrite Split in All. apply Forall_app in All as (Good & _).
  assert (At : placed (copy_listing n ms) 37 (flat_map copy_lines prefix)).
  { pose proof (moves_at n ms) as Lines. rewrite Split, flat_map_app in Lines.
    apply placed_append in Lines as (First & _). now rewrite Split. }
  destruct (walk_home_moves rt hs _ j 37 n track w HRbx HR10 _ _ prefix
    At ltac:(discriminate) Layout Grant ltac:(lia) Good Mapped Ready)
    as (k & t & Walk & After & Kept).
  exists k,t,seed. split; [exact (walk_before Front Walk)|]. split; [|exact After].
  now rewrite (Kept R12 ltac:(discriminate) ltac:(discriminate)).
Qed.

Theorem copy_data n s d ms w rt hs tick v (track : Prop) memory :
  let body := moves s d ms in
  checked_copy n body w rt -> copy_seen n body w rt hs tick 24 v ->
  buffer_check n w = Some ok -> Forall (fits_move n) body -> Forall (move_mapped w) body ->
  (track -> payload_image w memory v) ->
  exists k t, walk rt hs (copy_listing n body) tick 24 v
      (map (move_event w) body) k (turn_pc body) t /\
    get_reg S64 R12 t = get_reg S64 R12 v /\
    (track -> payload_image w (moved_memory (buffer_base w) memory body) t).
Proof.
  intros body Checked Seen Grant All Mapped Image.
  destruct (copy_to_prefix _ _ _ _ _ _ _ _ _ body [] Checked Seen Grant All
    (eq_sym (app_nil_r _)) Mapped Image)
    as (k & t & seed & Walk & Count & _ & _ & Data).
  exists k,t. split; [exact Walk|]. split; [exact Count|].
  intro Track. exact (proj2 (Data Track)).
Qed.
