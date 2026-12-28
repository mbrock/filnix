(** A successful guard can lead to a word
    that lacks storage in the native machine.
    We identify the first such attempt. The
    failed operand contributes to the list of
    attempts and the preceding read, if any,
    contributes to the completed trace. *)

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
  Amd64CopyStart Amd64CountedNative Amd64FipStoreExit Amd64Overlay Amd64RelayFuse
  Amd64RelayLayout Amd64RelayBody Amd64RelayCode Amd64RelayEntry Amd64RelayGuard
  Amd64RelayPositions Amd64RelayPrepared Amd64RelayStart Amd64BufferImage
  Amd64EmitSpan Amd64BufferGuard Amd64PatchBody Amd64PatchCode Amd64Access Amd64NativeHeap
  Amd64TwinValid Amd64RelayPermission Amd64RelayCaller Amd64RelayBranch Amd64MoveRegisters
  Regs Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64MovesIR Amd64CopyTrips Amd64RelayData Amd64CopyPoll Amd64MovesFault Amd64RelayTrips.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition relay_fault code w rt hs pc prefix m :=
  move_missing w m /\
  nth_error code pc = Some (data_line (direction m) HR10) /\
  exists tick v tr, fault_prefix rt hs copy_entry code (initial w) tick pc v tr /\
    get_reg S64 RAX v = move_address w m /\ same_payload w v /\
    observe_payload code pc v = [move_event w m] /\
    payload_trace code (initial w) tr = map (move_event w) prefix /\
    ordered_attempts rt hs copy_entry code (initial w) (map (move_event w) (prefix ++ [m])).

Lemma relay_failed_move inline d side ws w rt hs tick pc v prefix m :
  let code := relay_listing inline d side ws in
  checked_relay inline d side ws w rt ->
  walk rt hs code 0 5 (initial w) (map (move_event w) prefix) tick pc v ->
  nth_error code pc = Some (data_line (direction m) HR10) ->
  get_reg S64 RAX v = move_address w m -> same_payload w v -> move_missing w m ->
  relay_fault code w rt hs pc prefix m.
Proof.
  intros code Checked History Here Addr Same Missing.
  assert (Map : mapped v = mapped (initial w)).
  { exact (prepared_map _ _ _ _ _ _ _ _ _ (relay_prepared _ _ _ _ _ _ Checked)
      (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ History (relay_begin inline d side ws w rt hs))). }
  destruct (walk_fault rt hs copy_entry code (initial w) 5 _ _ _ _ _ _
    (relay_unique inline d side ws) (proj1 (relay_at_front inline d side ws)) History Here
    (decode_data _ _) (home_fault_step _ _ _ _ _ _ Map Addr Missing))
    as (tr & Fault & Events & Pending).
  rewrite (home_observe _ _ _ _ Addr) in Pending.
  split; [exact Missing|]. split; [exact Here|].
  exists tick,v,tr. split; [exact Fault|]. split; [exact Addr|]. split; [exact Same|].
  split; [exact Pending|]. split; [exact Events|].
  destruct Fault as (_ & _ & _ & _ & _ & _ & Order).
  rewrite Events, Pending in Order. now rewrite map_app.
Qed.

Theorem relay_load_fault inline d side ws w rt hs :
  checked_relay inline d side ws w rt -> copy_linked rt ->
  relay_check_read w = Some ok -> move_missing w relay_fetch ->
  relay_fault (relay_listing inline d side ws) w rt hs 37 [] relay_fetch.
Proof.
  intros Checked Linked Load Missing.
  destruct (relay_enter _ _ _ _ _ _ hs Checked Linked) as (u & Start & Same & _).
  assert (Pass : access_decision (relay_check_read w) = Some true) by now rewrite Load.
  destruct (relay_read_branch _ _ _ _ _ _ _ _ _ _ Checked
    (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start (relay_begin inline d side ws w rt hs)) Pass)
    as (k & v & Test & Bytes & _ & Addr & Root).
  destruct (relay_guard_positions inline d side ws) as (_ & Here & _).
  rewrite <- fetch_address in Addr.
  exact (relay_failed_move _ _ _ _ _ _ _ k 37 v [] relay_fetch Checked
    (walk_before Start Test) Here Addr (payload_then _ _ _ _ Same Bytes) Missing).
Qed.

Theorem relay_store_fault inline d side ws w rt hs :
  checked_relay inline d side ws w rt -> copy_linked rt -> relay_inv w d ->
  move_mapped w relay_fetch -> move_missing w (relay_send d) ->
  relay_fault (relay_listing inline d side ws) w rt hs
    (send_pc inline side) [relay_fetch] (relay_send d).
Proof.
  intros Checked Linked Grant Source Missing.
  destruct (relay_enter _ _ _ _ _ _ hs Checked Linked) as (u & Start & Same & _).
  assert (Pass : access_decision (relay_check_write w d) = Some true).
  { unfold relay_check_write. now rewrite (relay_store_ok _ _ _ Grant). }
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start
    (relay_begin inline d side ws w rt hs)) as Seen.
  destruct (relay_to_store _ _ _ _ _ _ _ _ _ False (objects w) _ Checked Seen
    (relay_load_ok _ _ _ Grant) Source (fun H => False_rect _ H) Pass)
    as (k & v & Test & Bytes & _ & _ & _ & Addr & Root).
  destruct (relay_guard_positions inline d side ws) as (_ & _ & _ & Here).
  rewrite (relay_shift_ok w d (checked_offset _ _ _ _ _ _ Checked) Grant) in Addr.
  exact (relay_failed_move _ _ _ _ _ _ _ k (send_pc inline side) v [relay_fetch]
    (relay_send d) Checked (walk_before Start Test) Here Addr
    (payload_then _ _ _ _ Same Bytes) Missing).
Qed.
