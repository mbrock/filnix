(** The first trip visits all the addresses that
    later trips will use. If any word lacks storage,
    execution stops on that first trip. The machine
    has completed exactly the preceding moves and
    attempted one more. *)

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
  Amd64CopyLoop Amd64CopyEvidence Amd64MoveRegisters
  Amd64EmitReuse Amd64MovesRun Amd64MovesFault Amd64CopyData.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition copy_fault code w rt hs prefix m v tr :=
  let pc := S (turn_pc prefix) in
  (exists tick, fault_prefix rt hs copy_entry code (initial w) tick pc v tr) /\
  nth_error code pc = Some (data_line (direction m) HR10) /\
  get_reg S64 RAX v = move_address w m /\
  observe_payload code pc v = [move_event w m] /\
  (payload_image w (objects w) (initial w) -> payload_image w (move_after w prefix) v) /\
  payload_trace code (initial w) tr = map (move_event w) prefix /\
  ordered_attempts rt hs copy_entry code (initial w) (map (move_event w) (prefix ++ [m])).

Lemma copy_missing_lines n ms prefix m rest :
  ms = prefix ++ m :: rest ->
  placed (copy_listing n ms) (turn_pc prefix) (copy_lines m).
Proof.
  intro Split. pose proof (moves_at n ms) as Lines.
  rewrite Split, flat_map_app in Lines. apply placed_append in Lines as (_ & Tail).
  cbn [flat_map] in Tail. apply placed_append in Tail as (At & _).
  now rewrite Split.
Qed.

Theorem run_copy_fault n s d ms w rt hs prefix m :
  let body := moves s d ms in
  let code := copy_listing n body in
  checked_copy n body w rt -> copy_linked rt ->
  buffer_check n w = Some ok -> Forall (fits_move n) body ->
  first_missing w body prefix m ->
  exists v tr, copy_fault code w rt hs prefix m v tr.
Proof.
  intros body code Checked Linked Grant All ((rest & Split) & Mapped & Missing).
  pose proof (copy_frame_fits _ (checked_layout _ _ _ _ Checked)) as Layout.
  pose proof (checked_span _ _ _ _ Checked) as Size.
  destruct (copy_enter _ _ _ _ hs Checked Linked) as (u & Start & Same & _).
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Start (copy_begin n body w rt hs)) as Seen.
  set (image := payload_image w (objects w) (initial w)).
  destruct (copy_to_prefix _ _ _ _ _ _ _ image (objects w) _ _ Checked Seen Grant All
    Split Mapped (fun H => image_initial _ _ H Same)) as (k & t & seed & Path & _ & Before).
  destruct (copy_missing_lines n _ _ _ _ Split) as (Lea & Data & _).
  rewrite Split in All. apply Forall_app in All as (_ & Tail).
  destruct (home_prepare rt hs code k _ n image w HRbx HR10 _ _ m Lea Layout Grant ltac:(lia)
    (Forall_inv Tail) Before) as (v & Last & (Map & _ & Effect) & Addr & Kept).
  pose proof (walk_before Start (walk_after Path Last)) as History.
  destruct (walk_fault rt hs copy_entry code (initial w) 5 _ _ _ _ _ _
    (copy_unique n body) (proj1 (copy_at_front n body)) History Data
    (decode_data _ _) (home_fault_step _ _ _ _ _ _ Map Addr Missing))
    as (tr & Fault & Events & Pending).
  rewrite (home_observe _ _ _ _ Addr) in Pending.
  exists v,tr. split; [now exists (S k)|].
  split; [exact Data|]. split; [exact Addr|]. split; [exact Pending|].
  split.
  - intro Track. pose proof (proj2 (Effect Track)) as After.
    rewrite <- (move_prefix_memory _ seed s d ms prefix _ Split). exact After.
  - split; [exact Events|]. destruct Fault as (_ & _ & _ & _ & _ & _ & Order).
    rewrite Events, Pending in Order. now rewrite map_app.
Qed.
