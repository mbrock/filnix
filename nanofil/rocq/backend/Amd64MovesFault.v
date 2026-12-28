(** Permission to access a word does not tell us whether
    all its bytes are mapped. We find the first unavailable
    operand and prove that the machine stops there. The
    preceding stores have taken effect and the pending
    access has not changed memory. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Validate.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Regs Amd64AuditWorld Amd64AuditArea
  Amd64AuditEffect Amd64AuditAccess Amd64ReadbackCheck Amd64LocationEntry
  Amd64CursorProgress Amd64EmitReuse Amd64EmitLinear Amd64EmitWalk Amd64PatchCode
  Amd64WordMoves Amd64MovesFuse Amd64MovesCode Amd64MovesIR
  Amd64BufferCaller Amd64BufferImage.
From Backend Require Import Amd64Checks Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun
  Amd64PatchBody Amd64PatchStore Amd64EmitBuffer Amd64BufferEntry Amd64BufferGuard
  Amd64BufferExit Amd64BufferReport Amd64MovesSupport Amd64MovesCertificate
  Amd64MoveWalk Amd64ByteDenial Amd64LocationReporter.
From Backend Require Import Amd64EmitAttempts Amd64MovesRun Amd64MovesReflect.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition move_missing w m :=
  accessible S64 (move_address w m) (initial w) = false.

Definition first_missing w ms prefix m :=
  (exists rest, ms = prefix ++ m :: rest) /\
  Forall (move_mapped w) prefix /\ move_missing w m.

Lemma mapped_or_missing w ms :
  Forall (move_mapped w) ms \/ exists prefix m, first_missing w ms prefix m.
Proof.
  induction ms as [|m ms IH]; [left; constructor|].
  destruct (accessible S64 (move_address w m) (initial w)) eqn:Here.
  - destruct IH as [All|(prefix & bad & (rest & ->) & Mapped & Missing)].
    + left. now constructor.
    + right. exists (m :: prefix),bad. split; [now exists rest|].
      split; [now constructor|exact Missing].
  - right. exists [],m. split; [now exists ms|]. split; [constructor|exact Here].
Qed.

Lemma move_prefix_memory w seed s d ms prefix rest :
  moves s d ms = prefix ++ rest ->
  buffer_mem (move_all (buffer_base w) (move_start w seed) prefix) = move_after w prefix.
Proof.
  destruct prefix as [|first prefix]; [reflexivity|].
  unfold moves. cbn [app]. intro Eq. injection Eq as <- _. reflexivity.
Qed.

Lemma move_position n ms prefix m rest :
  ms = prefix ++ m :: rest ->
  placed (move_listing n ms) (move_pc n prefix) (move_lines m).
Proof.
  intro Split. pose proof (move_lines_placed n ms) as Lines.
  rewrite Split, flat_map_app in Lines.
  apply placed_append in Lines as (_ & Tail).
  cbn [flat_map] in Tail. apply placed_append in Tail as (At & _).
  now rewrite Split.
Qed.

Lemma home_fault_step tmp rt h w m v :
  mapped v = mapped (initial w) ->
  get_reg S64 RAX v = move_address w m ->
  move_missing w m ->
  audit_step rt h (data_op (direction m) tmp) v = None.
Proof.
  intros Map Addr Missing.
  assert (Absent : accessible S64 (move_address w m) v = false).
  { unfold accessible. rewrite Map. exact Missing. }
  destruct (direction m); cbn [data_op audit_step step];
    now rewrite base_operand, Addr, Absent.
Qed.


Lemma move_fault_step rt h w m v :
  mapped v = mapped (initial w) ->
  get_reg S64 RAX v = move_address w m ->
  move_missing w m ->
  audit_step rt h (data_op (direction m) HR11) v = None.
Proof. exact (home_fault_step HR11 rt h w m v). Qed.

(** ## Execution to the missing word

    The computed address is still available in the machine
    state at the fault. The history includes the failed
    attempt when we ask about attempts and excludes it when
    we ask which instructions completed. *)

Definition at_missing_move rt hs code w n prefix m v tr :=
  (exists tick, fault_prefix rt hs patch_entry code (initial w)
    tick (S (move_pc n prefix)) v tr) /\
  nth_error code (S (move_pc n prefix)) = Some (data_line (direction m) HR11) /\
  get_reg S64 RAX v = move_address w m /\
  observe_payload code (S (move_pc n prefix)) v = [move_event w m] /\
  payload_image w (move_after w prefix) v /\
  payload_trace code (initial w) tr = map (move_event w) prefix /\
  ordered_attempts rt hs patch_entry code (initial w) (map (move_event w) (prefix ++ [m])).

Theorem moves_fault n s d ms w rt hs prefix m :
  let code := move_listing n (moves s d ms) in
  valid (move_module n s d ms) = Some true -> n <= 2147483647 ->
  well_placed patch_bounds_abi w -> frame_ready 72 w ->
  poll_contract patch_bounds_abi w rt -> payload_image w (objects w) (initial w) ->
  buffer_check n w = Some ok ->
  first_missing w (moves s d ms) prefix m ->
  exists v tr, at_missing_move rt hs code w n prefix m v tr.
Proof.
  intros code Valid Size Layout Ready Poll Image Grant ((rest & Split) & Mapped & Missing).
  destruct (moves_prefix n s d ms w rt hs prefix (m :: rest)
    Valid Size Layout Ready Poll Image Grant Split Mapped)
    as (k & u & seed & Path & Before).
  destruct (move_position n _ _ _ _ Split) as (Lea & Data & _).
  destruct (moves_bounded _ _ _ _ Valid) as (_ & All).
  rewrite Split in All. apply Forall_app in All as (_ & Tail).
  destruct (move_prepare rt hs code k _ n w _ _ m Lea Layout Grant Size
    (Forall_inv Tail) Before) as (v & Start & ((Map & _) & _ & _ & After) & Addr).
  pose proof (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Start) as History.
  rewrite app_nil_r in History.
  destruct (walk_fault rt hs patch_entry code (initial w) 5 _ _ _ _ _ _
    (buffer_unique n _ (move_labels (moves s d ms)))
    (proj1 (buffer_prefix n (flat_map move_lines (moves s d ms)))) History Data
    (decode_data _ _) (move_fault_step _ _ _ _ _ Map Addr Missing))
    as (tr & Fault & Events & Pending).
  rewrite (move_observe _ _ _ Addr) in Pending.
  rewrite (move_prefix_memory _ _ _ _ _ _ _ Split) in After.
  exists v,tr. split; [now exists (S k)|].
  split; [exact Data|]. split; [exact Addr|]. split; [exact Pending|].
  split; [exact After|]. split; [exact Events|].
  destruct Fault as (_ & _ & _ & _ & _ & _ & Order).
  rewrite Events, Pending in Order. now rewrite map_app.
Qed.
