(** We prove exactly which operations can reach any
    object in the heap. This includes the instruction
    that would fault if a page were missing. The proof
    uses the actual address range, even if an instruction
    names a register normally reserved for the stack. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditABI Amd64AuditABIRun Amd64AuditArea
  Amd64Readback Amd64ReadbackRun Amd64ReadbackTrace Amd64ReadbackMemory
  Amd64ByteFamily Amd64ByteCertificate Amd64ByteSource Amd64ReadbackByte
  Amd64ByteIR Amd64ByteIRResult Amd64ByteIRCaller Amd64ByteIRSource
  Amd64AuditDecode Amd64AuditEffect Amd64AuditPermit Amd64AuditAccess
  Amd64ReadbackCheck Amd64ReadbackStep Amd64LocationPermission Amd64ByteAgreement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition reaches_object w v addr width :=
  exists x, payload_cell w x /\
    effective_address addr v <= x < effective_address addr v + width.

Lemma readback_alignment q w value v pre op post addr width need :
  readback_row q w value v pre op post ->
  touches op = Operand addr width need -> area_of addr = Payload ->
  alignment_of op = 1.
Proof.
  intros Row Touch Payload.
  destruct Row; try reflexivity;
    exfalso; refine (auxiliary_apart _ _ _ _ _ Touch Payload); eauto using rb_away_auxiliary.
Qed.

Definition requested_operand w d v addr width need :=
  match need with
  | Write => width = 8 /\ effective_address addr v = byte_base w
  | Read => width = 1 /\ effective_address addr v = byte_base w + d
  end.

(** ## The address and the original grant

    The ABI table identifies an object access and supplies
    the authority used by the store. A later byte load must
    also carry the evidence of the original store. *)

Theorem validated_byte_attempt depth literal n d code cx table phases w rt hs tick pc v
    name suffix args op addr width need :
  check_readback (CallBounds depth [RCX]) code byte_entry cx (Readback RDX d literal) (wrap S64 n)
    table phases = true ->
  well_placed (CallBounds depth [RCX]) w -> poll_contract (CallBounds depth [RCX]) w rt ->
  arrives rt hs byte_entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width need -> reaches_object w v addr width ->
  area_of addr = Payload /\ argument_can_store w /\
  requested_operand w d v addr width need /\
  exists tr, prefix_at rt hs byte_entry code (initial w) tick pc v tr /\
    payload_trace code (initial w) tr = match need with
    | Write => []
    | Read => [Access (byte_base w) 8 Write]
    end.
Proof.
  intros Checked Layout Poll Seen At Decode Touch (x & Cell & Overlap).
  destruct (readback_sound _ _ _ _ _ _ _ _ Checked) as [_ Spec].
  pose proof Checked as Headers. unfold check_readback in Headers.
  apply andb_true_iff in Headers as [Both _]. apply andb_true_iff in Both as [Table _].
  pose proof (abi_table_areas _ _ _ _ _ Table _ _ _ Layout Poll
    _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch) as Area.
  destruct (payload_area _ _ _ _ _ _ _ _ Layout Area Cell Overlap) as [Payload Granted].
  split; [exact Payload|].
  pose proof (readback_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll
    Seen At Decode Touch Payload) as Prefix.
  pose proof (readback_payload _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Spec Layout Poll
    Seen At Decode Touch Payload) as AccessAt.
  destruct need.
  - destruct AccessAt as (Width & Address & Stored & _).
    exact (conj (checked_store_grant _ _ _ _ _ _ Stored) (conj (conj Width Address) Prefix)).
  - destruct (Spec w rt hs Layout Poll tick pc v name suffix args Seen At)
      as (pre & found & post & Got & _ & Row & _).
    rewrite Decode in Got. injection Got as <-.
    destruct AccessAt as [Width Address].
    rewrite (readback_alignment _ _ _ _ _ _ _ _ _ _ Row Touch Payload), Width, Address in Granted.
    destruct Granted as (root & reg & Member & _ & _ & _ & Grant).
    change (In root [RCX]) in Member. destruct Member as [<-|[]].
    exact (conj Grant (conj (conj Width Address) Prefix)).
Qed.

(** ## Ordinary output and rejected pointers

    We discharge the checking premise for the two-block
    source. If the IR rejects the write, the machine cannot
    attempt even a read of an object byte, irrespective of
    whether the page is mapped. *)

Definition exact_attempts d code w rt hs :=
  forall tick pc v name suffix args op addr width need,
    arrives rt hs byte_entry code (initial w) tick pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    audit_decode (Ins name suffix args) = Some op ->
    touches op = Operand addr width need -> reaches_object w v addr width ->
    area_of addr = Payload /\ argument_can_store w /\
    requested_operand w d v addr width need /\
    exists tr, prefix_at rt hs byte_entry code (initial w) tick pc v tr /\
      payload_trace code (initial w) tr = match need with
      | Write => []
      | Read => [Access (byte_base w) 8 Write]
      end.

Definition no_object_attempt code w rt hs :=
  forall tick pc v name suffix args op addr width need,
    arrives rt hs byte_entry code (initial w) tick pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    audit_decode (Ins name suffix args) = Some op ->
    touches op = Operand addr width need -> ~ reaches_object w v addr width.

Theorem compiled_byte_attempts n d w rt hs :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  exact_attempts d (byte_code n d) w rt hs.
Proof.
  intros Range Layout Poll tick pc v name suffix args op addr width need.
  exact (validated_byte_attempt 72 27 n d _ _ _ _ w rt hs tick pc v name suffix args op addr width need
    (byte_result_checked n d Range) Layout Poll).
Qed.

Theorem denied_byte_attempts n d w rt hs reason :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  caller_check w = Some (RTrap reason) ->
  no_object_attempt (byte_code n d) w rt hs.
Proof.
  intros Range Layout Poll Denied tick pc v name suffix args op addr width need
    Seen At Decode Touch Overlap.
  destruct (compiled_byte_attempts _ _ _ _ _ Range Layout Poll
    _ _ _ _ _ _ _ _ _ _ Seen At Decode Touch Overlap) as [_ [Permitted _]].
  change (caller_check w = Some ok) in Permitted. congruence.
Qed.
