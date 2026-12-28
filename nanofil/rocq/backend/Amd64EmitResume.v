(** The calling convention gives us two kinds of
    control transfers. A call to the poll helper hands
    control to the runtime. A return hands control
    back to the caller. In each case we use the
    certificate to recover the facts at the transfer. *)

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition resumes_poll a w rt location :=
  forall v, intact a w v ->
    get_reg S64 RDI v = thread w -> get_reg S64 RSI v = wrap S64 location ->
    exists t, call_helper rt poll_helper v = Some t.

Definition quiet_poll w rt :=
  forall v t, get_reg S64 RDI v = thread w ->
    call_helper rt poll_helper v = Some t -> keeps_payload w v t.

Theorem walk_call a code entry w rt hs tick pc v l location :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some (Invoke poll_helper) ->
  resumes_poll a w rt location -> get_reg S64 RSI v = wrap S64 location ->
  exists t, walk rt hs code tick pc v [] (S tick) (S pc) t /\
    (forall r, ~ In r caller_saved -> get_reg S64 r t = get_reg S64 r v) /\
    (quiet_poll w rt -> keeps_payload w v t).
Proof.
  intros Call Seen At Decode Resumes Here.
  pose proof (proj1 (prepared_op _ _ _ _ _ _ _ _ _ _ _ Call Seen At Decode)) as [_ Thread].
  pose proof (proj1 (prepared_abi _ _ _ _ _ _ _ _ _ Call Seen)) as Intact.
  destruct (Resumes v Intact Thread Here) as (t & Run).
  exists t. split.
  - refine (walk_silent rt hs code tick pc v l (Invoke poll_helper) t At Decode _ eq_refl).
    cbn [audit_step]. now rewrite Run.
  - split.
    + exact (proj1 (prepared_poll _ _ _ _ _ Call v t Thread Run)).
    + intro Quiet. exact (Quiet _ _ Thread Run).
Qed.

Lemma walk_after {rt hs code tick pc v xs k ip u j next t} :
  walk rt hs code tick pc v xs k ip u ->
  walk rt hs code k ip u [] j next t ->
  walk rt hs code tick pc v xs j next t.
Proof.
  intros First End. pose proof (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ First End) as Full.
  now rewrite app_nil_r in Full.
Qed.

Lemma walk_before {rt hs code tick pc v k ip u xs j next t} :
  walk rt hs code tick pc v [] k ip u ->
  walk rt hs code k ip u xs j next t ->
  walk rt hs code tick pc v xs j next t.
Proof. exact (walk_join _ _ _ _ _ _ [] _ _ _ _ _ _ _). Qed.

(** ## Returning to the caller

    Every reached return reads the original return
    address. The caller has mapped that word, and
    the certificate establishes that the stack again
    points to it. *)

Lemma prepared_return a code entry w rt hs tick pc v l :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some Return ->
  exists target t, audit_step rt (hs tick pc) Return v = Some (Stop (Returned target),t) /\
    restored a w target t /\ bytes t = bytes v /\ get_reg S64 RAX t = get_reg S64 RAX v.
Proof.
  intros Call Seen At Decode.
  destruct (prepared_op _ _ _ _ _ _ _ _ _ _ _ Call Seen At Decode) as (_ & _ & ReturnOK).
  pose proof (prepared_operand _ _ _ _ _ _ _ _ _ _ _ (mkAddress RSP 0) S64 Read
    Call Seen At Decode eq_refl eq_refl) as Mapped.
  rewrite base_address in Mapped. cbn [audit_step] in ReturnOK |- *. rewrite Mapped in ReturnOK |- *.
  eexists. eexists. split; [reflexivity|]. split; [apply ReturnOK; reflexivity|].
  now split.
Qed.

Theorem walk_return a code entry w rt hs start events tick pc v l :
  prepared_call a code entry w rt -> unique_labels code = true ->
  label_pc code entry = Some start ->
  walk rt hs code 0 start (initial w) events tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some Return ->
  exists target t tr,
    completes rt hs entry code (initial w) (Returned target) t tr /\
    restored a w target t /\ bytes t = bytes v /\
    get_reg S64 RAX t = get_reg S64 RAX v /\ payload_trace code (initial w) tr = events.
Proof.
  intros Call Unique Start Walk At Decode.
  pose proof (ArriveEntry rt hs entry code (initial w) start Start) as Begin.
  pose proof (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ Walk Begin) as Seen.
  destruct (prepared_return _ _ _ _ _ _ _ _ _ _ Call Seen At Decode)
    as (target & t & Step & Restored & Same & Value).
  destruct (walk_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ Walk At Decode Step eq_refl)
    as (fuel & tr & Run & Events).
  exists target,t,tr. split; [|auto]. apply run_completes with fuel.
  unfold run_loop. now rewrite Unique, Start.
Qed.
