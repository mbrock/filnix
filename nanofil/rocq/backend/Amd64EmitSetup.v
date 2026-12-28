(** We prove that the native prologue reserves a
    [[frame]] of the chosen size and checks the stack
    limit. The result records the original contents
    of the incoming registers and the saved caller's
    frame pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Stepping past one instruction

    We usually know the next row without computing
    every fact that the checker can infer. A local
    transfer can supply that row even if it recovers
    fewer permissions than the full checker. *)

Section Steps.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge)).

Lemma sequence_cons k l mid ls rows out :
  instruction_only l ->
  (forall pc, segment a code cx table pc k [l] [Some k] (Some mid)) ->
  sequence_ok a code cx table mid ls rows out ->
  sequence_ok a code cx table k (l :: ls) (Some k :: rows) out.
Proof.
  intros Inst Step Tail.
  exact (sequence_join _ _ _ _ _ _ _ _ _ _ _ (sequence_one _ _ _ _ _ _ _ Inst Step) Tail).
Qed.

Lemma sequence_trailing k l post :
  instruction_only l ->
  line_transfer (local_transfer a) 0 k l = Some (post,[None]) ->
  sequence_ok a code cx table k [l] [Some k] (Some post).
Proof.
  intros Inst Step. apply sequence_one; [exact Inst|]. intro pc.
  apply segment_next, explain_local. destruct l; try contradiction. exact Step.
Qed.

Lemma sequence_local k l mid ls rows out :
  instruction_only l ->
  line_transfer (local_transfer a) 0 k l = Some (mid,[None]) ->
  sequence_ok a code cx table mid ls rows out ->
  sequence_ok a code cx table k (l :: ls) (Some k :: rows) out.
Proof.
  intros Inst Step Tail.
  exact (sequence_join _ _ _ _ _ _ _ _ _ _ _ (sequence_trailing _ _ _ Inst Step) Tail).
Qed.

End Steps.

(** ## Establishing the frame pointer

    The push stores the original frame pointer just
    below the return address. The subtraction then
    places the stack pointer below all the reserved
    slots. The frame size must fit the instruction's
    signed immediate. *)

Definition pushed_frame :=
  Knowledge (Facts (fun r => match r with
    | RSP => Some (Origin RSP (-8))
    | _ => Some (Origin r 0)
    end) [old_frame]) [].

Definition opened_frame := track_register pushed_frame RBP (Some (Origin RSP (-8))).

Definition entry_register rc r :=
  match r with
  | RSP => Some (Origin RSP (stack_position (cx_size (rc_cx rc))))
  | RBP => Some (Origin RSP (-8))
  | RAX => None
  | _ => Some (Origin r 0)
  end.

Definition saving_frame rc saves :=
  Knowledge (Facts (entry_register rc) (callee_slots saves)) [].

Lemma reserve_stack a rc n :
  active_frame a rc n ->
  8 <= stack_depth a /\ fits_signed S32 (cx_size (rc_cx rc)) = true.
Proof.
  intro Active. pose proof (frame_extent _ _ _ Active).
  destruct Active as [_ Depth Small]. unfold frame_depth in Depth. unfold short_frame in Small.
  split; [lia|]. apply fits_signed_iff. change (-2147483648 <= cx_size (rc_cx rc) < 2147483648).
  lia.
Qed.

Lemma push_permission a :
  8 <= stack_depth a -> permission a starts Push = Some (Some (-8)).
Proof.
  intro Deep. change (allow_frame a (-8) 8 Write = Some (Some (-8))).
  assert (Range : (- stack_depth a <=? -8) = true) by (apply Z.leb_le; lia).
  unfold allow_frame. now rewrite Range.
Qed.

Lemma push_frame a code cx table pc :
  8 <= stack_depth a ->
  segment a code cx table pc starts [ins "push" "q" [reg "rbp"]] [Some starts] (Some pushed_frame).
Proof.
  intro Deep. apply segment_next.
  eapply explain_less.
  - eapply (explain_instruction _ _ _ _ _ _ _ Push); [reflexivity|apply learned_extends|].
    unfold local_transfer. rewrite (push_permission _ Deep). reflexivity.
  - apply knowledge_order. split; [split|].
    + intros r o Eq. destruct r; exact Eq.
    + intros d o Hit. exact Hit.
    + apply incl_refl.
Qed.


Lemma decode_reservation z :
  fits_signed S32 z = true ->
  audit_decode (ins "sub" "q" [imm z;reg "rsp"]) =
    Some (Ordinary (IBinary BSub S64 (SImm z) RSP)).
Proof.
  intro Size. lazy -[fits_signed]. now rewrite Size.
Qed.

Lemma subtract_frame a code cx table pc rc :
  fits_signed S32 (cx_size (rc_cx rc)) = true ->
  segment a code cx table pc opened_frame
    [ins "sub" "q" [imm (cx_size (rc_cx rc));reg "rsp"]] [Some opened_frame]
    (Some (saving_frame rc [])).
Proof.
  intro Size. apply segment_next.
  eapply explain_less.
  - eapply (explain_instruction _ _ _ _ _ _ _ _ _ (decode_reservation _ Size));
      [apply learned_extends|reflexivity].
  - apply knowledge_order. split; [split|].
    + intros r o Eq. destruct r; try discriminate; exact Eq.
    + intros d o Hit. exact Hit.
    + apply incl_refl.
Qed.


(** ## The stack limit

    The comparison reads a field of the thread that
    the caller supplied in RDI. The overflow branch
    either terminates or continues with the same
    register and slot facts. *)

Definition setup_lines rc :=
  [ins "push" "q" [reg "rbp"];
   ins "mov" "q" [reg "rsp";reg "rbp"];
   ins "sub" "q" [imm (cx_size (rc_cx rc));reg "rsp"];
   ins "cmp" "q" [reg "rsp";mem thread_stack_limit "rdi"];
   ins0 "jae" [plt "filc_stack_overflow_failure"]].

Definition setup_rows rc := [Some starts; Some pushed_frame; Some opened_frame;
  Some (saving_frame rc []); Some (saving_frame rc [])].

Theorem setup_frame a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table starts (setup_lines rc) (setup_rows rc)
    (Some (saving_frame rc [])).
Proof.
  intro Active. destruct (reserve_stack _ _ _ Active) as [Deep Size].
  unfold setup_lines, setup_rows.
  eapply (sequence_cons _ _ _ _ _ _ pushed_frame); [exact I|intro pc; now apply push_frame|].
  eapply (sequence_local _ _ _ _ _ _ opened_frame); [exact I|reflexivity|].
  eapply (sequence_cons _ _ _ _ _ _ (saving_frame rc [])); [exact I|intro pc; now apply subtract_frame|].
  eapply (sequence_local _ _ _ _ _ _ (saving_frame rc [])); [exact I|reflexivity|].
  apply sequence_trailing; [exact I|reflexivity].
Qed.
