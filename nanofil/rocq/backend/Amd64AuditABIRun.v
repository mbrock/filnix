(** The procedure checker can verify the calling convention
    together with memory permissions. It checks every return
    against the register values on entry and every operand
    against the permissions available at that instruction.

    We connect the result to both native runners. A normal
    return restores the required registers and uses the
    caller's return address. A failure still preserves the
    protected parts of memory. *)

From Stdlib Require Import List String ZArith Bool.
From Backend Require Import Asm Amd64Labels Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditRun Amd64AuditLast Amd64AuditABI.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The combined check

    The transfer remembers the frame pointer that a leave
    instruction reloads. Every incoming edge must justify
    the register origins needed at its target. *)

Definition abi_transfer a code cx := with_saves (audit_transfer a code cx).

Definition abi_table a code entry cx :=
  check_control code entry starts weaker (abi_transfer a code cx).

Definition audit_abi rounds a code entry cx :=
  abi_table a code entry cx
    (infer_table rounds code entry starts weaker (abi_transfer a code cx) common).

Definition procedure_abi a code entry :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    intact a w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
      safe_attempt rt (hs n pc) a w (Ins name suffix args) v /\
      forall target t,
        procedure_step rt (hs n pc) (Ins name suffix args) v =
          Some (Stop (Returned target),t) ->
        restored a w target t.

Theorem abi_table_sound a code entry cx table :
  abi_table a code entry cx table = true -> procedure_abi a code entry.
Proof.
  intros Checked w rt hs Layout Contract n pc v Seen.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe a w rt hs entry code cx Layout Contract)) as Edges.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (abi_transfer a code cx) table (holds_all a w) Checked
    (starts_sound a w) (weaker_sound a w) Edges n pc v Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 Known)|]. intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
  split.
  - destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Step)
      as (stack & k & All & Permit & _).
    exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
  - intros target t. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved).
Qed.

Theorem audit_abi_sound rounds a code entry cx :
  audit_abi rounds a code entry cx = true -> procedure_abi a code entry.
Proof. exact (abi_table_sound _ _ _ _ _). Qed.

Corollary abi_safe a code entry :
  procedure_abi a code entry -> procedure_safe a code entry.
Proof.
  intros ABI w rt hs Layout Contract n pc v Seen.
  destruct (ABI _ _ _ Layout Contract _ _ _ Seen) as [Safe At].
  split; [exact Safe|]. intros name suffix args Line. exact (proj1 (At _ _ _ Line)).
Qed.

(** ## Completed runs

    An exit can be a return, a stack overflow or an access
    failure. The two failures stop before entering their
    handlers, so neither requires the register restores of
    a normal return. *)

Definition abi_exit a w why t :=
  match why with
  | Returned target => restored a w target t
  | AccessFailure | StackOverflow => intact a w t
  end.

Theorem abi_run_loop a code entry w rt hs fuel why t trace :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t.
Proof.
  intros ABI Layout Contract Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  destruct (ABI _ _ _ Layout Contract _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as [(op & stack & _ & _ & _ & Effect) Return].
  destruct (Effect _ _ Step) as (_ & Safe & _).
  destruct why; [exact (Return _ _ Step)|exact Safe|exact Safe].
Qed.

Theorem abi_run_procedure a code entry w rt hs why t trace :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  unique_labels code = true ->
  run_procedure rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t.
Proof.
  intros ABI Layout Contract Unique Run.
  exact (abi_run_loop _ _ _ _ _ _ _ _ _ _ ABI Layout Contract
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.

Corollary abi_returns a code entry w rt hs fuel target t trace :
  procedure_abi a code entry -> well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (Returned target,t,trace) ->
  restored a w target t.
Proof. exact (abi_run_loop a code entry w rt hs fuel (Returned target) t trace). Qed.
