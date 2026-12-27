(** We extend the procedure checker with a single additional
    permission. If the ordinary check fails, a plain integer
    load can still read a declared argument on the stack.

    Every path through the procedure must preserve the
    caller's argument words. A later load therefore sees the
    original bytes even after back edges and helper calls. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AuditBytes Amd64AuditLast Amd64AuditIncoming.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Extending the transfer

    The new case can only forget a register. We keep the
    usual frame pointer and callee-save checks around the
    entire transfer, including this case. *)

Definition argument_transfer args a code cx pc pre op :=
  match audit_transfer a code cx pc pre op with
  | Some post => Some post
  | None => incoming_only args pre op
  end.

Definition argument_table args a code entry cx :=
  check_control code entry starts weaker (with_saves (argument_transfer args a code cx)).

Definition audit_arguments rounds args a code entry cx :=
  argument_table args a code entry cx
    (infer_table rounds code entry starts weaker
      (with_saves (argument_transfer args a code cx)) common).

Lemma argument_transfer_preserves args a w rt hs entry code cx :
  well_placed a w -> poll_contract a w rt ->
  transfer_preserves rt hs entry code (initial w)
    (argument_transfer args a code cx) (holds_all a w).
Proof.
  intros Layout Contract n pc v pre l op post dst t Seen At Decode Known Transfer Step.
  unfold argument_transfer in Transfer.
  destruct (audit_transfer a code cx pc pre op) as [next|] eqn:Basic.
  - injection Transfer as <-.
    exact (edge_safe a w rt hs entry code cx Layout Contract
      _ _ _ _ _ _ _ _ _ Seen At Decode Known Basic Step).
  - destruct (incoming_only_inv _ _ _ _ Transfer) as (z & addr & dest & -> & _ & ->).
    rewrite audit_incoming in Step. exact (incoming_post_sound _ _ _ _ _ _ _ _ _ Known Step).
Qed.

(** ## Checking all arrivals

    A successful check at a line either establishes the
    ordinary memory permissions or identifies a load from
    an argument word. Both paths use the same return rule. *)

Definition argument_visits args a w rt hs code entry :=
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    intact a w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
      (safe_attempt rt (hs n pc) a w (Ins name suffix os) v \/
       incoming_attempt args rt (hs n pc) w (Ins name suffix os) v) /\
      forall target t, procedure_step rt (hs n pc) (Ins name suffix os) v =
        Some (Stop (Returned target),t) -> restored a w target t.

Theorem argument_table_visits args a w rt hs code entry cx table :
  arguments_placed args a w -> argument_contract args a w rt ->
  argument_table args a code entry cx table = true ->
  argument_visits args a w rt hs code entry.
Proof.
  intros Placed Poll Checked n pc v Seen.
  pose proof (placed_call _ _ _ Placed) as Layout.
  pose proof (argument_poll _ _ _ _ Poll) as Contract.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (argument_transfer_preserves args a w rt hs entry code cx Layout Contract)) as Edges.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (with_saves (argument_transfer args a code cx)) table (holds_all a w) Checked
    (starts_sound a w) (weaker_sound a w) Edges n pc v Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 Known)|]. intros name suffix os At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
  split.
  - unfold argument_transfer in Step.
    destruct (audit_transfer a code cx pc pre op) as [basic|] eqn:Earlier.
    + left. destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Earlier)
        as (stack & k & All & Permit & _).
      exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
    + right. destruct (incoming_only_inv _ _ _ _ Step) as (z & addr & dest & -> & Test & _).
      exists z,addr,dest. split; [exact Decode|]. split.
      * exact (incoming_check_sound _ _ _ _ _ _ _ Placed Known Test).
      * rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode). apply audit_incoming.
  - intros target t. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved).
Qed.

Definition procedure_arguments args a code entry :=
  forall w rt hs, arguments_placed args a w -> argument_contract args a w rt ->
    argument_visits args a w rt hs code entry.

Theorem audit_arguments_sound rounds args a code entry cx :
  audit_arguments rounds args a code entry cx = true ->
  procedure_arguments args a code entry.
Proof.
  intros Checked w rt hs Placed Poll.
  exact (argument_table_visits _ _ _ _ _ _ _ _ _ Placed Poll Checked).
Qed.

(** ## Preserving the caller's bytes

    An extra load does not change memory. For all other
    instructions we use the ordinary byte preservation
    theorem, including its condition on the poll helper. *)

Lemma argument_step_byte args rt h a w l v act t x :
  safe_attempt rt h a w l v \/ incoming_attempt args rt h w l v ->
  outside_writes a w x -> outside_poll w rt x ->
  procedure_step rt h l v = Some (act,t) -> bytes t x = bytes v x.
Proof.
  intros [Basic| (z & addr & dst & _ & _ & Load)] Outside Poll Step.
  - exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Basic Outside Poll Step).
  - rewrite Load in Step. unfold read_argument in Step.
    destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-. reflexivity.
Qed.

Lemma argument_arrival_byte args a w rt hs code entry x :
  argument_visits args a w rt hs code entry ->
  outside_writes a w x -> outside_poll w rt x ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    bytes v x = bytes (initial w) x.
Proof.
  intros Visits Outside Poll n pc v Seen.
  induction Seen as [pc Entry|n pc v name Before IH At|
                     n pc v name suffix os dst t next Before IH At Step Next].
  - reflexivity.
  - exact IH.
  - destruct (Visits _ _ _ Before) as [_ Every].
    exact (eq_trans (argument_step_byte _ _ _ _ _ _ _ _ _ _
      (proj1 (Every _ _ _ At)) Outside Poll Step) IH).
Qed.

Theorem argument_values args a w rt hs code entry n pc v :
  procedure_arguments args a code entry ->
  arguments_placed args a w -> argument_contract args a w rt ->
  arrives rt hs entry code (initial w) n pc v ->
  arguments_preserved args w v.
Proof.
  intros Checked Placed Poll Seen base Member i Span.
  exact (argument_arrival_byte _ _ _ _ hs _ _ _ (Checked _ _ _ Placed Poll)
    (placed_read_only _ _ _ Placed _ Member _ Span)
    (argument_poll_bytes _ _ _ _ Poll _ Member _ Span) _ _ _ Seen).
Qed.

(** A load can read just part of the argument. Its result
    agrees with the corresponding bytes on entry, even
    when it overwrites the register used to address them. *)

Theorem argument_load args a w rt hs code entry n pc v name suffix os :
  procedure_arguments args a code entry ->
  arguments_placed args a w -> argument_contract args a w rt ->
  arrives rt hs entry code (initial w) n pc v ->
  nth_error code pc = Some (Ins name suffix os) ->
  let l := Ins name suffix os in
  safe_attempt rt (hs n pc) a w l v \/
  exists z addr dst, audit_decode l = Some (Ordinary (ILoad z addr dst)) /\
    incoming_address args w v z addr /\
    (accessible z (effective_address addr v) v = false ->
      procedure_step rt (hs n pc) l v = None) /\
    forall act t, procedure_step rt (hs n pc) l v = Some (act,t) ->
      act = Continue None /\ accessible z (effective_address addr v) v = true /\
      mapped t = mapped v /\ bytes t = bytes v /\
      get_reg z dst t = read_at z (bytes (initial w)) (effective_address addr v).
Proof.
  intros Checked Placed Poll Seen At l.
  destruct (Checked _ _ _ Placed Poll _ _ _ Seen) as [_ Every].
  destruct (proj1 (Every _ _ _ At)) as [Basic|(z & addr & dst & Decode & Address & Load)].
  - now left.
  - right. exists z,addr,dst. split; [exact Decode|]. split; [exact Address|]. split.
    + exact (incoming_unmapped _ _ _ _ _ _ _ Decode).
    + intros act t. unfold l. rewrite Load.
      exact (incoming_load_result _ _ _ _ _ _ _ _
        (argument_values _ _ _ _ _ _ _ _ _ _ Checked Placed Poll Seen) Address).
Qed.

(** ## The last state

    A stop can only come from an ordinary instruction.
    On a return the machine also restores the callee-saved
    registers. The argument bytes survive either kind of
    failure as well. *)

Theorem arguments_exit args a w rt hs code entry fuel why t trace :
  procedure_arguments args a code entry ->
  arguments_placed args a w -> argument_contract args a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ arguments_preserved args w t.
Proof.
  intros Checked Placed Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & os & _ & Seen & At & Step).
  destruct (Checked _ _ _ Placed Poll _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as [Attempt Return]. split.
  - destruct Attempt as [(op & stack & _ & _ & _ & After)|(z & addr & dst & _ & _ & Load)].
    + destruct (After _ _ Step) as (_ & Safe & _).
      destruct why; [exact (Return _ _ Step)|exact Safe|exact Safe].
    + rewrite Load in Step. unfold read_argument in Step. destruct (accessible _ _ _); discriminate.
  - pose proof (argument_values _ _ _ _ _ _ _ _ _ _ Checked Placed Poll Seen) as Before.
    intros base Member i Span. rewrite <- (Before base Member i Span).
    exact (argument_step_byte _ _ _ _ _ _ _ _ _ _ Attempt
      (placed_read_only _ _ _ Placed _ Member _ Span)
      (argument_poll_bytes _ _ _ _ Poll _ Member _ Span) Step).
Qed.
