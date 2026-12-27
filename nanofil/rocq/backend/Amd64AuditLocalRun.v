(** The local procedure checker must establish two facts
    on each visit to a local operand. The address must come
    from the selected frame and each byte must have been
    initialized on the way here. We carry the instruction
    count through the induction to connect the earlier
    stores with this particular visit.

    The number of passes used to infer a table only affects
    whether the compiler finds a certificate. An accepted
    table covers every iteration of a loop. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Maps.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditCheck Amd64AuditABI Amd64AuditControl Amd64AuditLocal
  Amd64AuditLocalCall Amd64AuditLocalInit Amd64AuditLocalStep.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking a row

    A return needs the caller's saved registers. On each
    successful step we update their origins, recover the
    frame pointer after a leave instruction and remember
    a new initialization if we have seen one. *)

Definition local_transfer a code cx pc row op :=
  let pre := local_facts row in
  if check_saves pre op then
    option_map (fun post =>
      LocalRow (recover_frame op pre post) (record_zero a pre op (local_zeros row)))
      (local_next a code cx pc row op)
  else None.

Definition local_table a code entry cx :=
  check_control code entry local_start_row local_weaker (local_transfer a code cx).

Definition local_rows rounds a code entry cx :=
  infer_table rounds code entry local_start_row local_weaker
    (local_transfer a code cx) local_common.

Definition audit_locals rounds a code entry cx :=
  local_table a code entry cx (local_rows rounds a code entry cx).

Lemma local_transfer_inv a code cx pc row op next :
  local_transfer a code cx pc row op = Some next ->
  check_saves (local_facts row) op = true /\
  exists post, local_next a code cx pc row op = Some post /\
    next = LocalRow (recover_frame op (local_facts row) post)
      (record_zero a (local_facts row) op (local_zeros row)).
Proof.
  unfold local_transfer. cbv zeta.
  destruct (check_saves _ _) eqn:Save; [|discriminate].
  destruct (local_next _ _ _ _ _ _) as [post|]; [|discriminate].
  intro Step. injection Step as <-. split; [reflexivity|]. exists post. now split.
Qed.

Lemma local_preserved rt hs entry code a w cx tick pc v row l op next dst t :
  well_placed a w -> poll_contract a w rt -> reporters_for code a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  local_holds rt hs entry code a w tick row v ->
  local_transfer a code cx pc row op = Some next ->
  audit_step rt (hs tick pc) op v = Some (Continue dst,t) ->
  local_holds rt hs entry code a w (S tick) next t.
Proof.
  intros Layout Poll Handler Seen At Decode Known Transfer Step.
  destruct (local_transfer_inv _ _ _ _ _ _ _ Transfer) as (_ & post & Next & ->).
  pose proof (local_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Handler Seen Known Next) as Reason.
  destruct Known as (Before & History).
  pose proof (local_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Before Reason Step)
    as After.
  split.
  - exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout Before After Step).
  - exact (record_zero_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Before Seen At Decode Step History).
Qed.

(** ## Every path through the procedure

    The initial row contains no stores. A label preserves
    the current count. Each successful instruction advances
    the count and justifies the entry at its chosen target. *)

Theorem local_reached_for rt hs entry code a w cx table :
  well_placed a w -> poll_contract a w rt -> reporters_for code a w rt ->
  local_table a code entry cx table = true ->
  forall tick pc v, arrives rt hs entry code (initial w) tick pc v ->
  exists row, local_holds rt hs entry code a w tick row v /\
    certified_line code local_weaker (local_transfer a code cx) table pc row = true.
Proof.
  intros Layout Poll Handler Checked.
  assert (Enter : forall tick row pc v,
    local_holds rt hs entry code a w tick row v ->
    checked_edge local_weaker table row (Some pc) = true ->
    exists pre, local_holds rt hs entry code a w tick pre v /\
      certified_line code local_weaker (local_transfer a code cx) table pc pre = true).
  { intros tick row pc v Valid Edge.
    destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Fits).
    exists pre. split; [eapply local_weaker_sound; eassumption|].
    exact (certified_at _ _ _ _ _ _ _ _ Checked Slot). }
  intros tick pc v Visit. induction Visit as
    [pc Entry|tick pc u name Seen IH At|tick pc u name suffix args dst t next Seen IH At Step Next].
  - apply (Enter _ local_start_row).
    + split; [apply starts_sound|constructor].
    + unfold local_table, check_control in Checked.
      rewrite Entry, !andb_true_iff in Checked. exact (proj2 (proj1 Checked)).
  - destruct IH as (row & Holds & Certified). apply (Enter _ row); [exact Holds|].
    exact (certified_label _ _ _ _ _ _ _ Certified At).
  - destruct IH as (row & Holds & Certified).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
      as (op & post & Decode & Accepted & Edges).
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    apply (Enter _ post).
    + eapply local_preserved; eassumption.
    + rewrite <- Next. apply Edges. exact (continues_to _ _ _ _ _ _ Step).
Qed.

(** The line can still fault. The checker has established
    its permission and register requirements before any
    successful step at that line. *)
Theorem local_attempt_for rt hs entry code a w cx table tick pc v name suffix args :
  well_placed a w -> poll_contract a w rt -> reporters_for code a w rt ->
  local_table a code entry cx table = true ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  exists pre op post,
    holds_all a w pre v /\ audit_decode (Ins name suffix args) = Some op /\
    check_saves pre op = true /\ local_reason rt hs entry code a w cx tick pc v pre op post.
Proof.
  intros Layout Poll Handler Checked Seen At.
  destruct (local_reached_for _ _ _ _ _ _ _ _ Layout Poll Handler Checked _ _ _ Seen)
    as (row & Known & Line).
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & next & Decode & Accepted & _).
  destruct (local_transfer_inv _ _ _ _ _ _ _ Accepted) as (Saved & post & Step & _).
  exists (local_facts row),op,post. split; [exact (proj1 Known)|].
  split; [exact Decode|]. split; [exact Saved|].
  exact (local_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Handler Seen Known Step).
Qed.

(** ## The common caller contract

    The procedure checker also serves callers that provide
    a single contract for any selected entry. Such a caller
    supplies both handlers independently of the code. *)

Theorem local_reached rt hs entry code a w cx table :
  well_placed a w -> poll_contract a w rt -> reporter_contract a w rt ->
  local_table a code entry cx table = true ->
  forall tick pc v, arrives rt hs entry code (initial w) tick pc v ->
  exists row, local_holds rt hs entry code a w tick row v /\
    certified_line code local_weaker (local_transfer a code cx) table pc row = true.
Proof.
  intros Layout Poll Handler.
  now apply local_reached_for, reporters_for_any.
Qed.

Theorem local_attempt rt hs entry code a w cx table tick pc v name suffix args :
  well_placed a w -> poll_contract a w rt -> reporter_contract a w rt ->
  local_table a code entry cx table = true ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  exists pre op post,
    holds_all a w pre v /\ audit_decode (Ins name suffix args) = Some op /\
    check_saves pre op = true /\ local_reason rt hs entry code a w cx tick pc v pre op post.
Proof.
  intros Layout Poll Handler.
  now apply local_attempt_for, reporters_for_any.
Qed.

(** ## Checking the error path

    The arguments name this procedure's exact global symbols.
    Changing the origin or omitting the trap prevents the
    checker from using the handler's contract. *)

Local Open Scope string_scope.
Local Definition check_fatal origin tail :=
  audit_locals 2 (CallBounds 56 [])
    ([label "entry";
      ins "lea" "q" [rip ".Lfn..unreachable_msg"; reg "rdi"];
      ins "lea" "q" [rip origin; reg "rsi"];
      ins0 "call" [plt "filc_error"]] ++ tail)%list "entry"
    (mkCtx "fn" nm_empty nm_empty 0 0 nm_empty).

Example require_error_arguments_and_trap :
  check_fatal ".Lfn..origin_n" [ins0 "ud2" []] = true /\
  check_fatal ".Lother..origin_n" [ins0 "ud2" []] = false /\
  check_fatal ".Lfn..origin_n" [ins0 "ret" []] = false.
Proof. vm_compute. repeat split. Qed.
