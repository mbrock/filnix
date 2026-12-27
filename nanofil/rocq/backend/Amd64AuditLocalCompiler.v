(** The local procedure audit checks the assembly chosen
    by the compiler. We require every payload operand to
    have either a caller's [[capability]] or a named local
    object in that procedure's frame.

    The theorem covers every visit in the procedure and
    in the complete file. It requires the caller's stack
    alignment and a contract for each failure handler that
    can return, in addition to the ordinary poll contract. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditCheck Amd64AuditRun Amd64AuditABI
  Amd64AuditInterface Amd64AuditSafety Amd64AuditSelected Amd64AuditLocal
  Amd64AuditLocalInit Amd64AuditLocalStep Amd64AuditLocalRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Permission at the instruction

    Caller grants come from the physical argument assignment
    selected for the function. For a local object we recover
    its slot from the same interface and the initialization
    history from the control table. *)

Definition local_entry rounds p :=
  let spec := entry_spec p in
  audit_locals rounds (bounds spec) (entry_code p) (symbol spec) (context spec).

Lemma local_permissions sy f spec w rt hs entry code tick pc v pre op post addr n need :
  function_interface sy f = Some spec ->
  local_reason rt hs entry code (bounds spec) w (context spec) tick pc v pre op post ->
  touches op = Operand addr n need ->
  let p := effective_address addr v in
  allowed (bounds spec) w p n need /\
  (area_of addr = Payload ->
    granted_by_argument sy f (bounds spec) w p n need (alignment_of op) \/
    (local_grant sy f (bounds spec) w p n (alignment_of op) /\
     initialized_range rt hs entry code w tick p n)).
Proof.
  intros Spec Reason Touch p.
  destruct Reason as [k stack All [_ Allowed] _ | -> _ _ | -> _ _ | -> _ |
    address width access d Mode At Lo Hi Grant Init _]; try discriminate.
  - rewrite Touch in Allowed. destruct Allowed as (Permit & PayloadOk & _).
    split; [exact Permit|]. intro User. left.
    exact (argument_permission _ _ _ _ _ _ _ _ Spec (PayloadOk User)).
  - rewrite Touch in Mode. injection Mode as <- <- <-.
    unfold p. rewrite At. split; [exact (local_permitted _ _ _ _ _ Lo Hi)|].
    intros _. right. split; [exists spec; now split|exact Init].
Qed.

Definition local_safe_under (requires : call_bounds -> world -> linkage -> Prop) sy f spec code :=
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  requires (bounds spec) w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    intact (bounds spec) w v /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    exists op, audit_decode (Ins name suffix args) = Some op /\
      (forall addr n need, touches op = Operand addr n need ->
        let p := effective_address addr v in
        allowed (bounds spec) w p n need /\
        (area_of addr = Payload ->
          granted_by_argument sy f (bounds spec) w p n need (alignment_of op) \/
          local_grant sy f (bounds spec) w p n (alignment_of op))) /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
        instruction_effect v t op /\ intact (bounds spec) w t /\
        forall target, act = Stop (Returned target) -> restored (bounds spec) w target t.

Definition local_safe_entry := local_safe_under reporter_contract.

Theorem local_permissions_for sy f spec rounds code :
  function_interface sy f = Some spec ->
  audit_locals rounds (bounds spec) code (symbol spec) (context spec) = true ->
  local_safe_under (reporters_for code) sy f spec code.
Proof.
  intros InterfaceOf Checked w rt hs Layout Poll Handler tick pc v Seen.
  destruct (local_reached_for _ _ _ _ _ _ _ _ Layout Poll Handler Checked _ _ _ Seen)
    as (row & (All & _) & _).
  split; [exact (proj1 All)|]. intros name suffix args At.
  destruct (local_attempt_for _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Checked Seen At)
    as (pre & op & post & Known & Decode & Saved & Reason).
  exists op. split; [exact Decode|]. split.
  - intros addr n need Touch p.
    destruct (local_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InterfaceOf Reason Touch)
      as (Allowed & User).
    split; [exact Allowed|]. intro PayloadUse.
    destruct (User PayloadUse) as [Input | [Local _]]; [now left|now right].
  - intros act t Step. rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    split; [exact (audit_effect _ _ _ _ _ _ Step)|].
    split.
    + exact (proj1 (local_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Known Reason Step)).
    + intros target ->. exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved Step).
Qed.

Theorem local_entry_permissions sy f spec rounds code :
  function_interface sy f = Some spec ->
  audit_locals rounds (bounds spec) code (symbol spec) (context spec) = true ->
  local_safe_entry sy f spec code.
Proof.
  intros Spec Checked w rt hs Layout Poll Handler.
  exact (local_permissions_for _ _ _ _ _ Spec Checked w rt hs Layout Poll
    (reporters_for_any _ _ _ _ Handler)).
Qed.

(** A procedure that contains no error call needs only
    the original stack reporter contract. *)
Theorem local_without_error sy f spec rounds code :
  function_interface sy f = Some spec ->
  audit_locals rounds (bounds spec) code (symbol spec) (context spec) = true ->
  ~ In error_call code ->
  local_safe_under (fun a w rt =>
    (sp w mod 16 = 8)%Z /\ handler_preserves a w rt local_reporter) sy f spec code.
Proof.
  intros Spec Checked Absent w rt hs Layout Poll [Aligned Local].
  apply (local_permissions_for _ _ _ _ _ Spec Checked w rt hs Layout Poll).
  split; [exact Aligned|]. split; [exact Local|]. contradiction.
Qed.

(** ## Executing the complete file

    The procedure and the complete file contain the same
    instructions at positions that differ by the length
    of the preceding pieces. The control proof translates
    visits and choices of undefined flags together. *)

Theorem local_control_sound rounds outputs item p sy :
  selected_control_for local_helpers outputs item p ->
  function_interface sy (entry_function p) = Some (entry_spec p) ->
  local_entry rounds p = true ->
  local_safe_entry sy (entry_function p) (entry_spec p) (entry_code p) /\
  local_safe_entry sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros Control InterfaceOf Checked.
  pose proof (local_entry_permissions _ _ _ _ _ InterfaceOf Checked) as Piece.
  split; [exact Piece|].
  intros w rt hs Layout Poll Handler tick pc v Seen.
  destruct (control_arrival_for _ _ _ _ _ _ _ _ _ _ Control Seen)
    as (choices & off & Here & Flags & At).
  rewrite Flags, At. exact (Piece _ _ _ Layout Poll Handler _ _ _ Here).
Qed.
