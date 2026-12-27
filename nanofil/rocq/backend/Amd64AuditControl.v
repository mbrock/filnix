(** A checked table supplies an invariant at every line
    that a native procedure can reach. The induction uses
    the actual machine step on each edge. It covers arrivals
    before a fault as well as visits followed by a successful
    instruction.

    The caller provides a meaning for the abstract facts
    and proves that a successful transfer preserves it. A
    table can come from the inference pass or any other
    source that passes the same check. *)

From Stdlib Require Import List String Bool.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof.
From Backend Require Export Amd64AuditTable Amd64AuditInfer.
Import ListNotations.
Local Open Scope list_scope.

(** ## Every arrival has a certified precondition

    The decoder connects the transfer theorem to the
    procedure runner. No bound on the number of loop
    iterations enters the statement. *)

Theorem control_sound {A : Type} rt hs entry code s (start : A)
    weaker transfer table (P : A -> machine -> Prop) :
  check_control code entry start weaker transfer table = true ->
  P start s ->
  (forall a b v, P a v -> weaker a b = true -> P b v) ->
  transfer_preserves rt hs entry code s transfer P ->
  forall n pc v, arrives rt hs entry code s n pc v ->
  exists pre, nth_error table pc = Some (Some pre) /\ P pre v /\
    certified_line code weaker transfer table pc pre = true.
Proof.
  exact (control_induction rt hs entry code s start weaker transfer table P
    (audit_decode_sound rt)).
Qed.

Theorem infer_control_sound {A : Type} rt hs fuel entry code s (start : A)
    weaker transfer meet table (P : A -> machine -> Prop) :
  infer_control fuel code entry start weaker transfer meet = Some table ->
  P start s ->
  (forall a b v, P a v -> weaker a b = true -> P b v) ->
  transfer_preserves rt hs entry code s transfer P ->
  forall n pc v, arrives rt hs entry code s n pc v ->
  exists pre, nth_error table pc = Some (Some pre) /\ P pre v /\
    certified_line code weaker transfer table pc pre = true.
Proof.
  intro Found. apply (control_sound rt hs entry code s start weaker transfer table P).
  exact (inferred_checked _ _ _ _ _ _ _ _ Found).
Qed.

(** Once we identify a visited instruction, the checker
    also supplies its decoded operation and a successful
    transfer. The instruction itself can still fault. *)
Theorem control_instruction {A : Type} rt hs entry code s (start : A)
    weaker transfer table (P : A -> machine -> Prop) :
  check_control code entry start weaker transfer table = true ->
  P start s ->
  (forall a b v, P a v -> weaker a b = true -> P b v) ->
  transfer_preserves rt hs entry code s transfer P ->
  forall n pc v name suffix args,
    arrives rt hs entry code s n pc v ->
    nth_error code pc = Some (Ins name suffix args) ->
    exists pre op post,
      nth_error table pc = Some (Some pre) /\ P pre v /\
      audit_decode (Ins name suffix args) = Some op /\
      transfer pc pre op = Some post /\
      procedure_step rt (hs n pc) (Ins name suffix args) v = audit_step rt (hs n pc) op v.
Proof.
  intros Checked Initial Weak Transfer n pc v name suffix args Visit Line.
  destruct (control_sound rt hs entry code s start weaker transfer table P
    Checked Initial Weak Transfer n pc v Visit) as (pre & Slot & Holds & Certified).
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified Line)
    as (op & post & Decode & Step & _).
  exists pre,op,post. split; [exact Slot|]. split; [exact Holds|].
  split; [exact Decode|]. split; [exact Step|]. now apply audit_decode_sound.
Qed.
