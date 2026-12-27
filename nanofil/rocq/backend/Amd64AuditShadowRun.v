(** We extend the procedure audit to the two metadata
    reads of an ordinary pointer load. The caller supplies
    the layout of shadow storage and promises that a poll
    preserves its bytes. The proof checks each read against
    the [[aux]] word of the object that granted access.

    The checker can use the existing procedure rules for
    every other instruction. This includes the read of
    the header and the read of the primary address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditControl Amd64AuditCheck Amd64AuditRun Amd64AuditShadowLayout
  Amd64AuditShadowAttempt Amd64AuditShadowSelect.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## A table with metadata reads

    The transfer tries to recognize the shadow lookup
    at the current position. If the lookup cannot justify
    an instruction, that instruction still has to pass
    the ordinary audit. *)

Definition shadow_transfer a code cx pc pre op :=
  match shadow_only code pc pre with
  | Some post => Some post
  | None => audit_transfer a code cx pc pre op
  end.

Definition check_shadow a code entry cx :=
  check_control code entry starts weaker (shadow_transfer a code cx).

Definition propose_shadow rounds a code entry cx :=
  infer_table rounds code entry starts weaker (shadow_transfer a code cx) common.

Definition audit_shadow rounds a code entry cx :=
  check_shadow a code entry cx (propose_shadow rounds a code entry cx).

Definition shadow_attempt rt h a w storage l v :=
  safe_attempt rt h a w l v \/
  exists part, metadata_attempt rt h a w storage part l v.

Lemma shadow_starts a w storage :
  shadow_holds a w storage starts (initial w).
Proof. split; [apply starts_sound|intros x Byte; reflexivity]. Qed.

Lemma shadow_weaker a w storage pre post v :
  shadow_holds a w storage pre v -> weaker pre post = true ->
  shadow_holds a w storage post v.
Proof.
  intros (Known & Stable) Test. split;
    [exact (weaker_sound _ _ _ _ _ Known Test)|exact Stable].
Qed.

(** ## Propagating the invariant

    A successful metadata read writes one scratch
    register. An ordinary instruction may also write
    memory, but it leaves each byte of shadow storage
    unchanged under the layout and poll contracts. *)

Theorem shadow_edge a w storage rt hs entry code cx :
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  transfer_preserves rt hs entry code (initial w) (shadow_transfer a code cx)
    (shadow_holds a w storage).
Proof.
  intros Layout Metadata Contract Poll n pc v pre l op post dst t Seen At Decode Known Ack Step.
  pose proof (audit_decode_sound rt (hs n pc) _ _ v Decode) as Equation.
  rewrite <- Equation in Step.
  unfold shadow_transfer in Ack. destruct (shadow_only code pc pre) as [after|] eqn:Test.
  - injection Ack as <-.
    exact (shadow_only_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Metadata Known Test Seen At Step).
  - destruct Known as (Before & Stable).
    destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Before Ack)
      as (stack & k & All & Permit & ->).
    pose proof (checked_attempt _ (hs n pc) _ _ _ _ _ _ _ Layout Contract All Decode Permit)
      as Safe.
    split.
    + rewrite Equation in Step.
      exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Contract All Permit Step).
    + exact (shadow_unchanged_trans _ _ _ _ _ Stable
               (shadow_ordinary_step _ _ _ _ _ _ _ _ _ Layout Metadata Poll Safe Step)).
Qed.

Lemma shadow_accepted a w storage rt hs entry code cx n pc v pre l op post :
  well_placed a w -> shadow_layout a w storage -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) n pc v -> nth_error code pc = Some l ->
  audit_decode l = Some op -> shadow_holds a w storage pre v ->
  shadow_transfer a code cx pc pre op = Some post ->
  shadow_attempt rt (hs n pc) a w storage l v.
Proof.
  intros Layout Metadata Contract Seen At Decode Known Ack.
  unfold shadow_transfer in Ack. destruct (shadow_only code pc pre) as [after|] eqn:Test.
  - right. exact (shadow_only_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Layout Metadata Known Test Seen At).
  - left. destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen (proj1 Known) Ack)
      as (stack & k & All & Permit & _).
    exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
Qed.

(** ## Every attempted instruction

    The result applies on each visit to a line, even
    when a missing mapping stops that instruction.
    We retain the machine's original metadata bytes
    and the ordinary guarantees about its headers and
    return address. *)

Definition shadow_procedure_safe a code entry :=
  forall w storage rt hs,
    well_placed a w -> shadow_layout a w storage ->
    poll_contract a w rt -> shadow_poll w storage rt ->
    forall n pc v, arrives rt hs entry code (initial w) n pc v ->
      intact a w v /\ shadow_intact w storage v /\
      forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
        shadow_attempt rt (hs n pc) a w storage (Ins name suffix args) v.

Theorem shadow_table_safe a code entry cx table :
  check_shadow a code entry cx table = true -> shadow_procedure_safe a code entry.
Proof.
  intros Checked w storage rt hs Layout Metadata Contract Poll n pc v Seen.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (shadow_transfer a code cx) table (shadow_holds a w storage) Checked
    (shadow_starts _ _ _) (shadow_weaker _ _ _)
    (shadow_edge a w storage rt hs entry code cx Layout Metadata Contract Poll) n pc v Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 (proj1 Known))|]. split; [exact (proj2 Known)|].
  intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  exact (shadow_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           Layout Metadata Contract Seen At Decode Known Accepted).
Qed.

Theorem audit_shadow_safe rounds a code entry cx :
  audit_shadow rounds a code entry cx = true -> shadow_procedure_safe a code entry.
Proof. exact (shadow_table_safe _ _ _ _ _). Qed.
