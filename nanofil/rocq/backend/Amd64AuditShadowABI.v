(** We combine the shadow read audit with the calling
    convention checks. The extra invariant says that
    each byte of a shadow array or [[box]] still has
    its value from entry. Restoring the caller's frame
    pointer leaves that invariant unchanged. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditRun Amd64AuditLast Amd64AuditABI Amd64AuditABIRun
  Amd64AuditShadowLayout Amd64AuditShadowAttempt Amd64AuditShadowSelect
  Amd64AuditShadowRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Restoring the frame

    The leave instruction can recover the origin of
    the frame pointer. This extra fact only concerns
    registers. We can retain any further property
    of the machine state after that instruction. *)

Lemma with_saves_invariant rt hs entry code a w transfer (P : machine -> Prop) :
  let known := fun k v => holds_all a w k v /\ P v in
  well_placed a w ->
  transfer_preserves rt hs entry code (initial w) transfer known ->
  transfer_preserves rt hs entry code (initial w) (with_saves transfer) known.
Proof.
  intros known Layout Preserve n pc v pre l op post dst t Visit Line Decode Pre Transfer Step.
  destruct (with_saves_inv _ _ _ _ _ Transfer) as (_ & next & Next & ->).
  destruct (Preserve _ _ _ _ _ _ _ _ _ Visit Line Decode Pre Next Step) as (After & Other).
  split; [|exact Other].
  exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout (proj1 Pre) After Step).
Qed.

Definition shadow_abi_table a code entry cx :=
  check_control code entry starts weaker (with_saves (shadow_transfer a code cx)).

Definition audit_shadow_abi rounds a code entry cx :=
  shadow_abi_table a code entry cx
    (infer_table rounds code entry starts weaker
      (with_saves (shadow_transfer a code cx)) common).

Definition shadow_procedure_abi a code entry :=
  forall w storage rt hs,
    well_placed a w -> shadow_layout a w storage ->
    poll_contract a w rt -> shadow_poll w storage rt ->
    forall n pc v, arrives rt hs entry code (initial w) n pc v ->
      intact a w v /\ shadow_intact w storage v /\
      forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
        shadow_attempt rt (hs n pc) a w storage (Ins name suffix args) v /\
        forall target t, procedure_step rt (hs n pc) (Ins name suffix args) v =
          Some (Stop (Returned target),t) -> restored a w target t.

Theorem shadow_abi_table_sound a code entry cx table :
  shadow_abi_table a code entry cx table = true -> shadow_procedure_abi a code entry.
Proof.
  intros Checked w storage rt hs Layout Metadata Contract Poll n pc v Seen.
  pose proof (with_saves_invariant _ _ _ _ _ _ _ (shadow_intact w storage) Layout
    (shadow_edge a w storage rt hs entry code cx Layout Metadata Contract Poll)) as Edges.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (with_saves (shadow_transfer a code cx)) table (shadow_holds a w storage) Checked
    (shadow_starts _ _ _) (shadow_weaker _ _ _) Edges n pc v Seen)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 (proj1 Known))|]. split; [exact (proj2 Known)|].
  intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
  split.
  - exact (shadow_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Metadata Contract Seen At Decode Known Step).
  - intros target t. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ (proj1 Known) Saved).
Qed.

Theorem audit_shadow_abi_sound rounds a code entry cx :
  audit_shadow_abi rounds a code entry cx = true -> shadow_procedure_abi a code entry.
Proof. exact (shadow_abi_table_sound _ _ _ _ _). Qed.

Corollary shadow_abi_safe a code entry :
  shadow_procedure_abi a code entry -> shadow_procedure_safe a code entry.
Proof.
  intros Safe w storage rt hs Layout Metadata Contract Poll n pc v Seen.
  destruct (Safe _ _ _ _ Layout Metadata Contract Poll _ _ _ Seen) as (Kept & Stable & Every).
  split; [exact Kept|]. split; [exact Stable|].
  intros name suffix args At. exact (proj1 (Every _ _ _ At)).
Qed.

(** ## Completed runs

    A metadata instruction can continue or fault.
    It cannot return or signal an access failure,
    so a completed run ends with an ordinary instruction. *)

Lemma ordinary_stop rt h a w storage l v why t :
  shadow_attempt rt h a w storage l v ->
  procedure_step rt h l v = Some (Stop why,t) ->
  safe_attempt rt h a w l v.
Proof.
  intros [Safe|(part & _ & _ & _ & _ & _ & _ & _ & Equation)] Step; [exact Safe|].
  rewrite Equation in Step. destruct (Amd64Step.accessible _ _ _); discriminate.
Qed.

Theorem shadow_abi_run_loop a code entry w storage rt hs fuel why t trace :
  shadow_procedure_abi a code entry ->
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros ABI Layout Metadata Contract Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  destruct (ABI _ _ _ _ Layout Metadata Contract Poll _ _ _ Seen) as (_ & Stable & Every).
  destruct (Every _ _ _ At) as (Attempt & Return).
  pose proof (ordinary_stop _ _ _ _ _ _ _ _ _ Attempt Step) as Safe.
  split.
  - destruct Safe as (op & stack & _ & _ & _ & Effect).
    destruct (Effect _ _ Step) as (_ & Safe & _).
    destruct why; [exact (Return _ _ Step)|exact Safe|exact Safe].
  - exact (shadow_unchanged_trans _ _ _ _ _ Stable
             (shadow_ordinary_step _ _ _ _ _ _ _ _ _ Layout Metadata Poll Safe Step)).
Qed.

Theorem shadow_abi_run_procedure a code entry w storage rt hs why t trace :
  shadow_procedure_abi a code entry ->
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  unique_labels code = true ->
  run_procedure rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros ABI Layout Metadata Contract Poll Unique Run.
  exact (shadow_abi_run_loop _ _ _ _ _ _ _ _ _ _ _ ABI Layout Metadata Contract Poll
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.
