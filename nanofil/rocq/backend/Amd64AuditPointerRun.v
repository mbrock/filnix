(** We check native procedures whose pointer arguments can
    arrive on the stack. The checker records a word's
    origin when a load reads a declared slot. Each memory
    access through the pointer still needs permission from
    the native checks.

    We prove that the argument bytes retain their entry
    values at every program point. This lets a procedure
    reload either word after a branch, a loop or a poll. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AuditTransfer Amd64AuditRegisters Amd64AuditBytes Amd64AuditLast
  Amd64AuditIncoming Amd64AuditIncomingRun Amd64AuditPointerArguments Amd64AuditPointerView.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking full words

    We first try the ordinary instruction check. An
    instruction that needs the extra permission must read
    one of the declared argument slots. *)

Definition remember_input ps pre op fallback :=
  match op with
  | Ordinary (ILoad z addr dst) => pointer_post ps pre z addr dst
  | _ => fallback
  end.

Definition pointer_transfer ps args a code cx pc pre op :=
  match audit_transfer (pointer_bounds ps a) code cx pc pre op with
  | Some post => Some post
  | None => option_map (remember_input ps pre op)
      (incoming_only (pointer_inputs ps args) pre op)
  end.

Definition pointer_table ps args a code entry cx :=
  check_control code entry pointer_starts weaker
    (with_saves (pointer_transfer ps args a code cx)).

Definition audit_pointers rounds ps args a code entry cx :=
  pointer_table ps args a code entry cx
    (infer_table rounds code entry pointer_starts weaker
      (with_saves (pointer_transfer ps args a code cx)) common).

Definition pointer_layout ps args a w :=
  arguments_placed (pointer_inputs ps args) (pointer_bounds ps a) (pointer_view ps w).

Definition pointer_contract ps args a w rt :=
  argument_contract (pointer_inputs ps args) (pointer_bounds ps a) (pointer_view ps w) rt.

Definition pointer_holds ps args a w pre v :=
  holds_all (pointer_bounds ps a) (pointer_view ps w) pre v /\
  arguments_preserved (pointer_inputs ps args) w v.

Definition pointer_attempt ps args rt h a w l v :=
  safe_attempt rt h (pointer_bounds ps a) (pointer_view ps w) l v \/
  incoming_attempt (pointer_inputs ps args) rt h w l v.

Lemma pointer_edge ps args a w rt hs entry code cx n pc v pre l op post :
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  arrives rt hs entry code (initial w) n pc v ->
  audit_decode l = Some op ->
  pointer_holds ps args a w pre v ->
  pointer_transfer ps args a code cx pc pre op = Some post ->
  pointer_attempt ps args rt (hs n pc) a w l v /\
  forall act t, audit_step rt (hs n pc) op v = Some (act,t) ->
    holds_all (pointer_bounds ps a) (pointer_view ps w) post t.
Proof.
  intros Layout Contract Seen Decode [Known Unchanged] Accepted.
  pose proof (placed_call _ _ _ Layout) as Placed.
  pose proof (argument_poll _ _ _ _ Contract) as Poll.
  unfold pointer_transfer in Accepted.
  destruct (audit_transfer _ _ _ _ _ _) as [after|] eqn:Basic.
  - injection Accepted as <-.
    destruct (approved_step_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Seen Known Basic)
      as (stack & k & All & Permit & ->). split.
    + left. exact (checked_attempt _ _ _ _ _ _ _ _ _ Placed Poll All Decode Permit).
    + intros act t. exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Placed Poll All Permit).
  - destruct (incoming_only _ _ _) as [after|] eqn:Extra; [|discriminate].
    injection Accepted as <-.
    destruct (incoming_only_inv _ _ _ _ Extra) as (z & addr & dst & -> & Test & _).
    split.
    + right. exists z,addr,dst. split; [exact Decode|]. split.
      * exact (incoming_check_sound _ _ _ _ _ _ _ Layout Known Test).
      * rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode). apply audit_incoming.
    + intros act t. rewrite audit_incoming.
      exact (pointer_post_sound _ _ _ _ _ _ _ _ _ _ _ Layout Unchanged Known Test).
Qed.

(** ## Control flow

    Every edge must preserve the abstract facts and the
    argument bytes. The byte condition also applies to the
    last instruction of a run. *)

Lemma pointer_step_arguments ps args a w rt h l v act t :
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  arguments_preserved (pointer_inputs ps args) w v ->
  pointer_attempt ps args rt h a w l v ->
  procedure_step rt h l v = Some (act,t) ->
  arguments_preserved (pointer_inputs ps args) w t.
Proof.
  intros Layout Contract Before Attempt Step base Member i Span.
  rewrite <- (Before base Member i Span).
  exact (argument_step_byte (pointer_inputs ps args) rt h (pointer_bounds ps a)
    (pointer_view ps w) _ _ _ _ _ Attempt
    (placed_read_only _ _ _ Layout _ Member _ Span)
    (argument_poll_bytes _ _ _ _ Contract _ Member _ Span) Step).
Qed.

Lemma pointer_transfer_preserves ps args a w rt hs entry code cx :
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  transfer_preserves rt hs entry code (initial w)
    (with_saves (pointer_transfer ps args a code cx)) (pointer_holds ps args a w).
Proof.
  intros Layout Contract n pc v pre l op post dst t Seen At Decode Known Transfer Step.
  destruct (with_saves_inv _ _ _ _ _ Transfer) as (_ & next & Next & ->).
  destruct (pointer_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Layout Contract Seen Decode Known Next) as [Attempt Update].
  split.
  - exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ (placed_call _ _ _ Layout)
      (proj1 Known) (Update _ _ Step) Step).
  - eapply pointer_step_arguments; [exact Layout|exact Contract|exact (proj2 Known)|exact Attempt|].
    rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode). exact Step.
Qed.

Definition pointer_visits ps args a w rt hs code entry :=
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    intact (pointer_bounds ps a) (pointer_view ps w) v /\
    arguments_preserved (pointer_inputs ps args) w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
      pointer_attempt ps args rt (hs n pc) a w (Ins name suffix os) v /\
      forall target t, procedure_step rt (hs n pc) (Ins name suffix os) v =
        Some (Stop (Returned target),t) ->
        restored (pointer_bounds ps a) (pointer_view ps w) target t.

Definition procedure_pointers ps args a code entry :=
  forall w rt hs, pointer_layout ps args a w -> pointer_contract ps args a w rt ->
    pointer_visits ps args a w rt hs code entry.

Theorem pointer_table_sound ps args a code entry cx table :
  pointer_table ps args a code entry cx table = true ->
  procedure_pointers ps args a code entry.
Proof.
  intros Checked w rt hs Layout Contract n pc v Seen.
  assert (Start : pointer_holds ps args a w pointer_starts (initial w)).
  { split; [apply pointer_starts_sound|]. intros base Member i Span. reflexivity. }
  assert (Join : forall pre post t, pointer_holds ps args a w pre t ->
      weaker pre post = true -> pointer_holds ps args a w post t).
  { intros pre post t [All Saved] Weaker. exact (conj (weaker_sound _ _ _ _ _ All Weaker) Saved). }
  destruct (control_sound rt hs entry code (initial w) pointer_starts weaker
    (with_saves (pointer_transfer ps args a code cx)) table (pointer_holds ps args a w)
    Checked Start Join (pointer_transfer_preserves _ _ _ _ _ _ _ _ _ Layout Contract)
    n pc v Seen) as (pre & Slot & Known & Line).
  split; [exact (proj1 (proj1 Known))|]. split; [exact (proj2 Known)|].
  intros name suffix os At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  destruct (with_saves_inv _ _ _ _ _ Accepted) as (Saved & next & Step & _).
  split.
  - exact (proj1 (pointer_edge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Layout Contract Seen Decode Known Step)).
  - intros target t. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ (proj1 Known) Saved).
Qed.

Theorem audit_pointers_sound rounds ps args a code entry cx :
  audit_pointers rounds ps args a code entry cx = true ->
  procedure_pointers ps args a code entry.
Proof. exact (pointer_table_sound _ _ _ _ _ _ _). Qed.

(** ## The caller's machine

    The result applies to execution from the caller's
    actual entry state. The saved registers agree with
    that state and the caller receives the same argument
    bytes on every exit. *)

Definition pointer_return w target t :=
  target = read_at S64 (bytes (initial w)) (sp w) /\
  get_reg S64 RSP t = wrap S64 (sp w + 8) /\
  kept_regs (initial w) t (RSP :: caller_saved).

Theorem pointers_exit ps args a w rt hs code entry fuel why t trace :
  procedure_pointers ps args a code entry ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  intact (pointer_bounds ps a) (pointer_view ps w) t /\
  arguments_preserved (pointer_inputs ps args) w t /\
  forall target, why = Returned target -> pointer_return w target t.
Proof.
  intros Checked Layout Contract Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & os & _ & Seen & At & Step).
  destruct (Checked _ _ _ Layout Contract _ _ _ Seen) as (_ & Before & Every).
  destruct (Every _ _ _ At) as [Attempt Return]. split.
  - destruct Attempt as [(op & stack & _ & _ & _ & After)|(z & addr & dst & _ & _ & Load)].
    + exact (proj1 (proj2 (After _ _ Step))).
    + rewrite Load in Step. unfold read_argument in Step. destruct (accessible _ _ _); discriminate.
  - split.
    + exact (pointer_step_arguments _ _ _ _ _ _ _ _ _ _ Layout Contract Before Attempt Step).
    + intros target ->. destruct (Return _ _ Step) as [_ Target Stack Registers].
      exact (conj Target (conj Stack (actual_saves _ _ _ Registers))).
Qed.

Theorem pointer_arrival_byte ps args a w rt hs code entry x :
  procedure_pointers ps args a code entry ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  outside_writes (pointer_bounds ps a) (pointer_view ps w) x -> outside_poll w rt x ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    bytes v x = bytes (initial w) x.
Proof.
  intros Checked Layout Contract Outside Poll n pc v Seen.
  induction Seen as [pc Entry|n pc v name Before IH At|
                     n pc v name suffix os dst t next Before IH At Step Next].
  - reflexivity.
  - exact IH.
  - destruct (Checked _ _ _ Layout Contract _ _ _ Before) as (_ & _ & Every).
    exact (eq_trans (argument_step_byte (pointer_inputs ps args) rt (hs n pc)
      (pointer_bounds ps a) (pointer_view ps w) _ _ _ _ _
      (proj1 (Every _ _ _ At)) Outside Poll Step) IH).
Qed.

Corollary pointer_exit_byte ps args a w rt hs code entry x fuel why t trace :
  procedure_pointers ps args a code entry ->
  pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  outside_writes (pointer_bounds ps a) (pointer_view ps w) x -> outside_poll w rt x ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  bytes t x = bytes (initial w) x.
Proof.
  intros Checked Layout Contract Outside Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & os & _ & Seen & At & Step).
  destruct (Checked _ _ _ Layout Contract _ _ _ Seen) as (_ & _ & Every).
  exact (eq_trans (argument_step_byte (pointer_inputs ps args) rt _ (pointer_bounds ps a)
    (pointer_view ps w) _ _ _ _ _ (proj1 (Every _ _ _ At)) Outside Poll Step)
    (pointer_arrival_byte _ _ _ _ _ _ _ _ _ Checked Layout Contract Outside Poll _ _ _ Seen)).
Qed.
