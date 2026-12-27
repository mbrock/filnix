(** The table check covers every visit to a procedure
    that can allocate. Carrying the instruction count
    through the proof lets us locate the earlier call
    that provided the new [[capability]]. This applies
    to a faulting operand as well as a successful one. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditCheck Amd64AuditControl Amd64AuditABI Amd64AuditAlloc
  Amd64AuditAllocOriginal Amd64AuditAllocCall Amd64AuditAllocStep.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking all incoming edges

    The compiler proposes one row per line. We check the
    table independently of the number of inference rounds
    and independently of how often the procedure executes
    a loop. *)

Definition allocation_table a code entry cx :=
  check_control code entry allocation_start_row allocation_weaker
    (allocation_transfer a code cx).

Definition allocation_rows rounds a code entry cx :=
  infer_table rounds code entry allocation_start_row allocation_weaker
    (allocation_transfer a code cx) allocation_common.

Definition audit_allocation rounds a code entry cx :=
  negb (existsb (gpr_eqb RAX) (root_registers a)) &&
  allocation_table a code entry cx (allocation_rows rounds a code entry cx).

Lemma allocation_checked rounds a code entry cx :
  audit_allocation rounds a code entry cx = true ->
  ~ In RAX (root_registers a) /\
  allocation_table a code entry cx (allocation_rows rounds a code entry cx) = true.
Proof.
  unfold audit_allocation. rewrite andb_true_iff, negb_true_iff.
  intros [Free Good]. split; [|exact Good]. intro InUse.
  assert (existsb (gpr_eqb RAX) (root_registers a) = true).
  { apply existsb_exists. exists RAX. now split. }
  congruence.
Qed.

Theorem allocation_reached rt hs entry code a w cx table :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) -> allocation_table a code entry cx table = true ->
  forall tick pc v, arrives rt hs entry code (initial w) tick pc v ->
  exists row, allocation_holds rt hs entry code a w tick row v /\
    certified_line code allocation_weaker (allocation_transfer a code cx) table pc row = true.
Proof.
  intros Layout Poll Handler Free Checked.
  assert (Enter : forall tick row pc v,
    allocation_holds rt hs entry code a w tick row v ->
    checked_edge allocation_weaker table row (Some pc) = true ->
    exists pre, allocation_holds rt hs entry code a w tick pre v /\
      certified_line code allocation_weaker (allocation_transfer a code cx) table pc pre = true).
  { intros tick row pc v Valid Edge.
    destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Fits).
    exists pre. split; [eapply allocation_weaker_sound; eassumption|].
    exact (certified_at _ _ _ _ _ _ _ _ Checked Slot). }
  intros tick pc v Visit. induction Visit as
    [pc Entry|tick pc u name Seen IH At|tick pc u name suffix args dst t next Seen IH At Step Next].
  - apply (Enter _ allocation_start_row).
    + exists None. split; [reflexivity|]. split; [exact I|apply starts_sound].
    + unfold allocation_table, check_control in Checked.
      rewrite Entry, !andb_true_iff in Checked. exact (proj2 (proj1 Checked)).
  - destruct IH as (row & Holds & Certified). apply (Enter _ row); [exact Holds|].
    exact (certified_label _ _ _ _ _ _ _ Certified At).
  - destruct IH as (row & Holds & Certified).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
      as (op & post & Decode & Accepted & Edges).
    destruct (allocation_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Free
      Seen Holds Accepted) as (event & Past & Known & Reason).
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    apply (Enter _ post).
    + eapply allocation_after; eassumption.
    + rewrite <- Next. apply Edges. exact (continues_to _ _ _ _ _ _ Step).
Qed.

(** ## The caller's view at each visit

    Before allocation the ordinary preservation theorem
    applies directly. After allocation we use the fresh
    region's separation from the old stack and objects. *)

Lemma allocation_intact rt hs entry code a w tick row v :
  well_placed a w -> ~ In RAX (root_registers a) ->
  allocation_holds rt hs entry code a w tick row v ->
  extends_intact a w v.
Proof.
  intros Layout Free ([e|] & Phase & Past & Known); rewrite Phase in Known.
  - destruct Past as ((Before & _) & Done & _).
    exact (enlarged_intact _ _ _ _ Layout Before Done Free (proj1 Known)).
  - exact (intact_extends _ _ _ (proj1 Known)).
Qed.

Lemma allocation_return rt hs entry code a w tick pc v row op post event target t :
  well_placed a w -> ~ In RAX (root_registers a) ->
  phase_history rt hs entry code a w tick event ->
  holds_all (phase_bounds a (phase_used event)) (phase_world w event)
    (allocation_facts row) v ->
  allocation_reason a w event v row op post ->
  audit_step rt (hs tick pc) op v = Some (Stop (Returned target),t) ->
  extends_restored a w target t.
Proof.
  intros Layout Free Past Known Reason Step.
  destruct Reason as [k stack All Permit Saved _|name _ -> _ _].
  - pose proof (checked_return _ _ _ _ _ _ _ _ _ Known Saved Step) as Restored.
    destruct event as [e|].
    + destruct Past as ((Before & _) & Done & _).
      exact (enlarged_restored _ _ _ _ _ Layout Before Done Free Restored).
    + destruct Restored as [Safe Target Stack Registers].
      constructor; [now apply intact_extends|exact Target|exact Stack|exact Registers].
  - cbn [audit_step] in Step. destruct (call_helper _ _ _); discriminate.
Qed.
