(** The checker tracks whether a path has already returned
    from an allocation call. Paths that disagree on this
    fact cannot join. The ordinary transfer rules apply in
    the current heap on either side of the call.

    No table can authorize a second allocation along the
    same path. A loop can still run arbitrarily often with
    a single object allocated before the loop. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditClaims
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCheck Amd64AuditRun
  Amd64AuditABI Amd64AuditAlloc Amd64AuditAllocWorld Amd64AuditAllocWords
  Amd64AuditAllocCall.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The transfer function

    Rows with the same phase can share the register and
    range facts they have in common. A mismatch leaves an
    incoming edge that the final table check will reject. *)

Record allocation_row := AllocationRow {
  has_result : bool;
  allocation_facts : knowledge
}.

Definition allocation_start_row := AllocationRow false starts.
Definition allocation_weaker u v :=
  Bool.eqb (has_result u) (has_result v) &&
  weaker (allocation_facts u) (allocation_facts v).
Definition allocation_common u v :=
  AllocationRow (has_result u) (common (allocation_facts u) (allocation_facts v)).

Definition phase_bounds a (used : bool) := if used then enlarged_bounds a else a.

Definition allocation_transfer a code cx pc row op :=
  let pre := allocation_facts row in
  if allocation_call a code pc pre op then
    if has_result row then None else Some (AllocationRow true (allocation_reset pre))
  else
    option_map (AllocationRow (has_result row))
      (with_saves (audit_transfer (phase_bounds a (has_result row)) code cx) pc pre op).

Definition phase_used (event : option allocation) :=
  match event with None => false | Some _ => true end.
Definition phase_world w event :=
  match event with None => w | Some e => enlarged_world w e end.
Definition phase_history rt hs entry code a w tick event :=
  match event with
  | None => True
  | Some e => allocation_occurred rt hs entry code a w tick e
  end.

Definition allocation_holds rt hs entry code a w tick row v :=
  exists event,
    has_result row = phase_used event /\
    phase_history rt hs entry code a w tick event /\
    holds_all (phase_bounds a (has_result row)) (phase_world w event)
      (allocation_facts row) v.

Lemma allocation_weaker_sound rt hs entry code a w tick row next v :
  allocation_holds rt hs entry code a w tick row v ->
  allocation_weaker row next = true ->
  allocation_holds rt hs entry code a w tick next v.
Proof.
  intros (event & Phase & Past & Known).
  unfold allocation_weaker. rewrite andb_true_iff, Bool.eqb_true_iff. intros [Same Fits].
  exists event. rewrite <- Same. split; [exact Phase|]. split; [exact Past|].
  exact (weaker_sound _ _ _ _ _ Known Fits).
Qed.

Lemma phase_layout rt hs entry code a w tick event :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) ->
  phase_history rt hs entry code a w tick event ->
  let current := phase_bounds a (phase_used event) in
  let heap := phase_world w event in
  well_placed current heap /\ poll_contract current heap rt.
Proof.
  intros Layout Poll [_ Handler] Free. destruct event as [e|]; [|now split].
  intros (Call & Done & _). split.
  - exact (allocation_layout _ _ _ Layout (proj1 Call) Done Free).
  - exact (proj2 (Handler _ Call)).
Qed.

(** ## Justifying a row

    On an ordinary instruction the checker uses the
    current world, but the visit still starts at the
    original machine. On an allocation call it must show
    that the path has no prior allocation. *)

Inductive allocation_reason a w event v row op post : Prop :=
| InPhase k stack :
    holds_all (phase_bounds a (phase_used event)) (phase_world w event) k v ->
    permitted (phase_bounds a (phase_used event)) (phase_world w event) v op stack ->
    check_saves (allocation_facts row) op = true ->
    post = AllocationRow (phase_used event)
      (recover_frame op (allocation_facts row) (propagate op stack k)) ->
    allocation_reason a w event v row op post
| FirstCall name :
    event = None -> op = Invoke name -> allocation_arguments a w name v ->
    post = AllocationRow true (allocation_reset (allocation_facts row)) ->
    allocation_reason a w event v row op post.

Lemma allocation_accepted rt hs entry code a w cx tick pc v row op post :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) ->
  arrives rt hs entry code (initial w) tick pc v ->
  allocation_holds rt hs entry code a w tick row v ->
  allocation_transfer a code cx pc row op = Some post ->
  exists event, phase_history rt hs entry code a w tick event /\
    holds_all (phase_bounds a (phase_used event)) (phase_world w event)
      (allocation_facts row) v /\
    allocation_reason a w event v row op post.
Proof.
  intros Layout Poll Handler Free Seen (event & Phase & Past & Known) Accepted.
  rewrite Phase in Known. exists event. split; [exact Past|]. split; [exact Known|].
  unfold allocation_transfer in Accepted. cbv zeta in Accepted. rewrite Phase in Accepted.
  destruct (allocation_call _ _ _ _ _) eqn:Call.
  - destruct event; [discriminate|]. injection Accepted as <-.
    destruct (allocation_call_sound _ _ _ _ _ _ _ _ _ _ _ Layout (proj1 Handler)
      Seen Known Call) as (name & Op & Args).
    exact (FirstCall _ _ _ _ _ _ _ name eq_refl Op Args eq_refl).
  - destruct (with_saves _ _ _ _) as [after|] eqn:Ok; [|discriminate].
    injection Accepted as <-. destruct (with_saves_inv _ _ _ _ _ Ok) as (Saved & k & Step & ->).
    pose proof (proj1 (phase_layout _ _ _ _ _ _ _ _ Layout Poll Handler Free Past)) as Placed.
    destruct (approved_step_from _ _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Seen Known Step)
      as (stack & input & All & Permit & ->).
    exact (InPhase _ _ _ _ _ _ _ input stack All Permit Saved eq_refl).
Qed.

(** ## Advancing the history

    A successful call adds one visit with its exact line
    and result. Every other instruction retains the same
    history while advancing the instruction count. *)

Theorem allocation_after rt hs entry code a w tick pc v row l op post event act t :
  well_placed a w -> poll_contract a w rt -> allocation_contract a w rt ->
  ~ In RAX (root_registers a) ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  phase_history rt hs entry code a w tick event ->
  holds_all (phase_bounds a (phase_used event)) (phase_world w event)
    (allocation_facts row) v ->
  allocation_reason a w event v row op post ->
  audit_step rt (hs tick pc) op v = Some (act,t) ->
  allocation_holds rt hs entry code a w (S tick) post t.
Proof.
  intros Layout Poll Handler Free Seen At Decode Past Known Reason Step.
  destruct Reason as [k stack All Permit Saved ->|name -> -> Args ->].
  - destruct (phase_layout _ _ _ _ _ _ _ _ Layout Poll Handler Free Past) as [Placed Calls].
    exists event. split; [reflexivity|]. split.
    + destruct event; [now apply allocation_later|exact I].
    + exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Placed Known
        (propagate_sound _ _ _ _ _ _ _ _ _ _ Placed Calls All Permit Step) Step).
  - cbn [audit_step] in Step. destruct (call_helper rt name v) as [u|] eqn:Call;
      [|discriminate]. injection Step as <- <-.
    set (e := Allocation name v u).
    assert (Event : allocation_event a w rt e) by (exact (conj (proj1 Known) (conj Args Call))).
    pose proof (proj1 (proj2 Handler _ Event)) as Done.
    exists (Some e). split; [reflexivity|]. split.
    + split; [exact Event|]. split; [exact Done|]. exists tick,pc,l.
      split; [lia|]. split; [exact Seen|]. split; [exact At|]. split; [exact Decode|].
      rewrite (audit_decode_sound rt _ _ _ _ Decode). cbn [audit_step before_alloc after_alloc e]. now rewrite Call.
    + exact (allocation_reset_sound _ _ _ _ Done Known).
Qed.
