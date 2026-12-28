(** We prove that every returning call advances the
    history. The effect of [free] rules out a second
    successful release. A loop may still return to the
    same instruction with a stale pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma released_again a w rt hs entry code e u v t tick :
  release_caller a w rt ->
  release_occurred rt hs entry code a w tick e u ->
  intact (enlarged_bounds a) (released_world w e u) v ->
  release_arguments a w e v -> call_helper rt release_target v = Some t ->
  False.
Proof.
  intros Caller Past Safe Args Step.
  pose proof (proj1 (lifetime_layout rt hs entry code a w tick (Retired e u)
    Caller Past)) as Layout.
  pose proof (retired_flag _ _ _ _ _ Layout Safe) as FreedBit.
  destruct Past as (_ & earlier & pc & s & _ & (Event & Done & _) & _).
  destruct (caller_release _ _ _ Caller _ _ _ Event Done Args Step) as (LiveBit & _).
  congruence.
Qed.

Lemma release_returned a w rt hs entry code tick pc e row v t :
  release_caller a w rt ->
  arrives rt hs entry (release_code code) (initial w) tick pc v ->
  nth_error code pc = Some release_instruction ->
  allocation_occurred rt hs entry (release_code code) a w tick e ->
  holds_all (enlarged_bounds a) (enlarged_world w e) (allocation_facts row) v ->
  release_arguments a w e v -> call_helper rt release_target v = Some t ->
  lifetime_holds rt hs entry code a w (S tick)
    (AllocationRow true (release_reset (allocation_facts row))) t.
Proof.
  intros Caller Seen Here Past Known Args Step.
  pose proof (lifetime_intact rt hs entry code a w tick (Active e) v Caller Past
    (proj1 Known)) as Safe.
  pose proof Past as (Call & Done & _).
  destruct (caller_release _ _ _ Caller _ _ _ Call Done Args Step) as (_ & Result & _).
  exists (Retired e t). split; [reflexivity|]. split.
  - split; [exact (release_intact _ _ _ _ _ (caller_layout _ _ _ Caller) Done Safe Result)|].
    exists tick,pc,v. split; [lia|]. split; [exact Past|].
    split; [now apply release_from_view|]. exact (conj Here (conj Args Step)).
  - exact (release_reset_sound _ _ _ _ _ _ Done Result Known).
Qed.

(** ## The induction step

    An ordinary instruction retains the existing history.
    A first allocation introduces an identity, and a
    successful release replaces its region and clears all
    span claims. *)

Theorem release_after rt hs entry code a w tick pc v row l op post life act t :
  release_caller a w rt ->
  arrives rt hs entry (release_code code) (initial w) tick pc v ->
  nth_error (release_code code) pc = Some l -> audit_decode l = Some op ->
  lifetime_history rt hs entry code a w tick life ->
  holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life)
    (allocation_facts row) v ->
  lifetime_reason a w code pc life v row op post ->
  audit_step rt (hs tick pc) op v = Some (act,t) ->
  lifetime_holds rt hs entry code a w (S tick) post t.
Proof.
  intros Caller Seen At Decode Past Known Reason Step.
  destruct Reason as [k stack All Permit Saved ->|name -> -> Args ->|e Identity -> Here Args ->].
  - destruct (lifetime_layout _ _ _ _ _ _ _ _ Caller Past) as [Layout Poll].
    exists life. split; [reflexivity|]. split; [now apply lifetime_later|].
    exact (recover_frame_sound _ _ _ _ _ _ _ _ _ _ Layout Known
      (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Poll All Permit Step) Step).
  - cbn [audit_step] in Step. destruct (call_helper rt name v) as [u|] eqn:Call;
      [|discriminate]. injection Step as <- <-.
    set (e := Allocation name v u).
    assert (Event : allocation_event a w rt e) by (exact (conj (proj1 Known) (conj Args Call))).
    pose proof (proj1 (proj2 (caller_alloc _ _ _ Caller) _ Event)) as Done.
    exists (Active e). split; [reflexivity|]. split.
    + split; [exact Event|]. split; [exact Done|]. exists tick,pc,l.
      split; [lia|]. split; [exact Seen|]. split; [exact At|]. split; [exact Decode|].
      rewrite (audit_decode_sound rt _ _ _ _ Decode). cbn [audit_step before_alloc after_alloc e].
      now rewrite Call.
    + exact (allocation_reset_sound _ _ _ _ Done Known).
  - cbn [audit_step] in Step.
    destruct (call_helper rt release_target v) as [u|] eqn:Call; [|discriminate].
    injection Step as <- <-. destruct Identity as [->|[old ->]].
    + exact (release_returned _ _ _ _ _ _ _ _ _ _ _ _ Caller Seen Here Past Known Args Call).
    + exfalso. exact (released_again _ _ _ _ _ _ _ _ _ _ _ Caller Past (proj1 Known) Args Call).
Qed.
