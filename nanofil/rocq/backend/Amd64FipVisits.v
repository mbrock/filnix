(** We prove the safety of a procedure under an explicit
    contract for nested calls. At a direct call we establish
    the target, alignment and stack reservation before we
    test whether the return word is mapped. If the callee
    returns, we recover the facts for the next instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld
  Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditTable
  Amd64AuditRun Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck
  Amd64FipModel.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Facts at a visit

    The incoming facts must imply the row at this program
    counter. A conditional branch checks both successors.
    The actual machine selects one of them. *)

Definition positioned rounds file proc area w pc v :=
  exists k, verified rounds file proc pc k /\ established area (depth proc) w k v.

Lemma change_row rounds file proc area w pc v k :
  established area (depth proc) w k v -> extends_to rounds file proc k pc ->
  positioned rounds file proc area w pc v.
Proof.
  intros [Facts Older] [post [Weak Line]].
  exists post. exact (conj Line (conj (weaker_sound _ _ _ _ _ Facts Weak) Older)).
Qed.

Definition can_enter area n file rt proc w v name address callee :=
  resolve file name = Some callee /\ prepared (depth proc) w v /\
  allowed (scalar_bounds (depth proc)) w (push_at v) 8 Write /\
  (floor area <= push_at v /\ push_at v + 8 <= ceiling area)%Z /\
  reserved area (depth callee) n (child w v address) /\
  stack_poll area (child w v address) rt.

Lemma check_call rounds area n file rt proc w pc v l name address k :
  checked_file rounds (stride area) file = true -> In proc (catalogue file) ->
  reserved area (depth proc) (S n) w -> stack_poll area w rt ->
  established area (depth proc) w k v -> verified rounds file proc pc k ->
  nth_error (code file) pc = Some l -> direct_target l = Some name ->
  (exists callee, can_enter area n file rt proc w v name address callee) /\
  extends_to rounds file proc (after_call (depth proc) k) (S pc).
Proof.
  intros Checked Present Layout Poll Facts Line At Direct.
  destruct (verified_call _ _ _ _ _ _ _ _ Checked Present Line At Direct)
    as (callee & Found & Valid & Next).
  pose proof (ready_call_sound _ _ _ _ _ _ Layout Facts Valid) as Ready.
  destruct (checked_frame _ _ _ _ Checked (proj1 (resolved _ _ _ Found)))
    as (Size & Align & _).
  destruct (push_location _ _ _ _ _ Layout Ready) as (_ & Lo & Hi & Permission).
  split; [|exact Next]. exists callee. split; [exact Found|]. split; [exact Ready|].
  split; [exact Permission|]. split; [now split|]. split.
  - exact (child_reserved _ _ _ _ _ _ _ Layout Ready (proj1 (proj1 Facts)) Size Align).
  - exact (push_poll _ _ _ _ _ _ Ready Poll).
Qed.

(** ## Induction over a single activation

    A direct call enters the callee with the exact address
    of the continuation on its stack. The contract, applied
    to this entry, rules out resuming at any other line. *)

Theorem visited_position rounds area n file rt link calls proc w :
  checked_file rounds (stride area) file = true -> In proc (catalogue file) ->
  reserved area (depth proc) (S n) w -> stack_poll area w rt ->
  honours area n file rt w calls ->
  forall pc v, visits file rt link calls (entry proc) (initial w) pc v ->
    positioned rounds file proc area w pc v.
Proof.
  intros Checked Present Layout Poll Contract pc v Visit.
  induction Visit as [pc Entry|pc v name Seen IH At|
    pc v name suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Mapped Done Resume].
  - eapply change_row; [|exact (verified_entry _ _ _ _ _ Checked Present Entry)].
    split; [apply starts_sound|intros x _; reflexivity].
  - destruct IH as (k & Line & Facts).
    exact (change_row _ _ _ _ _ _ _ _ Facts (verified_label _ _ _ _ _ _ _ Checked Present Line At)).
  - destruct IH as (k & Line & Facts).
    destruct (verified_ordinary _ _ _ _ _ _ _ _ _ Checked Present Line At Direct)
      as (op & post & Decode & Accept & Edges).
    destruct (scalar_approved rt h _ _ _ _ _ _ _ _ _ _ Layout Poll Facts Decode Accept)
      as (_ & Effects).
    destruct (Effects _ _ Step) as [After _].
    rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
    exact (change_row _ _ _ _ _ _ _ _ After (Edges _ _ (continues_to _ _ _ _ _ _ Step) Next)).
  - destruct IH as (k & Line & Facts).
    destruct (check_call _ _ _ _ _ _ _ _ _ _ _ (link pc) _ Checked Present Layout Poll Facts Line At Direct)
      as [[callee [Found [Ready [_ [_ [Space Valid]]]]]] Next].
    pose proof (Contract name callee _ _ _ Found Space Valid Done) as Returned.
    destruct (resume_summary _ _ _ _ _ _ _ _ _ Layout Ready Returned) as (Target & Keep).
    rewrite (Resume Target).
    exact (change_row _ _ _ _ _ _ _ _ (after_call_sound _ _ _ _ _ _ _ Layout Ready Facts Keep) Next).
Qed.

Theorem verified_return rounds area n file rt link calls proc w target t :
  checked_file rounds (stride area) file = true -> In proc (catalogue file) ->
  reserved area (depth proc) (S n) w -> stack_poll area w rt ->
  honours area n file rt w calls ->
  finishes file rt link calls (entry proc) (initial w) target t ->
  call_result area (depth proc) w target t.
Proof.
  intros Checked Present Layout Poll Contract (pc & v & name & suffix & args & h & Seen & At & Direct & Step).
  destruct (visited_position _ _ _ _ _ _ _ _ _ Checked Present Layout Poll Contract _ _ Seen)
    as (k & Line & Facts).
  destruct (verified_ordinary _ _ _ _ _ _ _ _ _ Checked Present Line At Direct)
    as (op & post & Decode & Accept & _).
  destruct (scalar_approved rt h _ _ _ _ _ _ _ _ _ _ Layout Poll Facts Decode Accept)
    as (_ & Effects).
  exact (proj2 (Effects _ _ Step) target eq_refl).
Qed.
