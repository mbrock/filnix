(** We prove the call contract by running each callee
    in the same file. Each new activation uses part of
    the available stack. When the activation returns, the
    caller can use that space again.

    A prefix can end inside a callee. We show that its
    roots come from the original caller and that every
    suspended frame keeps its live words. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditClaims Amd64AuditRun
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck Amd64FipModel
  Amd64FipRoots Amd64FipProfiles Amd64FipAlias Amd64FipPositions.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Completing a call

    The index bounds the number of active procedures.
    A successful execution at positive depth uses the
    theorem at the next smaller depth for all its callees.
    It cannot return at depth zero. *)

Theorem profile_execution_contract rounds area n file rt link :
  checked_profiles rounds (stride area) file = true ->
  forall w, profile_contract area n file rt w (execution (image file) rt link n).
Proof.
  intro Checked. induction n as [|n IH].
  - intros w name p s target t _ _ _ [].
  - intros w name p s target t Found Layout Poll Done.
    pose proof (proj1 (target_found _ _ _ Found)) as Present.
    exact (profile_finishes _ _ _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (IH (enter w s)) (target_finishes _ _ _ _ _ _ _ _ _ Found Done)).
Qed.

Theorem profile_execution rounds area height file p rt link w target t :
  checked_profiles rounds (stride area) file = true ->
  select_profile file (profile_name p) = Some p ->
  rooted_stack area (profile_bounds p) height w -> stack_poll area w rt ->
  execution (image file) rt link height (profile_name p) (initial w) target t ->
  profile_result area p w target t.
Proof.
  intros Checked Found Layout Poll Done.
  assert (Base : enter w (initial w) = w) by (destruct w; reflexivity).
  rewrite <- Base in Layout, Poll |- *.
  exact (profile_execution_contract _ _ _ _ _ _ Checked w _ _ (initial w) _ _
    (typed_target _ _ _ Found) Layout Poll Done).
Qed.

(** ## The caller's memory

    Each nested invocation considers the caller's stack
    part of the older frames. The lower words it receives
    can only name objects for which the caller already had
    a root. Both facts also hold before a return. *)

Definition intact_frame area a w t := intact a w t /\ older area w t.

Lemma forwards_trans a b c w u s :
  forwards a b w u -> forwards b c u s -> forwards a c w s.
Proof.
  intros First Second r Root. destruct (Second _ Root) as [Middle Eq].
  destruct (First _ Middle) as [Here Same]. split; [exact Here|congruence].
Qed.

Lemma nested_keeps_parent area a b n w v address t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  forwards a b w (child w v address) ->
  intact_frame area a w v -> intact_frame area b (child w v address) t ->
  intact_frame area a w t.
Proof.
  intros Layout Ready Pass [Before Live] [After Above].
  destruct (push_location _ _ _ _ _ (proj1 Layout) Ready) as [Push _].
  pose proof (push_stack w v address) as Stack.
  pose proof (frame_size _ _ _ _ (proj1 Layout)).
  pose proof (room_above _ _ _ _ (proj1 Layout)).
  pose proof (rooted_push_preserves _ _ _ _ _ address Layout Ready) as Pushed.
  split.
  - eapply preserves_trans; [exact Before|].
    eapply preserves_trans; [exact Pushed|].
    constructor.
    + exact (keep_headers _ _ _ _ After).
    + intros x Span. apply Above. lia.
    + intros base obj Found Protected.
      apply (keep_unwritable _ _ _ _ After _ _ Found).
      intros r Root. exact (Protected _ (proj1 (Pass _ Root))).
  - intros x Span. rewrite (Above x) by lia.
    change (bytes (pushed v address) x = bytes (initial w) x).
    rewrite push_outside by lia. now apply Live.
Qed.

(** ## Visiting an instruction at any depth

    We follow actual calls down to the active procedure.
    The position theorem covers instructions after earlier
    calls that have already returned. At a new call we
    compose the two memory and root relations. *)

Theorem profile_reached rounds area file rt link height start s inside u pc v :
  checked_profiles rounds (stride area) file = true ->
  reached (image file) rt link height start s inside u pc v ->
  forall p w, select_target file start = Some p ->
  rooted_stack area (profile_bounds p) height (enter w s) -> stack_poll area (enter w s) rt ->
  intact_frame area (profile_bounds p) (enter w s) v /\
  exists active n, select_target file inside = Some active /\
    forwards (profile_bounds p) (profile_bounds active) (enter w s) (enter w u) /\
    rooted_stack area (profile_bounds active) (S n) (enter w u) /\
    stack_poll area (enter w u) rt /\
    (forall t, intact_frame area (profile_bounds active) (enter w u) t ->
      intact_frame area (profile_bounds p) (enter w s) t) /\
    at_profile rounds area file rt active (enter w u) pc v.
Proof.
  intros Checked Visit.
  induction Visit as [n start s pc v Seen|
    n start s pc v l name inside u next t Seen At Direct Mapped Inner IH].
  - intros p w Found Layout Poll.
    pose proof (proj1 (target_found _ _ _ Found)) as Present.
    apply (target_visits _ _ _ _ _ _ _ _ _ Found) in Seen.
    pose proof (profile_visits _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (profile_execution_contract _ _ _ _ _ _ Checked _) _ _ Seen) as Position.
    split.
    + destruct Position as (_ & k & Row & Facts).
      exact (conj (proj1 (proj1 Facts)) (proj2 Facts)).
    + exists p,n. split; [exact Found|]. split; [|exact (conj Layout (conj Poll (conj (fun t H => H) Position)))].
      intros r Root. now split.
  - intros p w Found Layout Poll.
    pose proof (proj1 (target_found _ _ _ Found)) as Present.
    apply (target_visits _ _ _ _ _ _ _ _ _ Found) in Seen.
    destruct (profile_visits _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
      (profile_execution_contract _ _ _ _ _ _ Checked _) _ _ Seen) as (_ & k & Row & Facts).
    destruct (profile_invocation _ _ _ _ _ _ _ _ _ _ _ (link pc) _
      Checked Present Layout Poll Facts Row At Direct)
      as (callee & [Selected Ready _ _ Pass Space Valid] & _).
    destruct (IH callee w Selected Space Valid)
      as [After (active & m & Chosen & Roots & Room & Helper & Lift & More)].
    assert (Keeps : forall z, intact_frame area (profile_bounds callee) (child (enter w s) v (link pc)) z ->
      intact_frame area (profile_bounds p) (enter w s) z).
    { intros z AfterChild. eapply nested_keeps_parent; [exact Layout|exact Ready|exact Pass| |exact AfterChild].
      exact (conj (proj1 (proj1 Facts)) (proj2 Facts)). }
    split; [exact (Keeps _ After)|].
    exists active,m. split; [exact Chosen|]. split; [exact (forwards_trans _ _ _ _ _ _ Pass Roots)|].
    split; [exact Room|]. split; [exact Helper|]. split; [|exact More].
    intros z Final. exact (Keeps _ (Lift _ Final)).
Qed.
