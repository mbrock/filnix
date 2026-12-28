(** Inside a procedure the checker sees the same [[check]]
    instructions as in a single procedure. An execution may
    have entered a callee and come back. We use the history
    since the last control transfer to justify the check.
    We also protect every suspended caller's live frame. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState
  Amd64AuditFacts Amd64AuditGuard Amd64AuditClaims Amd64AuditTransfer
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCheck Amd64AuditRun
  Amd64AuditABI Amd64AuditABIRun Amd64AuditBytes Amd64FipStack Amd64FipFacts.

(** The ordinary instruction may fault. We derive permission
    for the attempt first, then use a successful step to
    advance the register facts and preserve the stack. *)

Theorem rooted_approved rt h area a n w k v l code cx pc op post :
  rooted_stack area a n w -> stack_poll area w rt ->
  guard_evidence code pc v -> rooted_facts area a w k v ->
  audit_decode l = Some op -> abi_transfer a code cx pc k op = Some post ->
  safe_attempt rt h a w l v /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    rooted_facts area a w post t /\
    forall target, act = Stop (Returned target) -> rooted_result area a w target t.
Proof.
  intros Layout Contract Seen [Known Older] Decoded Next.
  pose proof (proj2 Layout) as Fit.
  pose proof (rooted_poll _ a _ _ _ (proj1 Layout) Contract) as Poll.
  destruct (with_saves_inv _ _ _ _ _ Next) as [Saved [next [Transfer ->]]].
  destruct (approved_step_evidence _ _ _ _ _ _ _ _ _ Fit Seen Known Transfer)
    as (stack & learned & Learned & Permit & ->).
  pose proof (checked_attempt _ h _ _ _ _ _ _ _ Fit Poll Learned Decoded Permit) as Attempt.
  split; [exact Attempt|]. intros act t Step.
  assert (Kept : older area w t).
  { intros x Span. destruct (rooted_protected _ _ _ _ _ _ Layout Contract Span)
      as [Outside NoPoll].
    rewrite <- (Older _ Span).
    exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Attempt Outside NoPoll Step). }
  rewrite (audit_decode_sound rt h _ _ _ Decoded) in Step.
  split.
  - split; [|exact Kept]. eapply recover_frame_sound; [exact Fit|exact Known| |exact Step].
    exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Fit Poll Learned Permit Step).
  - intros target ->. split; [|exact Kept].
    exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved Step).
Qed.
