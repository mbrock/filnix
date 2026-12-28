(** A caller may use a saved word after a direct call
    only if the whole word lies in its live frame. A slot
    below the stack pointer might now contain the return
    address or a callee's data. We forget its old value. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState
  Amd64AuditFacts Amd64AuditClaims Amd64AuditTransfer Amd64AuditRegisters
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCheck Amd64AuditRun
  Amd64AuditABI Amd64AuditBytes Amd64FipStack Amd64FipPush.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Values across calls

    We require the current thread pointer and the frame's
    live stack pointer at each call site. The test compares
    their origins with the procedure's incoming registers. *)

Definition rooted_facts area a w k v :=
  holds_all a w k v /\ older area w v.

Definition established area depth := rooted_facts area (scalar_bounds depth).

Definition ready_call depth k :=
  at_input k RDI 0 && at_input k RSP (live_delta depth).

Definition live_facts depth k :=
  Facts (known_reg (words k))
    (filter (fun p => live_delta depth <=? fst p) (slots (words k))).

Definition after_call depth k := Knowledge (forget (live_facts depth k) caller_saved) [].

Lemma rooted_ready_call_sound area a n w k v :
  rooted_stack area a n w ->
  rooted_facts area a w k v -> ready_call (stack_depth a) k = true ->
  prepared (stack_depth a) w v.
Proof.
  intros [Layout _] [[_ [Known _]] _] Check. apply andb_true_iff in Check as [Thread SP].
  constructor; [exact (input_matches _ _ _ _ Known Thread)|].
  unfold at_input in SP. apply has_origin_eq in SP.
  rewrite (holds_reg _ _ _ Known _ _ SP).
  change (wrap S64 (sp w + live_delta (stack_depth a)) = sp w + live_delta (stack_depth a)).
  apply wrap_small. unfold live_delta. pose proof (frame_size _ _ _ _ Layout).
  pose proof (room_above _ _ _ _ Layout). pose proof (frame_floor _ _ _ _ Layout).
  pose proof (in_space _ _ _ _ Layout). lia.
Qed.

Lemma ready_call_sound area depth n w k v :
  reserved area depth n w ->
  established area depth w k v -> ready_call depth k = true ->
  prepared depth w v.
Proof.
  intros Layout. apply (rooted_ready_call_sound _ _ _ _ _ _ (scalar_stack _ _ _ _ Layout)).
Qed.

Lemma live_slot depth k d o :
  In (d,o) (slots (live_facts depth k)) ->
  In (d,o) (slots (words k)) /\ live_delta depth <= d.
Proof. unfold live_facts. cbn [slots]. now rewrite filter_In, Z.leb_le. Qed.

Theorem rooted_after_call_sound area a n w k v t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  rooted_facts area a w k v -> rooted_resumed area a w v t ->
  rooted_facts area a w (after_call (stack_depth a) k) t.
Proof.
  intros [Layout _] Ready [(Before & Known & Inside & _) Older] [Regs Restored Bytes].
  pose proof (room_above _ _ _ _ Layout).
  pose proof (active_stack _ _ _ Ready) as Live.
  split.
  - split; [eapply preserves_trans; eassumption|].
    split.
    + apply forget_sound with (v := v); [|exact Regs|].
      * constructor; [exact (holds_reg _ _ _ Known)|].
        intros d o Valid. exact (holds_slot _ _ _ Known _ _ (proj1 (live_slot _ _ _ _ Valid))).
      * intros d o Valid i Bound. destruct (live_slot _ _ _ _ Valid) as [Member Lower].
        specialize (Inside _ _ Member).
        change (bytes t (sp w + d + i) = bytes v (sp w + d + i)).
        apply Bytes. lia.
    + split; [|constructor]. apply forget_inside.
      intros d o Valid. exact (Inside _ _ (proj1 (live_slot _ _ _ _ Valid))).
  - intros x Span. rewrite <- (Older _ Span).
    apply Bytes. pose proof (frame_size _ _ _ _ Layout). unfold live_delta in Live. lia.
Qed.

Theorem after_call_sound area depth n w k v t :
  reserved area depth n w -> prepared depth w v ->
  established area depth w k v -> resumed area depth w v t ->
  established area depth w (after_call depth k) t.
Proof.
  intros Layout Ready Before Resume.
  exact (rooted_after_call_sound _ _ _ _ _ _ _
    (scalar_stack _ _ _ _ Layout) Ready Before (scalar_resumed _ (scalar_bounds depth) _ _ _ Resume)).
Qed.

(** ## Instructions inside an activation

    The normal instruction checker supplies the memory
    permissions and ABI restoration test. The additional
    invariant protects suspended callers through every
    instruction, including polls. *)

Definition scalar_transfer depth :=
  with_saves (fun _ k op => option_map (fun stack => propagate op stack k)
      (permission (scalar_bounds depth) k op)).

Theorem scalar_approved rt h area depth n w k v l pc op post :
  reserved area depth n w -> stack_poll area w rt ->
  established area depth w k v ->
  audit_decode l = Some op -> scalar_transfer depth pc k op = Some post ->
  safe_attempt rt h (scalar_bounds depth) w l v /\
  forall act t, procedure_step rt h l v = Some (act,t) ->
    established area depth w post t /\
    forall target, act = Stop (Returned target) -> call_result area depth w target t.
Proof.
  intros Layout Contract [Known Older] Decoded Next.
  pose proof (placed _ _ _ _ Layout) as Fit.
  pose proof (ordinary_poll _ _ _ _ _ Layout Contract) as Poll.
  destruct (with_saves_inv _ _ _ _ _ Next) as [Saved [next [Transfer ->]]].
  destruct (permission _ _ _) as [stack|] eqn:Test in Transfer; [|discriminate].
  injection Transfer as <-.
  pose proof (permission_sound _ _ _ _ _ _ Fit Known Test) as Permit.
  pose proof (checked_attempt _ h _ _ _ _ _ _ _ Fit Poll Known Decoded Permit) as Attempt.
  split; [exact Attempt|]. intros act t Step.
  assert (Kept : older area w t).
  { intros x Span. destruct (older_protected _ _ _ _ _ _ Layout Contract Span)
      as [Outside NoPoll].
    rewrite <- (Older _ Span).
    exact (step_preserves_byte _ _ _ _ _ _ _ _ _ Attempt Outside NoPoll Step). }
  rewrite (audit_decode_sound rt h _ _ _ Decoded) in Step.
  split.
  - split; [|exact Kept]. eapply recover_frame_sound; [exact Fit|exact Known| |exact Step].
    exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Fit Poll Known Permit Step).
  - intros target ->. split; [|exact Kept].
    exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved Step).
Qed.
