(** A direct call can pass a pointer to another function.
    Its address may have changed. The checker requires the
    lower word to come from a pointer argument in the same
    register. A callee can pass the lower word back if its
    return instructions satisfy the same test. The caller
    still needs to check the address it receives. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState
  Amd64AuditFacts Amd64AuditClaims Amd64AuditSpans Amd64AuditTransfer
  Amd64AuditDecode Amd64AuditCheck Amd64AuditRun Amd64FipStack
  Amd64FipPush Amd64FipFacts.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Passing arguments

    The ABI assigns registers for the lower words.
    We compare the callee's list with the caller's and
    check the origin of each word just before the push.
    The push changes the stack pointer alone. *)

Definition pass_roots a b k :=
  forallb (fun r => supplied a r && negb (gpr_eqb r RSP) && at_input k r 0)
    (root_registers b).

Definition ready_inputs a b k :=
  ready_call (stack_depth a) k && pass_roots a b k.

Lemma ready_inputs_sound area a b n w k v address :
  rooted_stack area a n w -> rooted_facts area a w k v ->
  ready_inputs a b k = true ->
  prepared (stack_depth a) w v /\ forwards a b w (child w v address).
Proof.
  intros Layout Facts. unfold ready_inputs, pass_roots.
  rewrite andb_true_iff, forallb_forall. intros [Ready Pass].
  split; [exact (rooted_ready_call_sound _ _ _ _ _ _ Layout Facts Ready)|].
  intros r Input. specialize (Pass _ Input).
  rewrite !andb_true_iff, negb_true_iff, supplied_spec in Pass.
  destruct Pass as [[Root Other] Same]. split; [exact Root|].
  unfold root_word, child, pushed. cbn [initial].
  rewrite get_set_reg_other by (intros ->; discriminate).
  exact (input_matches _ _ _ _ (proj1 (proj2 (proj1 Facts))) Same).
Qed.

(** ## Returning a pointer

    A function that promises to return its first lower
    word must prove that RCX holds this input on every
    path to a return. A fault or an infinite loop never
    supplies a result to the suspended caller. *)

Definition check_lower a (promised : bool) k op :=
  match op with
  | Return => negb promised || (supplied a RCX && at_input k RCX 0)
  | _ => true
  end.

Definition returned_lower a (promised : bool) w t :=
  promised = true -> In RCX (root_registers a) /\ get_reg S64 RCX t = root_word w RCX.

Lemma check_lower_sound rt h a promised w k op v target t :
  holds_all a w k v -> check_lower a promised k op = true ->
  audit_step rt h op v = Some (Stop (Returned target),t) ->
  returned_lower a promised w t.
Proof.
  intros [_ [Known _]] Check Step ->.
  destruct (audit_ret _ _ _ _ _ _ Step) as [-> _].
  cbn [check_lower negb orb] in Check.
  rewrite andb_true_iff, supplied_spec in Check. destruct Check as [Root Same].
  split; [exact Root|]. cbn [audit_step] in Step.
  destruct (accessible _ _ _); [|discriminate]. injection Step as <- <-.
  rewrite get_set_reg_other by discriminate.
  exact (input_matches _ _ _ _ Known Same).
Qed.

(** We drop every checked span at a call. A returned
    [[capability]] supplies an origin for RCX. It grants
    no access until the caller checks an address again. *)

Definition restore_lower k :=
  Knowledge (remember_reg (words k) RCX (Some (Origin RCX 0))) [].

Definition resumed_facts a (promised : bool) k :=
  let post := after_call (stack_depth a) k in
  if promised then restore_lower post else post.

Lemma remember_lower area a w k t :
  rooted_facts area a w k t -> get_reg S64 RCX t = root_word w RCX ->
  rooted_facts area a w (restore_lower k) t.
Proof.
  intros [[Safe [Known [Inside _]]] Live] Same.
  split; [|exact Live]. split; [exact Safe|].
  split; [|split; [exact Inside|constructor]].
  eapply remember_reg_sound; [exact Known|intros; reflexivity|apply kept_slots_same; reflexivity|].
  intros o Eq. injection Eq as <-. rewrite Same. symmetry. apply input_word.
Qed.

Theorem resume_inputs_sound area a b n w k v address promised t :
  rooted_stack area a n w -> prepared (stack_depth a) w v ->
  rooted_facts area a w k v -> rooted_resumed area a w v t ->
  forwards a b w (child w v address) ->
  returned_lower b promised (child w v address) t ->
  rooted_facts area a w (resumed_facts a promised k) t.
Proof.
  intros Layout Ready Before Resume Pass Result.
  pose proof (rooted_after_call_sound _ _ _ _ _ _ _ Layout Ready Before Resume) as Kept.
  destruct promised; [|exact Kept]. destruct (Result eq_refl) as [Root Same].
  apply remember_lower; [exact Kept|]. now rewrite Same, (proj2 (Pass _ Root)).
Qed.
