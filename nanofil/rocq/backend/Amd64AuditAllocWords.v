(** On a return from allocation we reuse the logical
    input [%rax] for the fresh [[object]]. A register or
    spill slot that happened to hold the old input must
    never acquire the new authority by this change of name.

    We discard those aliases, the caller-saved registers
    and every earlier range claim. The actual return value
    in [%rax] points sixteen bytes below the new base. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64AuditState Amd64AuditTransfer Amd64AuditRegisters
  Amd64AuditClaims Amd64AuditAlloc Amd64AuditAllocFresh Amd64AuditAllocWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Retaining the other words

    We compare the source of each fact with the reused
    index. A fact can refer to the old input even after a
    copy to a different register or an offset calculation. *)

Definition unrelated o :=
  match o with Origin r _ => negb (gpr_eqb r RAX) end.

Definition allocation_words a :=
  let saved := forget a caller_saved in
  Facts (fun r =>
    if gpr_eqb r RAX then Some (Origin RAX (-16))
    else match known_reg saved r with
         | Some o => if unrelated o then Some o else None
         | None => None
         end)
    (filter (fun p => unrelated (snd p)) (slots a)).

Definition allocation_reset k := Knowledge (allocation_words (words k)) [].

Lemma allocation_registers a r o :
  known_reg (allocation_words a) r = Some o ->
  (r = RAX /\ o = Origin RAX (-16)) \/
    (~ In r caller_saved /\ known_reg a r = Some o /\ unrelated o = true).
Proof.
  cbn [allocation_words known_reg]. destruct (gpr_eqb r RAX) eqn:Eq.
  - apply gpr_eqb_eq in Eq. intro Here. injection Here as <-. left. now split.
  - destruct (known_reg (forget a caller_saved) r) as [prev|] eqn:Old; [|discriminate].
    destruct (unrelated prev) eqn:Keep; [|discriminate].
    intro Here. injection Here as <-. right. apply forget_reg in Old. tauto.
Qed.

Lemma allocation_slots a d o :
  In (d,o) (slots (allocation_words a)) <-> In (d,o) (slots a) /\ unrelated o = true.
Proof. cbn [allocation_words slots]. apply filter_In. Qed.

Theorem no_stale_allocation_alias a r d :
  (known_reg (allocation_words a) r = Some (Origin RAX d) -> r = RAX /\ d = -16) /\
  forall offset, ~ In (offset,Origin RAX d) (slots (allocation_words a)).
Proof.
  split.
  - intro Here. apply allocation_registers in Here as [[-> Eq]|(_ & _ & Bad)].
    + injection Eq as ->. now split.
    + discriminate.
  - intros offset Here. apply allocation_slots in Here as [_ Bad]. discriminate.
Qed.

(** ## The helper's result

    Every word we retain has the same interpretation in
    the enlarged world. The one new fact uses the address
    the helper actually returned. *)

Lemma unrelated_word w e o :
  unrelated o = true ->
  word_of (initial (enlarged_world w e)) o = word_of (initial w) o.
Proof.
  destruct o as [r d]. cbn [unrelated word_of]. rewrite negb_true_iff.
  intro Fixed. rewrite enlarged_input; [reflexivity|]. intros ->. discriminate.
Qed.

Lemma result_word a w e :
  allocation_result a w e ->
  get_reg S64 RAX (after_alloc e) =
  word_of (initial (enlarged_world w e)) (Origin RAX (-16)).
Proof.
  intro Done. change (get_reg S64 RAX (after_alloc e) =
    wrap S64 (root_word (enlarged_world w e) RAX + -16)).
  rewrite (enlarged_result _ _ _ Done).
  unfold allocation_base. replace (get_reg S64 RAX (after_alloc e) + 16 + -16)
    with (get_reg S64 RAX (after_alloc e)) by lia.
  now rewrite wrap_small by apply get_reg_range.
Qed.

Theorem allocation_reset_sound a w e k :
  allocation_result a w e -> holds_all a w k (before_alloc e) ->
  holds_all (enlarged_bounds a) (enlarged_world w e) (allocation_reset k) (after_alloc e).
Proof.
  intros Done (_ & Known & Inside & _).
  assert (Kept : kept_slots (initial w) (before_alloc e) (after_alloc e) (words k)).
  { apply (kept_slots_inside _ _ _ _ _ Inside).
    intros x At. apply (alloc_keep_stack _ _ _ Done). unfold sp. lia. }
  split; [apply preserves_same; reflexivity|].
  split.
  - constructor.
    + intros r o Here.
      apply allocation_registers in Here as [[-> ->]|(Saved & Reg & Keep)].
      * exact (result_word _ _ _ Done).
      * rewrite (alloc_registers _ _ _ Done r Saved), (unrelated_word _ _ _ Keep).
        exact (holds_reg _ _ _ Known _ _ Reg).
    + intros d o Here. apply allocation_slots in Here as [Slot Keep].
      rewrite (unrelated_word _ _ _ Keep).
      exact (kept_slot_sound _ _ _ _ _ _ Known Kept Slot).
  - split; [|constructor]. intros d o Here.
    apply allocation_slots in Here as [Slot _]. exact (Inside _ _ Slot).
Qed.
