(** The priority allocator first tries registers that
    could eliminate a [[phi]] move. We show that its
    choices respect the calling convention even when
    a partner has a caller-saved register. A successful
    choice leaves all the assigned intervals disjoint. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition suitable crosses h := crosses = true -> hreg_callee_saved h = true.

Lemma partner_preferences ps rm crosses acc :
  Forall (suitable crosses) acc ->
  Forall (suitable crosses) (partner_regs_acc ps rm crosses acc).
Proof.
  revert acc. induction ps as [|p ps IH]; intros acc Good.
  - cbn [partner_regs_acc]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [partner_regs_acc]. destruct (zmap_find_nat p rm) as [h|]; [|now apply IH].
    destruct (_ && _) eqn:Test; [|now apply IH].
    apply IH. constructor; [|exact Good]. intros ->. now apply andb_true_iff in Test as [Ok _].
Qed.

Lemma dedup_preferences crosses rs seen acc :
  Forall (suitable crosses) rs -> Forall (suitable crosses) acc ->
  Forall (suitable crosses) (dedup_hregs_acc rs seen acc).
Proof.
  intro Good. revert seen acc. induction Good; intros seen acc Ready.
  - cbn [dedup_hregs_acc]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [dedup_hregs_acc]. destruct (hreg_in_list x seen); apply IHGood; auto.
Qed.

Definition preferences partners rm t crosses :=
  let preferred := partner_regs_acc (nset_at t partners) rm crosses [] in
  let base := if crosses then callee_saved_hregs else caller_saved_hregs ++ callee_saved_hregs in
  append_unique_hregs preferred base.

Lemma preferences_safe partners rm t crosses :
  Forall (suitable crosses) (preferences partners rm t crosses).
Proof.
  apply dedup_preferences; [|constructor]. apply Forall_app. split.
  - apply partner_preferences. constructor.
  - destruct crosses.
    + repeat constructor; reflexivity.
    + apply Forall_forall. intros h _ H. discriminate.
Qed.

Theorem choice_safe partners rm t crosses ivs st h :
  pick_free_hreg (preferences partners rm t crosses) ivs st = Some h ->
  suitable crosses h /\ ivals_disjoint ivs (lookup_reg_ivals h st) = true.
Proof.
  pose proof (preferences_safe partners rm t crosses) as Safe.
  induction Safe as [|r rs Good Others IH]; [discriminate|].
  cbn [pick_free_hreg]. destruct (ivals_disjoint ivs (lookup_reg_ivals r st)) eqn:Open; [|exact IH].
  intro Pick. injection Pick as ->. now split.
Qed.

(** ## Updating the table

    The allocator keeps one list of intervals for
    each available register. Updating a slot preserves
    the order of slots and every other register's list. *)

Lemma same_slots st h next :
  map fst (update_reg_ivals h next st) = map fst st.
Proof.
  induction st as [|[r ivs] rest IH]; [reflexivity|].
  cbn [update_reg_ivals map]. destruct (hreg_eqb h r); [reflexivity|].
  cbn [map]. now rewrite IH.
Qed.

Lemma chosen_slot st h next :
  In h (map fst st) ->
  lookup_reg_ivals h (update_reg_ivals h next st) = next.
Proof.
  induction st as [|[r ivs] rest IH]; [contradiction|].
  cbn [map fst In update_reg_ivals]. destruct (hreg_eqb h r) eqn:Eq.
  - cbn [lookup_reg_ivals]. now rewrite Eq.
  - cbn [lookup_reg_ivals]. rewrite Eq. intros [->|Later].
    + rewrite hreg_eqb_refl in Eq. discriminate.
    + now apply IH.
Qed.

Lemma untouched_slot st h next r :
  r <> h ->
  lookup_reg_ivals r (update_reg_ivals h next st) = lookup_reg_ivals r st.
Proof.
  intro Other. induction st as [|[h' ivs] rest IH]; [reflexivity|].
  cbn [update_reg_ivals lookup_reg_ivals].
  destruct (hreg_eqb h h') eqn:Eq; cbn [lookup_reg_ivals].
  - apply hreg_eqb_spec in Eq. subst h'.
    destruct (hreg_eqb r h) eqn:Same; [|reflexivity]. now apply hreg_eqb_spec in Same.
  - now rewrite IH.
Qed.
