(** A chain starts from a key in the copy table. Its first lookup
    therefore succeeds even if a later copy shadows that key. After
    the first step we need only the values stored in the tables. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Copy GetterSource GetterCopies.
From Backend Require OrderNames.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma present {X} (ps : list (name * X)) p : In p ps -> nm_find (fst p) (nm_of_list ps) <> None.
Proof.
  intro H. apply (proj1 (in_rev _ _)) in H. unfold nm_of_list. rewrite nm_find_fold_add.
  induction (rev ps) as [|[k v] xs IH]; [contradiction|]. cbn [lookup]. destruct (name_eqb _ _) eqn:E; [discriminate|].
  destruct H as [<-|H]; [|exact (IH H)]. cbn [fst] in E. unfold name_eqb in E. rewrite term_eqb_refl in E. discriminate.
Qed.

Lemma chain fuel copies reps v path : table clean copies -> table clean reps -> clean v ->
  success (fun p => clean (snd p)) (copy_chain fuel copies reps v path).
Proof.
  intros C R. revert v path. induction fuel as [|fuel IH]; intros v path V; [exact I|]. cbn [copy_chain].
  destruct (tmp_name v) as [|x [|]]; try exact V. destruct (nm_find x reps) eqn:E; [exact (R _ _ E)|].
  destruct (nm_find x copies) eqn:X; [apply IH; exact (C _ _ X)|exact V].
Qed.

Lemma chains ps r : Forall (fun p => clean (snd p)) ps -> chain_reps ps = Some r -> table clean r.
Proof.
  intros A E. enough (G : success (table clean) (chain_reps ps)) by (rewrite E in G; exact G).
  unfold chain_reps. eapply folded with (P:=fun p => In p ps); [|apply Forall_forall; auto|apply empty].
  intros [m|] p M I1; [|exact I]. cbn beta iota zeta.
  match goal with |- context [copy_chain (S ?f) ?c ?r ?v ?path] =>
    assert (H : success (fun p => clean (snd p)) (copy_chain (S f) c r v path));
    [|destruct (copy_chain (S f) c r v path) as [o|]; [|exact I]] end.
  - generalize (S (List.length ps)). intro fuel. cbn [copy_chain].
    change (tmp_name (tmp (fst p))) with [fst p]. cbn beta iota zeta.
    destruct (nm_find (fst p) m) eqn:N; [exact (M _ _ N)|]. pose proof (present _ _ I1) as K.
    destruct (nm_find (fst p) (nm_of_list ps)) eqn:D; [|contradiction].
    exact (chain fuel _ _ _ [fst p] (build _ _ A) M (build _ _ A _ _ D)).
  - cbn [success] in H |- *. eapply folded with (P:=fun _ => True); [intros; apply add; assumption| |exact M].
    apply Forall_forall; auto.
Qed.

Lemma work fuel pending phis users found : table (Forall clean) phis ->
  Forall (fun p => clean (snd p)) found ->
  success (Forall (fun p => clean (snd p))) (phi_worklist fuel pending phis users found).
Proof.
  revert pending phis users found. induction fuel as [|fuel IH]; intros pending phis users found M A; [exact I|].
  destruct pending as [|d rest]; [exact A|]. cbn [phi_worklist].
  destruct (nm_find d phis) as [vs|] eqn:F; [|now apply IH]. cbn [option_map].
  destruct (sort _ _) as [|v [|]] eqn:S; try now apply IH.
  assert (V : clean v).
  { apply (proj1 (Forall_forall _ _) (M _ _ F)).
    assert (In v (sort term_compare (filter (fun v => negb (term_eqb v (tmp d))) vs))) by (rewrite S; now left).
    apply (proj1 (OrderNames.names_present _ _)) in H. now apply filter_In in H as [H _]. }
  apply IH; [|now constructor]. eapply folded with (P:=fun _ => True).
  - intros m u G _. destruct (nm_find u m) eqn:U; [|exact G]. apply add; [exact G|].
    apply Forall_map. eapply Forall_impl; [|exact (G _ _ U)]. cbn. intros x X. destruct (term_eqb _ _); assumption.
  - apply Forall_forall; auto.
  - intros k x E. rewrite nm_find_remove in E. destruct (name_eqb _ _); [discriminate|exact (M _ _ E)].
Qed.

Lemma copied classes k src v : clean src -> copy_value classes k src = Some v -> clean v.
Proof.
  intros H E. destruct src as [| |f [|x [|]]|]; try discriminate. cbn [copy_value] in E.
  destruct (String.eqb f "tmp").
  - destruct (nm_find x classes); [|discriminate]. destruct (term_eqb _ _); [now injection E as <- |discriminate].
  - destruct (String.eqb f "const"),x; try discriminate. destruct (is_atom "w" k); [|destruct (is_atom "l" k)];
      try discriminate; injection E as <-; assemble.
Qed.

Lemma value reps v w : table clean reps -> clean v -> value_reps reps v = Some w -> clean w.
Proof.
  intros M H E. destruct v as [| |f [|x [|]]|]; try discriminate. cbn [value_reps] in E.
  destruct (String.eqb f "tmp"); [|destruct (_ || _) in E; congruence].
  destruct (nm_find x reps) eqn:N; injection E as <-; [exact (M _ _ N)|exact H].
Qed.
