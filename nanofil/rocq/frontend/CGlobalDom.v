(** A successful dominator visit finds the block in the original index.
    This lookup justifies the label that the walk puts on the new block,
    even though the walk got that label from a separate graph. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalWalk CGlobalArithmetic CGlobalFacts CGlobalOperands CGlobalInstructions.
Import ListNotations.
Local Open Scope list_scope.

Definition index (bs : list tblock) := nm_of_list (map (fun b => (tb_label b,b)) bs).
Lemma indexed bs : Forall body bs -> table body (index bs).
Proof. intro H. apply build,Forall_map. exact H. Qed.
Lemma label bs l b : Forall body bs -> nm_find l (index bs) = Some b -> clean l.
Proof. intros H E. refine (labels _ _ l b E). refine (across _ _ _ _ H _). intros x X. apply X. Qed.

Lemma walk fuel kids bs cls filc l a s : Forall body bs -> available a -> valid s ->
  success valid (walk_dom fuel kids (index bs) cls filc l a s).
Proof.
  intro H. revert l a s. induction fuel as [|fuel IH]; intros l a s A S; [exact I|].
  cbn [walk_dom]. destruct (nm_find l (index bs)) as [b|] eqn:E; [|exact I].
  destruct (indexed _ H _ _ E) as (_ & P & U & J). destruct S as (R & B & F & W).
  match goal with |- context [fold_left ?step (tb_phis b) ?init] =>
    assert (Q : Forall clean (fst (fold_left step (tb_phis b) init)) /\ env (snd (fold_left step (tb_phis b) init)));
    [|destruct (fold_left step _ init) as [ps [reps bools]]] end.
  { refine (folded clean (fun p => Forall clean (fst p) /\ env (snd p)) _ _ _ _ P _).
    - intros [xs rb] p [X Y] C. pose proof (phi cls rb p Y C) as G. cbn beta iota zeta.
      destruct (fold_phi _ _ _) as [q next]. split; [constructor; [apply G|exact X]|apply G].
    - split; [constructor|now split]. }
  destruct Q as [L [T V]].
  match goal with |- context [fold_insts _ _ _ _ ?st _ _] =>
    assert (K : CGlobalFacts.valid st) by (split; [exact T|split; [exact V|now split]]);
    pose proof (insts l cls filc _ _ _ [] A K U (Forall_nil _)) as G end.
  destruct (fold_insts _ _ _ _ _ _ _) as [[xs a1] s1]. destruct G as (X & A1 & R1 & B1 & F1 & W1).
  cbn [fst snd] in *. pose proof (jump _ (ws_bools s1) _ (ws_folded s1) _ R1 F1 J) as Y.
  destruct (fold_jump _ _ _ _ _) as [j flag]. destruct (nm_find l kids); [|exact I].
  eapply folded with (P:=fun _ => True).
  - intros [t|] c Z _; [apply IH; [exact A1|exact Z]|exact I].
  - apply Forall_forall; auto.
  - split; [exact R1|split; [exact B1|split; [exact F1|]]]. apply add; [exact W1|].
    split; [exact (label _ _ _ H E)|]. split; [cbn [tb_phis]; unfold rev'; rewrite <- rev_alt; now apply Forall_rev|now split].
Qed.

Lemma function_fold cls filc bs g idom : Forall body bs ->
  success (fun p => Forall body (fst (fst p)) /\ table clean (snd (fst p))) (fold_func cls filc bs g idom).
Proof.
  intro H. unfold fold_func. destruct (dom_children _ _) as [kids|]; [|exact I]. fold (index bs).
  match goal with |- context [walk_dom ?fuel _ _ _ _ ?l ?a ?s] =>
    pose proof (walk fuel kids _ cls filc l a s H ltac:(split; apply empty) ltac:(repeat first [apply empty|split])) as K end.
  destruct (walk_dom _ _ _ _ _ _ _ _) as [st|]; [|exact I]. destruct K as (R & _ & _ & W).
  split; [|exact R]. refine (across _ _ _ _ H _). intros b B. destruct (nm_find _ _) eqn:E; [exact (W _ _ E)|exact B].
Qed.
