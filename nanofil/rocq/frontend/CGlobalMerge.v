(** Absorbing a successor concatenates two instruction lists and
    changes predecessor labels in later phis. The new labels come
    from the original traversal order and from the successor jump. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Backend Require OrderNames.
From Opt Require Import Provenance OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalDom CGlobalEdges CGlobalBypass.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma targets j : clean j -> Forall clean (nsort (map target_label (jump_targets j))).
Proof.
  intro H. apply Forall_forall. intros l L. apply (proj1 (OrderNames.names_present _ _)) in L.
  apply in_map_iff in L as (t & <- & I). assert (T : clean t).
  { destruct j as [| |f [|x [|y [|z [|]]]]|]; try contradiction; cbn [jump_targets] in I;
      destruct (String.eqb _ _) in I; try contradiction; unpack; repeat destruct I as [<-|I]; auto; contradiction. }
  destruct t as [| |h [|v [|]]|]; try exact T. cbn [target_label]. destruct (String.eqb _ _); [unpack; assumption|exact T].
Qed.
Lemma rename t b s st : clean b -> clean s -> table body (fst st) -> table body (fst (rename_pred t b s st)).
Proof.
  destruct st as [m ps]. intros B S M. cbn [rename_pred fst]. destruct (nm_find _ _) eqn:E; [|exact M].
  destruct (M _ _ E) as (_ & P & U & J). apply add; [exact M|]. split; [exact S|split; [|now split]].
  refine (across _ _ _ _ P _). intros [| |f [|d [|k [|[| | |vs] [|]]]]|] V; try exact V.
  destruct (String.eqb _ _); [|exact V]. unpack. assemble. apply Forall_map. eapply Forall_impl with (P:=clean); [|assumption].
  intros a A. destruct (pair_parts _) as [[p v]|] eqn:D; [|exact A]. destruct (pair _ _ _ A D) as [X Y].
  destruct (term_eqb _ _); assemble.
Qed.
Lemma absorb fuel entry b st : clean b -> table body (as_index st) -> table body (as_index (absorb_one fuel entry b st)).
Proof.
  intro B. revert st. induction fuel as [|fuel IH]; intros st M; [exact M|]. cbn [absorb_one].
  destruct (nm_find b _) as [bb|] eqn:E; [|exact M]. destruct (tb_jump bb) as [| |jf [|t [|]]|]; try exact M.
  destruct (negb _); [exact M|]. destruct (preds_of _ _) as [|p [|]]; try exact M. destruct (negb _); [exact M|].
  destruct (nm_find t _) as [tb|] eqn:G; [|exact M]. destruct (tb_phis tb); [|exact M]. destruct (negb _); [exact M|].
  destruct (M _ _ E) as (_ & P & U & _). destruct (M _ _ G) as (_ & _ & V & J).
  match goal with |- context [fold_left ?step ?ss ?init] =>
    assert (K : table body (fst (fold_left step ss init))); [|destruct (fold_left step ss init) as [next ps]] end.
  { refine (folded clean (fun r => table body (fst r)) _ _ _ _ (targets _ J) _).
    - intros; now apply rename.
    - apply add; [now apply remove_key|]. split; [exact B|split; [exact P|split; [now apply Forall_app|exact J]]]. }
  destruct (nm_find t (as_jump_of st)); apply IH; exact K.
Qed.

Lemma merge bs rs : Forall body bs -> Forall body (fst (fst (merge_blocks bs rs))).
Proof.
  intro H. destruct bs as [|b bs]; [exact H|]. unfold merge_blocks.
  assert (L : Forall clean (map tb_label (b::bs))) by (refine (across _ _ _ _ H _); intros x X; apply X).
  match goal with |- context [bs_index ?st] => assert (B : bypassed st) end.
  { refine (folded _ bypassed _ _ _ _ L _); [intros; now apply bypass|split; [now apply indexed|now apply edges]]. }
  match goal with |- context [as_moves ?st] => assert (A : table body (as_index st)) end.
  { refine (folded _ (fun st => table body (as_index st)) _ _ _ _ L _); [intros; now apply absorb|apply B]. }
  destruct (_ && _); [exact H|]. apply Forall_flat_map,Forall_forall. intros l _. destruct (nm_find _ _) eqn:E;
    [constructor; [exact (A _ _ E)|constructor]|constructor].
Qed.
