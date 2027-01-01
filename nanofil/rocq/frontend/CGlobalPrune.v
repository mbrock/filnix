(** Pruning drops blocks and incoming edges. When one value remains
    in a phi, the simplifier can substitute it throughout the function.
    We follow this value through sorting and the replacement chain. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptIr OptCopy Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalCode CGlobalReps CGlobalSubst CGlobalOperands CGlobalDom.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition bodies (p : list tblock * list term) := Forall body (fst p).
Lemma prune bs rs : Forall body bs -> success bodies (prune_blocks bs rs).
Proof.
  intro H. unfold prune_blocks. destruct (term_cfg _) as [g|]; [|exact I].
  destruct (partition _ _) as [xs ys] eqn:P. assert (X : Forall body xs).
  { apply Forall_forall. intros b I. apply (proj1 (Forall_forall _ _) H).
    apply (proj2 (elements_in_partition _ _ P b)). now left. }
  match goal with |- success _ (if ?test then Some (?out,_) else _) =>
    enough (A : Forall body out) by (destruct test; exact A) end.
  refine (across _ _ _ _ X _). intros b (L & Q & U & J). split; [exact L|split; [|now split]].
  refine (across _ _ _ _ Q _). intros [| |f [|d [|k [|[| | |ps] [|]]]]|] K; try exact K.
  destruct (String.eqb _ _); [|exact K]. unpack. assemble. now apply filtered.
Qed.

Lemma trivial cls bs rs : Forall body bs -> success bodies (trivial_phis_simp cls bs rs).
Proof.
  intro H. unfold trivial_phis_simp.
  match goal with |- success _ (match ?ps with _ => _ end) =>
    assert (A : Forall (fun p => clean (snd p)) ps); [|destruct ps; [exact H|]] end.
  - apply Forall_flat_map. eapply Forall_impl; [|exact H]. intros b (_ & P & _).
    apply Forall_flat_map. eapply Forall_impl; [|exact P]. intros [| |f [|d [|k [|[| | |ps] [|]]]]|] K; try constructor.
    destruct (String.eqb _ _), (tmp_name d) as [|x [|]]; try constructor. unpack.
    pose proof (distinct ps d ltac:(assumption)) as V. destruct (sort _ _) as [|v [|]]; try constructor.
    pose proof (replacement cls k v (Forall_inv V)) as R. destruct (replacement_val _ _ _); [constructor; [exact R|constructor]|constructor].
  - destruct (chain_reps _) eqn:C; [|exact I]. destruct (reps_blocks_map _ _) as [[ys sm]|] eqn:E; [|exact I].
    exact (replace _ (chains _ _ A C) _ _ _ H E).
Qed.

Lemma rounds n cls filc bs g idom rs : Forall body bs -> success bodies (fold_rounds n cls filc bs g idom rs).
Proof.
  revert bs g idom rs. induction n as [|n IH]; intros bs g idom rs H; cbn [fold_rounds];
    pose proof (function_fold cls filc _ g idom H) as F; destruct (fold_func _ _ _ _ _) as [[[xs m] flag]|]; try exact I.
  all: destruct F as [X M]; cbn [fst snd] in X,M;
    match goal with |- success _ (match ?r with _ => _ end) =>
      assert (A : success bodies r); [|destruct r as [[ys ctx]|]; [|exact I]] end.
  1,3: destruct (nm_is_empty m); [exact X|]; destruct (reps_blocks_map _ _) as [[zs sm]|] eqn:E; [exact (replace _ M _ _ _ X E)|exact I].
  all: match goal with |- success _ (match ?r with _ => _ end) =>
      assert (B : success bodies r); [|destruct r as [[out ctx1]|]; [|exact I]] end.
  1,3: destruct (_ && _); [exact A|]; pose proof (prune ys ctx A) as P; destruct (prune_blocks _ _) as [[zs ctx2]|]; [apply trivial; exact P|exact I].
  - exact B.
  - destruct n; [exact B|]. destruct flag; [|exact B]. destruct (term_cfg _); [|exact I]. destruct (cfg_idoms _); [apply IH; exact B|exact I].
Qed.
