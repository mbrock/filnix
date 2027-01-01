(** Laundering adds pointer operations and capability phis to a
    function. We check the resulting blocks before the module pass
    puts the rewritten function back beside its source records. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Frontend Require Import CLaunder CGlobalTerms CGlobalCode CGlobalCopy CGlobalShadows CGlobalDemands CGlobalRewrite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma block an st b : analysis an -> valid st -> body b -> body (fst (rewrite_block an st b)).
Proof.
  intros A S (L & P & U & J). unfold rewrite_block.
  match goal with |- body (fst (match ?run with _ => _ end)) =>
    assert (H : Forall clean (fst (fst (fst run)))); [|destruct run as [[[xs mv] old] new]] end.
  - refine (folded clean (fun r => Forall clean (fst (fst (fst r)))) _ _ _ _ U _); [|constructor].
    intros [[[acc sites] oi] ni] i C I. cbn beta iota zeta. destruct (emission_sites_rev _ _ _ _ _).
    cbn [fst]. rewrite rev_append_rev,Forall_app. split; [apply Forall_rev; now apply instruction|exact C].
  - split; [exact L|split; [|split; [apply Forall_rev; exact H|exact J]]]. apply Forall_app. split; [exact P|].
    apply Forall_flat_map,Forall_forall. intros p _. destruct (phi_def p) as [|t [|]]; try constructor.
    destruct (nm_find t _) as [[c ins]|] eqn:E; [|constructor]. destruct (proj1 (proj2 (proj2 S)) _ _ E) as [X Y].
    cbn [fst snd] in X,Y. unfold tmp. assemble.
Qed.

Lemma function i rs : code i -> code (fst (launder_func i rs)).
Proof.
  intro H. destruct i as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact H.
  cbn [launder_func]. destruct (String.eqb _ _); [|exact H]. destruct (map_option _ _) as [bs|] eqn:E; [|exact H].
  destruct (has_itop _); [|exact H]. destruct (term_cfg _); [|exact H]. destruct (cfg_idoms _); [|exact H].
  destruct (strict_ssa _ _ _ _ _); [|exact H]. cbn [code] in H. unpack. pose proof (blocks xs _ ltac:(assumption) E) as B.
  match goal with |- context [run_analysis _ _ ?promoted _] => pose proof (shadows params bs promoted rs B) as A end.
  pose proof (demands params bs _ A) as S.
  match goal with |- code (fst (match ?run with _ => _ end)) =>
    assert (K : Forall body (fst run)); [|destruct run as [out mv]] end.
  - refine (folded body (fun p => Forall body (fst p)) _ _ _ _ B _); [|constructor].
    intros [acc sites] b C V. cbn beta iota zeta. pose proof (block _ _ _ A S V) as D.
    destruct (rewrite_block _ _ _). now constructor.
  - cbn [code fst]. assemble. apply encode,Forall_rev. exact K.
Qed.

Theorem launder xs : Forall code xs -> Forall code (launder_module xs).
Proof.
  intro A. unfold launder_module.
  match goal with |- Forall code (match ?run with _ => _ end) =>
    assert (H : Forall code (fst run)); [|destruct run as [ys m]] end.
  - refine (folded code (fun p => Forall code (fst p)) _ _ _ _ A _); [|constructor].
    intros [acc cs] i K I. cbn beta iota zeta.
    destruct i as [| |f [|n [|l [|r [|ps [|bs [|]]]]]]|]; try now constructor.
    destruct (String.eqb f "func"); [|now constructor].
    match goal with |- Forall code (fst (match launder_func ?i ?rs with _ => _ end)) =>
      pose proof (function i rs I) as F; destruct (launder_func i rs) end. now constructor.
  - apply Forall_map. eapply Forall_impl; [|apply Forall_rev; exact H].
    intros [| |f [|n [|l [|]]]|] K; try exact K.
    destruct (String.eqb f "context"); [destruct (nm_find n m)|]; exact K.
Qed.
