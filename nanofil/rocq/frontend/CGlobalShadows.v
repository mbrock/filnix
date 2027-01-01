(** The laundering analysis consults promoted blocks and source records
    to decide which slots need shadows. Only the original blocks supply
    definitions to the rewrite. The analysis generates every shadow
    name from a prefix and a counter. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Frontend Require Import CLaunder CGlobalTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma fresh fuel prefix used n : clean (fst (fresh_prefixed fuel prefix used n)).
Proof.
  revert n. induction fuel as [|fuel IH]; intro n; cbn [fresh_prefixed]; [constructor|].
  destruct (nm_mem _ _); [apply IH|constructor].
Qed.
Definition analysis an := table clean (la_defs an) /\ table clean (la_shadows an) /\
  table (Forall clean) (la_alloc_shadows an).
Lemma shadows params bs promoted rs : Forall body bs -> analysis (run_analysis params bs promoted rs).
Proof.
  intro H. unfold run_analysis.
  match goal with |- analysis (match ?r with _ => _ end) => destruct r as [roots addrs] end.
  match goal with |- analysis (match ?r with _ => _ end) =>
    assert (A : Forall (fun p => clean (snd p)) (fst r)); [|destruct r as [ps n]] end.
  { eapply folded with (P:=fun _ => True) (Q:=fun st => Forall (fun p => clean (snd p)) (fst st));
      [|apply Forall_forall; auto|constructor].
    intros [acc k] slot K _. cbn beta iota zeta.
    match goal with |- context [fresh_prefixed ?fuel ?pre ?used ?n] => pose proof (fresh fuel pre used n) as F end.
    destruct (fresh_prefixed _ _ _ _). now constructor. }
  unfold analysis. cbn [la_defs la_shadows la_alloc_shadows fst] in *. split.
  - refine (folded body (table clean) _ _ _ _ H _); [|apply empty]. intros m b M (_ & P & U & _).
    refine (folded clean (table clean) _ _ _ _ _ M); [|now apply Forall_app].
    intros cur i C I. destruct (inst_def_name i); [now apply add|exact C].
  - split; [apply build,Forall_rev; exact A|]. refine (folded _ (table (Forall clean)) _ _ _ _ A _); [|apply empty].
    intros m [slot sh] M S. cbn beta iota zeta. destruct (pair_parts slot) as [[a off]|]; [|exact M].
    apply add; [exact M|]. constructor; [exact S|]. destruct (nm_find a m) eqn:E; [exact (M _ _ E)|constructor].
Qed.
Lemma tracked an x : analysis an -> success clean (tracked_shadow an x).
Proof.
  intros [_ [M _]]. unfold tracked_shadow. destruct (nm_find x _) as [[a off]|]; [|exact I].
  destruct (nm_find _ _) eqn:E; [exact (M _ _ E)|exact I].
Qed.
