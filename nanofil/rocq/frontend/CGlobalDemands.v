(** Resolving an integer's capability follows definitions in the
    original function. A phi records its fresh destination before the
    recursive calls so a loop can reuse that name. The query itself
    only selects a definition and need not satisfy the invariant. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Frontend Require Import CLaunder CGlobalTerms CGlobalCallee CGlobalShadows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition valid st := table clean (ds_reals st) /\ table clean (ds_loads st) /\
  table (fun p => clean (fst p) /\ Forall clean (snd p)) (ds_phis st) /\
  table (fun p => clean (fst p) /\ clean (snd p)) (ds_itops st).
Definition answer (r : term * demand_st) := clean (fst r) /\ valid (snd r).
Lemma fresh_state st : valid st -> answer (ds_fresh st).
Proof.
  intro S. unfold ds_fresh. pose proof (fresh (ds_ufuel st) "lc" (ds_used st) (ds_n st)) as F.
  destruct (fresh_prefixed _ _ _ _). split; [exact F|exact S].
Qed.
Lemma real t v st : clean v -> valid st -> valid (ds_put_real t v st).
Proof. intros V [R S]. split; [now apply add|exact S]. Qed.
Lemma zero t st : valid st -> answer (const_term 0, ds_put_real t (const_term 0) st).
Proof. intro S. split; [|apply real; [|exact S]]; cbn [fst const_term]; assemble. Qed.
Lemma load t c st : clean c -> valid st -> answer (tmp c,ds_put_real t (tmp c) (ds_put_load t c st)).
Proof.
  intros C (R & L & P). split; [cbn [fst tmp]; assemble|]. apply real; [unfold tmp; assemble|].
  split; [exact R|split; [now apply add|exact P]].
Qed.
Lemma put_phi t c xs st : clean c -> Forall clean xs -> valid st -> answer (tmp c,ds_put_phi t c xs st).
Proof.
  intros C X (R & L & P & D). split; [cbn [fst tmp]; assemble|]. split; [exact R|split; [exact L|]].
  split; [apply add; [exact P|now split]|exact D].
Qed.

Local Ltac recur IH S := match goal with |- answer (match resolve_real ?n ?an ?v ?s with _ => _ end) =>
  let H := fresh in pose proof (IH v s S) as H; destruct (resolve_real n an v s); destruct H as [X Y];
  split; [exact X|apply real; [exact X|exact Y]] end.
Local Ltac fallback IH S := destruct (an_state _ _); try solve [apply zero; exact S];
  destruct (find _ _); [recur IH S|now apply zero].

Lemma resolve fuel an v st : analysis an -> valid st -> answer (resolve_real fuel an v st).
Proof.
  intro A. revert v st. induction fuel as [|fuel IH]; intros v st S;
    assert (Z : answer (const_term 0,st)) by (split; [cbn [fst const_term]; assemble|exact S]).
  { exact Z. }
  cbn [resolve_real]. destruct (tmp_name v) as [|t [|]]; try exact Z.
  destruct (nm_find t (ds_reals st)) eqn:E; [split; [exact (proj1 S _ _ E)|exact S]|].
  destruct (nm_find t (la_defs an)) as [inst|] eqn:G; [|exact Z]. pose proof (proj1 A _ _ G) as K.
  destruct inst as [| |f [|d [|k [|op rest]]]|]; try exact Z.
  destruct rest as [|[| | |args] [|]]; destruct op as [| |lf os|ins]; try exact Z.
  { destruct (String.eqb _ _); [|exact Z]. unpack.
    pose proof (fresh_state _ S) as D. destruct (ds_fresh st) as [c s1]. destruct D as [C V]. cbn [fst snd] in C,V.
    match goal with |- answer (match ?run with _ => _ end) =>
      assert (H : Forall clean (fst run) /\ valid (snd run)); [|destruct run as [xs next]] end.
    + refine (folded clean (fun p => Forall clean (fst p) /\ valid (snd p)) _ _ _ _ _ _); [|assumption|].
      * intros [ys cur] e [Y U] B. cbn beta iota zeta. destruct (pair_parts e) as [[l val]|] eqn:P; [|now split].
        pose proof (proj1 (pair _ _ _ B P)) as L. cbn [fst snd] in Y,U.
        match goal with |- context [match ?r with (_,_) => _ end] =>
          assert (Q : answer r); [destruct (an_state _ _); [|now apply IH|]; split; [cbn [fst const_term]; assemble|exact U|cbn [fst const_term]; assemble|exact U]|destruct r] end.
        destruct Q as [X W]. split; [cbn [fst] in *; assemble|exact W].
      * split; [constructor|apply real; [unfold tmp; assemble|exact V]].
    + apply put_phi; [exact C|apply Forall_rev; apply H|apply H]. }
  all: destruct (String.eqb _ _); [|exact Z]; destruct (_ && _);
    [destruct args as [|p [|]]; try solve [apply zero; exact S]; unpack; split; [assumption|now apply real]|].
  all: destruct (is_atom _ _); [destruct args as [|src [|]]; try solve [apply zero; exact S]; recur IH S|]; try solve [fallback IH S].
  destruct os as [|ty [|]]; try solve [fallback IH S].
  destruct args as [|x [|]].
  { destruct (an_state an (tmp t)); now apply zero. }
  2: fallback IH S.
  destruct (String.eqb _ _); [|fallback IH S].
  destruct (tmp_name x) as [|a [|]]; try now apply zero. destruct (tracked_shadow _ _); [|now apply zero].
  pose proof (fresh_state _ S) as D. destruct (ds_fresh st). apply load; apply D.
Qed.
