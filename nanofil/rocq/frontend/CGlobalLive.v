(** The liveness pass decides which instructions to drop. Regardless
    of that decision, each surviving instruction and phi already occurs
    in the input block. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptIr OptCopy Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalCode CGlobalPrune.
Import ListNotations.
Local Open Scope list_scope.

Lemma live pure used l old new xs acc mv : Forall clean xs -> Forall clean acc ->
  Forall clean (fst (live_insts_ctx pure used l old new xs acc mv)).
Proof.
  intro X. revert old new acc mv. induction X as [|i xs I X IH]; intros old new acc mv C; cbn [live_insts_ctx].
  - cbn [fst]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - match goal with |- context [emission_sites_rev _ _ _ (if ?dead then _ else _) _] => destruct dead end;
      destruct (emission_sites_rev _ _ _ _ _); apply IH; [exact C|now constructor].
Qed.
Lemma dead bs rs : Forall body bs -> success bodies (dead_code bs rs).
Proof.
  intro H. unfold dead_code. destruct (map_option _ _); [|exact I]. destruct (forallb _ _); [exact H|].
  unfold bodies. cbn [success fst]. rewrite map_map. refine (across _ _ _ _ H _). intros b (L & P & U & J).
  match goal with |- context [live_insts_ctx ?pure ?used ?l ?i ?j _ _ ?mv] =>
    pose proof (live pure used l i j _ [] mv U (Forall_nil _)) as X end.
  destruct (live_insts_ctx _ _ _ _ _ _ _ _). split; [exact L|split; [apply filtered; exact P|now split]].
Qed.
