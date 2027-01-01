(** The inliner changes labels and temporary names but carries global
    references through the callee unchanged. Return operands leave
    their original blocks, so we track the edges to the join as well. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Pizlonate TermCfg GetterSource GetterCopies.
From Opt Require Import Inline.
From Frontend Require Import CGlobalTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma across {X Y} (P : X -> Prop) (Q : Y -> Prop) (f : X -> Y) xs :
  Forall P xs -> (forall x, P x -> Q (f x)) -> Forall Q (map f xs).
Proof. intros H S. apply Forall_map. eapply Forall_impl; eauto. Qed.

Lemma target p t : clean t -> clean (rename_target p t).
Proof.
  intro H. destruct t as [| |f [|x [|]]|]; try now apply prefixed.
  cbn [rename_target]. destruct (String.eqb _ _); [|exact H]. unpack.
  pose proof (prefixed p x ltac:(assumption)). assemble.
Qed.

Lemma jump p t : clean t -> clean (rename_jump p t).
Proof.
  intro H. destruct t as [| |f [|v [|x [|y [|]]]]|]; try now apply renamed.
  - cbn [rename_jump]. destruct (String.eqb _ _); [|now apply renamed]. unpack.
    pose proof (target p v ltac:(assumption)). assemble.
  - cbn [rename_jump]. destruct (String.eqb _ _); [|now apply renamed]. unpack.
    pose proof (renamed p v ltac:(assumption)). pose proof (target p x ltac:(assumption)).
    pose proof (target p y ltac:(assumption)). assemble.
Qed.

Lemma pair a l v : clean a -> pair_parts a = Some (l,v) -> clean l /\ clean v.
Proof.
  destruct a as [| |f [|x [|y [|]]]|]; try discriminate. cbn [pair_parts].
  destruct (String.eqb _ _); [|discriminate]. intros H [= <- <-]. unpack. auto.
Qed.

Definition edge (r : term * option (list term)) := clean (fst r) /\ success (Forall clean) (snd r).

Lemma split p join b : clean join -> body b -> body (fst (rename_block p join b)) /\
  Forall edge (snd (rename_block p join b)).
Proof.
  destruct b as [l ps ins j]. unfold body,rename_block. cbn [tb_label tb_phis tb_insts tb_jump].
  intros J (L & P & A & B). pose proof (prefixed p l L) as K. pose proof (jump p j B) as R.
  match goal with |- context [map ?f ps] => assert (M : Forall clean (map f ps)) end.
  { refine (across _ _ _ _ P _). intros [| |f [|d [|k [|[| | |xs] [|]]]]|] H; try exact H.
    destruct (String.eqb f "phi") eqn:F; [|exact H]. apply String.eqb_eq in F. subst f. unpack.
    pose proof (renamed p d ltac:(assumption)). assemble.
    refine (across clean _ _ xs ltac:(assumption) _). intros a C.
    destruct (pair_parts a) as [[x v]|] eqn:E; [|exact C]. destruct (pair _ _ _ C E) as [X V].
    pose proof (prefixed p x X). pose proof (renamed p v V). assemble. }
  pose proof (across _ _ _ _ A (renamed p)) as I1.
  destruct j as [|s|f [|v [|]]|]; try (destruct (String.eqb s "ret"));
    try solve [cbn [fst snd tb_label tb_phis tb_insts tb_jump]; assemble].
  unpack. pose proof (renamed p v ltac:(assumption)) as V.
  assert (Vs : Forall clean (map (rename_temps p) (listed v))).
  { apply across with (P:=clean); [destruct v; unpack; assemble|apply renamed]. }
  destruct (String.eqb f "ret"); [|destruct (String.eqb f "rets")];
    unfold edge; cbn [fst snd tb_label tb_phis tb_insts tb_jump success]; assemble.
Qed.

Lemma callee p join fn bs ps rs : clean join -> clean fn -> rename_callee p join fn = Some (bs,ps,rs) ->
  Forall body bs /\ Forall clean ps /\ Forall edge rs.
Proof.
  destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try discriminate.
  cbn [rename_callee]. destruct (negb _); [discriminate|]. destruct (map_option _ _) eqn:E; [|discriminate].
  intros J H [= <- <- <-]. unpack. pose proof (blocks xs _ ltac:(assumption) E) as B.
  split; [rewrite map_map; refine (across _ _ _ _ B _); intros b C; exact (proj1 (split p _ _ J C))|].
  split.
  - apply across with (P:=clean); [assumption|]. intros [| |h [|k [|[| |g [|x [|]]|] [|]]]|] K; try exact K.
    destruct (_ && _); [|exact K]. unpack. pose proof (prefixed p x ltac:(assumption)). assemble.
  - apply Forall_concat. rewrite map_map. refine (across _ _ _ _ B _). intros b C. exact (proj2 (split p _ _ J C)).
Qed.
