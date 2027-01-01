(** The simplifier substitutes values in calls, assembly inputs and phi
    pairs as well as arithmetic instructions. A phi can install a new
    replacement only after it finds a single distinct non-self value. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Backend Require OrderNames.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress CGlobalCallee CGlobalCode CGlobalArithmetic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma sub reps v : table clean reps -> clean v -> clean (subst_val reps v).
Proof.
  intros R V. unfold subst_val. destruct (tmp_name v) as [|t [|]]; try exact V.
  destruct (nm_find _ _) eqn:E; [exact (R _ _ E)|exact V].
Qed.
Lemma replacement classes k v : clean v -> success clean (replacement_val classes k v).
Proof.
  intro V. destruct v as [| |f [|x [|]]|]; try exact I. cbn [replacement_val].
  destruct (String.eqb _ _); [destruct (nm_find _ _); [destruct (term_eqb _ _); [exact V|exact I]|exact I]|].
  destruct (String.eqb _ _), x; try exact I. branches; cbn [success]; assemble.
Qed.
Lemma args reps xs : table clean reps -> Forall clean xs ->
  Forall clean (map (fun p => match pair_parts p with Some (l,v) => TApp "-" [l;subst_val reps v] | None => p end) xs).
Proof.
  intros R A. refine (across _ _ _ _ A _). intros p P. destruct (pair_parts p) as [[l v]|] eqn:E; [|exact P].
  destruct (pair _ _ _ P E) as [L V]. assemble. now apply sub.
Qed.
Lemma instruction reps i : table clean reps -> clean i -> clean (inst_subst reps i).
Proof.
  intros R H. destruct i as [| |f xs|]; try exact H. cbn [inst_subst].
  destruct (_ || _); [destruct xs as [|w [|v [|a [|]]]]; try exact H; unpack; assemble; now apply sub|].
  destruct (String.eqb _ _); [destruct xs as [|k [|a [|s [|al [|]]]]]; try exact H; unpack; assemble; now apply sub|].
  destruct (String.eqb _ _).
  - destruct xs as [|m [|[| | |ins] [|outs [|]]]]; try exact H. unpack. assemble. now apply args.
  - destruct (String.eqb _ _); [|exact H]. destruct xs as [|r [|g [|[| | |vs] [|]]]]; try exact H.
    unpack. assemble; [now apply sub|]. apply Forall_map. eapply Forall_impl with (P:=clean); [|assumption].
    intros [| |h [|k [|v [|]]]|] A; try exact A. destruct (String.eqb _ _); [|exact A]. unpack. assemble. now apply sub.
Qed.

Lemma distinct ps d : Forall clean ps -> Forall clean (sort term_compare (filter (fun v => negb (term_eqb v d))
  (flat_map (fun a => match pair_parts a with Some (_,v) => [v] | None => [] end) ps))).
Proof.
  intro P. apply Forall_forall. intros v V. apply (proj1 (OrderNames.names_present _ _)) in V.
  apply filter_In in V as [V _]. apply in_flat_map in V as (p & I & E).
  destruct (pair_parts p) as [[l x]|] eqn:D; [|contradiction]. destruct E as [<-|[]].
  exact (proj2 (pair _ _ _ (proj1 (Forall_forall _ _) P p I) D)).
Qed.
Definition env (s : nmap term * nmap (list (term * term))) := table clean (fst s) /\ booleans (snd s).
Lemma phi classes s p : env s -> clean p -> clean (fst (fold_phi classes s p)) /\ env (snd (fold_phi classes s p)).
Proof.
  destruct s as [reps bs]. intros S P. destruct p as [| |f [|t [|k [|[| | |ps] [|]]]]|]; try now split.
  cbn [fold_phi]. destruct (String.eqb _ _); [|now split]. destruct (tmp_name t) as [|d [|]] eqn:T; try now split.
  destruct S as [R B]. cbn [fst snd] in *. unpack. pose proof (CGlobalAddress.temps t ltac:(assumption)) as D.
  rewrite T in D. pose proof (args reps ps R ltac:(assumption)) as A. split; [assemble|]. split; cbn [fst snd].
  - pose proof (distinct _ t A) as V. destruct (sort _ _) as [|v [|]]; try exact R.
    pose proof (replacement classes k v (Forall_inv V)) as K. destruct (replacement_val _ _ _); [now apply add|exact R].
  - destruct (filter _ _); [exact B|]. destruct (forallb _ _); [apply add; [exact B|constructor; [exact (Forall_inv D)|constructor]]|exact B].
Qed.
