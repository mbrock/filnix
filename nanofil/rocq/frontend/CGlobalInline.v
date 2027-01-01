(** Inlining splits a caller around each admitted call. The prefix
    takes copies of the arguments and the suffix receives the returns
    through phis. We check both pieces and the callee between them. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate TermCfg GetterSource GetterCopies.
From Opt Require Import Inline.
From Frontend Require Import CGlobalTerms CGlobalCallee.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma component i xs : Forall clean xs -> success clean (nth_opt i xs).
Proof. revert xs. induction i; intros [|x xs] H; try exact I; unpack; [assumption|now apply IHi]. Qed.

Lemma joined res rs : clean res -> Forall edge rs -> Forall clean (join_phis res rs).
Proof.
  intros H R. destruct res as [|s|f [|x [|y [|]]]|]; try constructor; try solve [cbn [join_phis]; destruct (String.eqb s "void"); constructor].
  - destruct x as [| | |xs]; try constructor. cbn [join_phis]. destruct (String.eqb _ _); [|constructor].
    unpack. assert (X : Forall clean xs) by assumption. clear - X R. generalize 0%nat.
    induction X as [|r xs H A IH]; intro i; [constructor|]. specialize (IH (S i)).
    destruct r as [| |h [|d [|k [|]]]|]; try exact IH. cbn beta iota zeta.
    destruct (String.eqb h "result"); [|exact IH]. unpack. assemble.
    apply Forall_flat_map. eapply Forall_impl; [|exact R]. intros [l [vs|]] [L V]; [|constructor]. cbn in L,V |- *.
    pose proof (component i vs V). destruct (nth_opt i vs); [|constructor]. cbn [success] in *. assemble.
  - cbn [join_phis]. destruct (String.eqb f "result"); [|destruct x; constructor]. unpack.
    destruct x; assemble.
    all: apply Forall_flat_map; eapply Forall_impl; [|exact R]; intros [l [[|v [|]]|]] [L V];
      cbn [fst snd success] in *; unpack; assemble.
  - destruct x; constructor.
Qed.

Definition good ci := clean (ci_func ci).
Lemma admitted pol cs bg ins acc pre res args ci bg1 post : table good cs -> Forall clean ins -> Forall clean acc ->
  find_admitted_call pol cs bg ins acc = Some (pre,res,args,ci,bg1,post) ->
  Forall clean pre /\ clean res /\ Forall clean args /\ good ci /\ Forall clean post.
Proof.
  intros T A. revert acc. induction A as [|i xs H A IH]; intros acc B E; [discriminate|].
  specialize (IH (i::acc) (Forall_cons _ H B)).
  destruct i as [| |f [|r [|[| |g [|n [|]]|] [|[| | |vs] [|]]]]|]; try now apply IH.
  cbn [find_admitted_call] in E. destruct (_ && _); [|now apply IH].
  destruct (nm_find n cs) eqn:N; [|now apply IH]. destruct (admit_callee _ _ _ _); [|now apply IH].
  injection E as <- <- <- <- <- <-. unpack. unfold rev'. rewrite <- rev_alt.
  repeat split; auto using Forall_rev. exact (T _ _ N).
Qed.

Lemma label fuel p ns used base : clean (join_label fuel p ns used base).
Proof. revert base. induction fuel; intro base; cbn [join_label]; [constructor|]. destruct (_ && _); auto using symbol. Qed.
Lemma fresh fuel tag n ns used : clean (snd (fresh_prefix fuel tag n ns used)).
Proof.
  revert n. induction fuel; intro n; cbn [fresh_prefix]; [apply label|].
  destruct (negb _); [apply label|apply IHfuel].
Qed.

Lemma pieces fuel pol cs used count b st out last st1 : table good cs -> body b ->
  block_inlined fuel pol cs used count b st = Some (out,last,st1) -> Forall body out /\ clean last.
Proof.
  intro T. revert b st out last st1. induction fuel as [|fuel IH]; intros b st out last st1 B E.
  { injection E as <- <- <-. split; [now constructor|exact (proj1 B)]. }
  cbn [block_inlined] in E.
  destruct (find_admitted_call _ _ _ _ _) as [[[[[[pre res] args] ci] bg] post]|] eqn:F;
    [|injection E as <- <- <-; split; [now constructor|exact (proj1 B)]].
  destruct B as (L & P & A & J).
  destruct (admitted _ _ _ _ _ _ _ _ _ _ _ T A (Forall_nil _) F) as (U & R & V & C & W).
  match type of E with context [fresh_prefix ?z ?tag ?n ?ns ?u] =>
    pose proof (fresh z tag n ns u) as K; destruct (fresh_prefix z tag n ns u) as [[num p] join] end.
  cbn [snd] in K. destruct (rename_callee _ _ _) as [[[[|entry rest] params] rs]|] eqn:D; try discriminate.
  destruct (callee _ _ _ _ _ _ K C D) as (G & Q & S1).
  destruct (make_param_copies _ _) eqn:X; [|discriminate].
  destruct (block_inlined _ _ _ _ _ _ _) as [[[more tail] status]|] eqn:Y; [|discriminate].
  injection E as <- <- <-. destruct (IH (mkTBlock join (join_phis res rs) post (tb_jump b)) _ _ _ _
    (conj K (conj (joined _ _ R S1) (conj W J))) Y) as [M Z].
  split; [|exact Z]. constructor; [|exact (proj2 (Forall_app body (entry::rest) more) (conj G M))].
  unfold body. cbn [tb_label tb_phis tb_insts tb_jump]. repeat split; try assumption.
  - apply Forall_app. split; [exact U|exact (param_copies _ _ _ Q V X)].
  - pose proof (proj1 (Forall_inv G)). assemble.
Qed.

Lemma moved moves b : table clean moves -> body b -> clean (block_term (move_block_phis moves b)).
Proof.
  intros T (L & P & A & J). unfold block_term,move_block_phis. cbn [tb_label tb_phis tb_insts tb_jump]. assemble.
  refine (across _ _ _ _ P _). intros [| |f [|d [|k [|[| | |xs] [|]]]]|] H; try exact H.
  destruct (String.eqb f "phi") eqn:F; [|exact H]. apply String.eqb_eq in F. subst f. unpack. assemble.
  refine (across clean _ _ xs ltac:(assumption) _). intros a C.
  destruct (pair_parts a) as [[x v]|] eqn:E; [|exact C]. destruct (pair _ _ _ C E) as [X V].
  destruct (nm_find x moves) eqn:N; [pose proof (T _ _ N)|]; assemble.
Qed.

Definition state (s : list tblock * list (term * term) * inline_state) :=
  Forall body (fst (fst s)) /\ Forall (fun p => clean (snd p)) (snd (fst s)).

Theorem inline rt tag policy orig cs fn rs : table good cs -> clean fn ->
  success (fun p => clean (fst p)) (inline_func rt tag policy orig cs fn rs).
Proof.
  intros T H. destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact I.
  cbn [inline_func]. destruct (negb _); [exact I|]. destruct (map_option _ _) eqn:E; [|exact I].
  destruct (negb _); [exact H|]. unpack. pose proof (blocks xs _ ltac:(assumption) E) as B.
  match goal with |- context [fold_left ?step ?bs ?init] =>
    assert (A : success state (fold_left step bs init));
    [|destruct (fold_left step bs init) as [[[out moves] st]|]; [|exact I]] end.
  - refine (folded _ _ _ _ _ _ B _); [|split; constructor].
    intros [[[bs mv] st]|] b S1 C; [|exact I]. cbn beta iota zeta.
    destruct (block_inlined _ _ _ _ _ _ _) as [[[more last] status]|] eqn:Y; [|exact I].
    destruct (pieces _ _ _ _ _ _ _ _ _ _ T C Y) as [M Z]. destruct S1 as [U V].
    split; cbn [fst snd].
    + rewrite rev_append_rev. apply Forall_app. split; [now apply Forall_rev|exact U].
    + destruct (term_eqb _ _); [exact V|now constructor].
  - destruct A as [U V]. cbn [fst snd] in U,V. cbn [success fst]. assemble.
    rewrite map_map. unfold rev'. rewrite <- !rev_alt. refine (across _ _ _ _ (Forall_rev U) _).
    intros b C. apply moved; [apply build; now apply Forall_rev|exact C].
Qed.
