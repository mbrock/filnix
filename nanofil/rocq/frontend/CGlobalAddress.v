(** Local storage replaces an address expression with the name of
    its allocation. We trace that name through the address analysis
    to the destination of an allocation instruction. *)
From Stdlib Require Import List String Bool ZArith Permutation.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate TermCfg Escape GetterSource GetterCopies.
From Backend Require CheckRenewProof OrderNames.
From Frontend Require Import CGlobalTerms CGlobalCallee.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma parts i d k op xs : clean i -> let_parts i = Some (d,k,op,xs) ->
  clean d /\ clean k /\ clean op /\ Forall clean xs.
Proof.
  destruct i as [| |h [|x [|y [|z [|[| | |vs] [|]]]]]|]; try discriminate.
  cbn [let_parts]. destruct (String.eqb _ _); [|discriminate]. intros H [= <- <- <- <-]. unpack. auto.
Qed.
Lemma temps t : clean t -> Forall clean (tmp_name t).
Proof.
  destruct t as [| |f [|x [|]]|]; intro H; try constructor. cbn [tmp_name]. destruct (String.eqb _ _); unpack; assemble.
Qed.
Lemma sorted {X} (P : X -> Prop) cmp xs : Forall P xs -> Forall P (msort cmp xs).
Proof. rewrite !Forall_forall. intros H x I. apply H. exact (Permutation_in x (CheckRenewProof.msort_perm _ _) I). Qed.
Lemma firsts {X} (P : term * X -> Prop) xs : Forall P xs -> Forall P (first_of_key xs).
Proof.
  intro H. induction H; [constructor|]. cbn [first_of_key]. destruct (first_of_key _) as [|y ys]; [now constructor|].
  destruct (term_eqb _ _); constructor; auto. exact (Forall_inv_tail IHForall).
Qed.

Definition root (r : term * Z) := clean (fst r).
Lemma layers fuel edges layer m : Forall (fun p => root (snd p)) layer -> table root m ->
  table root (layers_addrs fuel edges layer m).
Proof.
  revert layer m. induction fuel as [|fuel IH]; intros layer m A M; [exact M|].
  destruct layer; [exact M|]. cbn [layers_addrs].
  match goal with |- table _ (layers_addrs _ _ ?next _) => assert (N : Forall (fun p => root (snd p)) next) end.
  { apply firsts,sorted,Forall_map,sorted,Forall_flat_map. eapply Forall_impl; [|exact A].
    intros e E. apply Forall_flat_map,Forall_forall. intros x _. destruct (nm_mem _ _); [constructor|].
    constructor; [exact E|constructor]. }
  apply IH; [exact N|]. refine (folded _ _ _ _ _ _ N M). intros; now apply add.
Qed.

Lemma addresses_clean bs m : Forall body bs -> address_temps bs = Some m -> table root m.
Proof.
  intros B E. unfold address_temps in E.
  match type of E with context [fold_left _ ?allocs (Some nm_empty)] => assert (A : Forall clean allocs) end.
  { apply Forall_flat_map. eapply Forall_impl with (P:=clean).
    - intros i H. destruct (let_parts i) as [[[[d k] o] vs]|] eqn:D; [|constructor].
      destruct (is_alloc _); [apply temps; exact (proj1 (parts _ _ _ _ _ H D))|constructor].
    - apply Forall_flat_map. eapply Forall_impl; [|exact B]. intros b (_ & _ & U & _). exact U. }
  match type of E with (match ?run with _ => _ end) = _ =>
    assert (M : success (table root) run); [|destruct run; [|discriminate]] end.
  - refine (folded _ (success (table root)) _ _ _ _ A _); [|apply empty]. intros [q|] x T C; [|exact I]. cbn beta iota zeta.
    destruct (nm_mem _ _); [exact I|apply add; [exact T|exact C]].
  - match type of E with Some (layers_addrs ?f ?edges ?layer ?q) = _ =>
      enough (N : Forall (fun p => root (snd p)) layer) by
        (pose proof (layers f edges layer q N M); injection E as <-; assumption) end.
    apply Forall_map,Forall_forall.
    intros x I. apply (proj1 (OrderNames.names_present _ _)) in I. exact (proj1 (Forall_forall _ _) A _ I).
Qed.

Lemma address m p x off : table root m -> address_of m p = [(x,off)] -> clean x.
Proof.
  intros T E. assert (A : Forall root (address_of m p)).
  { apply Forall_flat_map,Forall_forall. intros y _. destruct (nm_find y m) eqn:N; [|constructor].
    constructor; [exact (T _ _ N)|constructor]. }
  rewrite E in A. exact (Forall_inv A).
Qed.
