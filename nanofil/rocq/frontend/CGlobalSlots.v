(** Promotion takes values from stores and gives them to later loads.
    It may first split a word into two halves. We follow the operands
    through both rewrites, including the temporary for a shifted read. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Opt Require Import Provenance OptPromote.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma store i w v a : clean i -> store_parts i = Some (w,v,a) -> clean v /\ clean a.
Proof.
  destruct i as [| |f [|k [|x [|y [|]]]]|]; try discriminate. cbn [store_parts].
  destruct (String.eqb _ _); [|discriminate]. intros H [= <- <- <-]. unpack. auto.
Qed.
Lemma load i d k t x : clean i -> load_parts i = Some (d,k,t,x) -> clean d /\ clean x.
Proof.
  intros H E. unfold load_parts in E. destruct (let_parts _) as [[[[u c] op] vs]|] eqn:D; [|discriminate].
  destruct (parts _ _ _ _ _ H D) as (U & _ & _ & A).
  destruct op as [| |g [|ty [|]]|]; try discriminate. destruct vs as [|p [|]]; try discriminate.
  destruct (String.eqb _ _); [|discriminate]. pose proof (temps _ (Forall_inv A)) as T.
  destruct (tmp_name p) as [|v [|]]; try discriminate. injection E as <- _ _ <-. now unpack.
Qed.
Lemma fresh fuel counts n : clean (fst (fresh_split fuel counts n)).
Proof. revert n. induction fuel; intro n; cbn [fresh_split]; [constructor|]. destruct (nm_mem _ _); [apply IHfuel|constructor]. Qed.

Lemma one splits a c fuel k i n : clean k -> clean i -> Forall clean (fst (split_inst splits a c fuel k i n)).
Proof.
  intros K H. unfold split_inst. destruct (store_parts _) as [[[w v] p]|] eqn:S.
  - destruct (_ && _); [|now constructor]. destruct (store _ _ _ _ H S).
    unfold let_term,tmp,store_term,const_term. cbn [fst]. assemble; apply fresh.
  - destruct (load_parts _) as [[[[d kl] t] x]|] eqn:L; [|now constructor].
    destruct (_ && _); [|now constructor]. destruct (load _ _ _ _ _ H L).
    unfold let_term,tmp,const_term. cbn [fst]. assemble; apply fresh.
Qed.

Lemma words splits a c fuel k lbl old new xs n acc mv : clean k -> Forall clean xs -> Forall clean acc ->
  Forall clean (fst (fst (split_insts_ctx splits a c fuel k lbl old new xs n acc mv))).
Proof.
  intros K A. revert old new n acc mv. induction A as [|i xs H A IH]; intros old new n acc mv U.
  - cbn [split_insts_ctx fst]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [split_insts_ctx]. pose proof (one splits a c fuel k i n K H) as O.
    destruct (split_inst _ _ _ _ _ _ _). destruct (emission_sites_rev _ _ _ _ _). apply IH.
    rewrite rev_append_rev,Forall_app. split; [now apply Forall_rev|exact U].
Qed.

Lemma split_all filc s a c fuel bs rs : Forall body bs ->
  Forall body (fst (fst (split_words_ctx filc s a c fuel bs rs))).
Proof.
  intro A. unfold split_words_ctx.
  match goal with |- context [fold_left ?step bs ?init] =>
    assert (R : Forall body (fst (fst (fold_left step bs init))));
    [|destruct (fold_left step bs init) as [[out maps] n]; unfold rev'; cbn [fst]; rewrite <- rev_alt; now apply Forall_rev] end.
  refine (folded _ (fun st => Forall body (fst (fst st))) _ _ _ _ A _); [|constructor].
  intros [[out maps] n] b O (L & P & U & J). cbn beta iota zeta.
  match goal with |- context [split_insts_ctx _ _ _ _ ?k ?l ?o ?q ?xs _ _ _] =>
    pose proof (words s a c fuel k l o q xs n [] [] ltac:(constructor) U (Forall_nil _)) as W;
    destruct (split_insts_ctx _ _ _ _ _ _ _ _ _ _ _ _) as [[ys mv] next] end.
  constructor; [exact (conj L (conj P (conj W J)))|exact O].
Qed.

Lemma zeros cur vs : table clean cur -> table clean (fold_left (fun c v => nm_add v (const_term 0) c) vs cur).
Proof.
  intro M. eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|exact M].
  intros. apply add; [assumption|unfold const_term; assemble].
Qed.
Lemma loaded t k : success clean (load_op t k).
Proof.
  destruct t; try exact I. cbn [load_op]. repeat match goal with |- success _ (if ?b then _ else _) => destruct b end;
    cbn [success]; assemble.
Qed.
Definition state (r : nmap term * list term) := table clean (fst r) /\ Forall clean (snd r).
Lemma rename slots alloc cur i : table clean cur -> clean i -> success state (inst_renamed slots alloc cur i).
Proof.
  intros C H. unfold inst_renamed. assert (K : state (cur,[i])) by (split; [exact C|now constructor]).
  destruct (let_parts i) as [[[[d k] o] vs]|] eqn:D.
  - destruct (if is_alloc o then _ else _); [split; [apply zeros; exact C|constructor]|].
    destruct (existsb _ _); [split; [exact C|constructor]|]. destruct (load_parts i) as [[[[u kl] t] x]|]; [|exact K].
    destruct (nm_find x slots) as [[var shift]|]; [|exact K]. destruct (nm_find var cur) eqn:V; [|exact I].
    pose proof (C _ _ V). destruct (parts _ _ _ _ _ H D) as (U & B & _). pose proof (loaded t k) as O.
    destruct (load_op _ _); [|exact I]. cbn [success] in O. destruct (Z.eqb shift 0).
    + split; [exact C|]. cbn [snd]. unfold let_term. assemble.
    + destruct (tmp_name d) as [|[| | |] [|]]; try exact I; split; [exact C| |exact C|];
        cbn [snd]; unfold let_term,tmp,const_term; assemble.
  - destruct (store_parts i) as [[[w v] a]|] eqn:S; [|exact K]. destruct (tmp_name a) as [|x [|]]; try exact K.
    destruct (nm_find x slots) as [[var shift]|]; [|exact K]. split; [apply add; [exact C|exact (proj1 (store _ _ _ _ H S))]|constructor].
Qed.
