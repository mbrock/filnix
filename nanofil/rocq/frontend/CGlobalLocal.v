(** The local storage pass rewrites loads and stores with the roots
    found by address analysis. It can also discard instructions that
    once computed those addresses. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate TermCfg Escape GetterSource GetterCopies.
From Opt Require Import Provenance OptIr LocalStorage.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress CGlobalCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma access objects m i : table root m -> clean i -> success clean (local_access objects m i).
Proof.
  intros M H. unfold local_access. destruct (let_parts i) as [[[[d k] op] vs]|] eqn:D.
  - destruct (parts _ _ _ _ _ H D) as (U & V & W & A).
    destruct op as [| |g [|t [|]]|]; try exact I. destruct vs as [|p [|]]; try exact I.
    destruct (String.eqb _ _); [|exact I]. destruct (address_of _ _) as [|[x off] [|]] eqn:E; try exact I.
    destruct (nm_mem _ _); [|exact I]. pose proof (address _ _ _ _ M E). unpack. cbn [success]. assemble.
  - destruct i as [| |h [|w [|v [|p [|]]]]|]; try exact I. destruct (String.eqb _ _); [|exact I].
    destruct (address_of _ _) as [|[x off] [|]] eqn:E; try exact I. destruct (nm_mem _ _); [|exact I].
    pose proof (address _ _ _ _ M E). unpack. cbn [success]. assemble.
Qed.

Lemma insts objects m lbl old new xs acc mv : table root m -> Forall clean xs -> Forall clean acc ->
  Forall clean (fst (local_insts_ctx objects m lbl old new xs acc mv)).
Proof.
  intros M A. revert old new acc mv. induction A as [|i xs H A IH]; intros old new acc mv U.
  - cbn [local_insts_ctx fst]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [local_insts_ctx]. match goal with |- context [emission_sites_rev _ _ _ ?out _] =>
      assert (O : Forall clean out); [|destruct (emission_sites_rev _ _ _ out _); apply IH;
        rewrite rev_append_rev; apply Forall_app; split; [now apply Forall_rev|exact U]] end.
    match goal with |- Forall _ (match ?sel with _ => _ end) =>
      assert (K : success clean sel); [|destruct sel; [constructor; [exact K|constructor]|]] end.
    + destruct (let_parts i) as [[[[d k] op] vs]|] eqn:D; [|exact I].
      destruct vs as [|sz [|]]; try exact I. destruct (_ && _); [|exact I].
      pose proof (temps d (proj1 (parts _ _ _ _ _ H D))) as T.
      destruct (tmp_name d) as [|x [|]]; try exact I. destruct (const_int _); [|exact I].
      destruct (nm_find _ _); [|exact I]. destruct (Z.eqb _ _); [|exact I]. cbn [success]. unpack. assemble.
    + pose proof (access objects m i M H) as X. destruct (local_access _ _ _); [constructor; [exact X|constructor]|].
      match goal with |- Forall _ (if ?b then _ else _) => destruct b; assemble end.
Qed.

Theorem local fn rs : clean fn -> success result (local_context fn rs).
Proof.
  intro H. destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact I.
  cbn [local_context]. destruct (negb _); [exact I|]. destruct (map_option _ _) eqn:E; [|exact I].
  destruct (_ || _); [exact H|]. destruct (term_cfg _); [|exact I]. destruct (cfg_idoms _); [|exact I].
  destruct (negb _); [exact H|]. destruct (address_temps _) eqn:D; [|exact I].
  destruct (select_local_objects _ _ _ _); [exact H|]. unpack.
  pose proof (blocks xs _ ltac:(assumption) E) as B. pose proof (addresses_clean _ _ B D) as M.
  unfold result. cbn [success fst]. assemble. rewrite !map_map. refine (across _ _ _ _ B _).
  intros b (L & P & U & J). match goal with |- context [local_insts_ctx ?o ?m ?l ?a ?c ?ins ?acc ?mv] =>
    pose proof (insts o m l a c ins acc mv M U (Forall_nil _)) as T;
    destruct (local_insts_ctx o m l a c ins acc mv) end.
  unfold block_term. cbn [fst tb_label tb_phis tb_insts tb_jump] in T |- *. assemble.
Qed.
