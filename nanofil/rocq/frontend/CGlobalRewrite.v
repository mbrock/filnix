(** Each converted pointer needs two fresh names for the subtraction
    that recovers its offset. The rewrite combines these names with
    the original integer and the capability found by demand traversal.
    Shadow loads and stores use the same tables. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Frontend Require Import CLaunder CGlobalTerms CGlobalAddress CGlobalCallee CGlobalShadows CGlobalDemands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma demands params bs an : analysis an -> valid (run_demands params bs an).
Proof.
  intro A. unfold run_demands. eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|repeat first [apply empty|split]].
  intros st i S _. cbn beta iota zeta.
  match goal with |- valid (match let_parts i with None => ?r | _ => _ end) => assert (B : valid r) end.
  { destruct (store_parts i) as [[[w v] xt]|]; [|exact S]. destruct (is_atom _ _); [exact S|].
    destruct (tmp_name xt) as [|x [|]]; try exact S. destruct (tracked_shadow an x), (an_state an v); try exact S.
    exact (proj2 (resolve _ _ _ _ A S)). }
  destruct (let_parts i) as [[[[d k] op] [|x [|]]]|]; try exact B. destruct (_ && _); [|exact S].
  destruct (tmp_name d) as [|t [|]], (an_state an x); try exact S.
  match goal with |- context [resolve_real ?fuel _ _ _] => pose proof (resolve fuel an x st A S) as R end.
  destruct (resolve_real _ _ _ _) as [v s1]. destruct (const_int v); [apply R|].
  pose proof (fresh_state s1 (proj2 R)) as F. destruct (ds_fresh s1) as [a s2].
  pose proof (fresh_state s2 (proj2 F)) as G. destruct (ds_fresh s2) as [b s3].
  destruct G as [Y [M [L [P D]]]]. split; [exact M|split; [exact L|split; [exact P|]]].
  apply add; [exact D|split; [apply F|exact Y]].
Qed.

Lemma instruction an st i : analysis an -> valid st -> clean i -> Forall clean (rewrite_inst an st i).
Proof.
  intros A (R & L & P & D) H. assert (I : Forall clean [i]) by now constructor.
  unfold rewrite_inst. destruct (let_parts i) as [[[[d k] op] xs]|] eqn:E.
  - destruct (_ && _).
    + destruct (tmp_name d) as [|dt [|]] eqn:N, xs as [|x [|]]; try exact I.
      destruct (nm_find dt _) as [[a b]|] eqn:F; [|exact I]. destruct (D _ _ F) as [X Y].
      destruct (parts _ _ _ _ _ H E) as (T & _ & _ & U). pose proof (CGlobalAddress.temps _ T) as Q. rewrite N in Q.
      cbn [fst snd] in X,Y. unpack.
      match goal with |- Forall _ (let_term _ _ _ [?cap] :: _) => assert (C : clean cap) end.
      { destruct (tmp_name x) as [|tx [|]]; try solve [unfold const_term; assemble].
        destruct (nm_find tx _) eqn:G; [exact (R _ _ G)|unfold const_term; assemble]. }
      unfold let_term,tmp. assemble.
    + destruct (_ && _).
      * destruct (tmp_name d) as [|a [|]]; try exact I. destruct (nm_find a _) as [[|sh rest]|] eqn:G; try exact I.
        constructor; [exact H|]. refine (across _ _ _ _ (proj2 (proj2 A) _ _ G) _). intros y K. unfold let_term,tmp,const_term. assemble.
      * destruct (load_parts i) as [[[[ld ty] w] x]|]; [|exact I]. destruct (tmp_name ld) as [|t [|]]; try exact I.
        pose proof (tracked an x A) as T. destruct (nm_find t _) eqn:G, (tracked_shadow an x); try exact I.
        pose proof (L _ _ G) as C. cbn [success] in T. unfold let_term,tmp. assemble.
  - destruct (store_parts i) as [[[w v] xt]|]; [|exact I]. destruct (is_atom _ _); [exact I|].
    destruct (tmp_name xt) as [|x [|]]; try exact I. pose proof (tracked an x A) as T. destruct (tracked_shadow an x); [|exact I].
    cbn [success] in T. unfold store_term,tmp. assemble. destruct (an_state _ _), (tmp_name v) as [|tv [|]];
      try solve [unfold const_term; assemble]. destruct (nm_find tv _) eqn:G; [exact (R _ _ G)|unfold const_term; assemble].
Qed.
