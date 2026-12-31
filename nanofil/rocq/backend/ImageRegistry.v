(** A file can receive a function pointer even when it cannot name the
    function. We show that the check on a received [[capability]] uses
    the same address as the machine. If the interpreter finds a body
    locally, that file must own the function object. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance.
From Backend Require Import Layout Amd64Checks ImageEnvironment ImageRows.
Import ListNotations.
Local Open Scope Z_scope.

Lemma visible_row T i s a n : lookup s (globals T i) = Some (mkPtr a (Fn n)) ->
  s = n /\ exists r, In r (functions T) /\ key r = n /\ value r = Function a.
Proof.
  intro L. destruct (lookup_some_in _ _ _ _ L) as (k & Name & InG).
  apply term_eqb_eq in Name. subst k. apply in_map_iff in InG as (r & Eq & Here).
  injection Eq as Key Ptr. unfold pointer in Ptr. destruct (value r) as [g ro|b] eqn:Kind.
  { unfold object_cap in Ptr. destruct ro; discriminate. }
  injection Ptr as -> Id. split; [congruence|]. exists r. split; [|now split].
  apply filter_In. apply filter_In in Here as [Here _]. split; [exact Here|now rewrite Kind].
Qed.

(** The loader checks uniqueness by printed name. A lookup by IR name
    among functions can only narrow that search. *)
Lemma function_row T r : coherent T = true -> In r (functions T) ->
  named (functions T) (key r) = Some r.
Proof.
  intros Good Here. apply andb_true_iff in Good as [Unique _].
  apply filter_In in Here as [Member Kind].
  assert (Shared : In r (shared T)).
  { apply filter_In. split; [exact Member|]. unfold required. destruct (value r); [discriminate|reflexivity]. }
  pose proof (single (fun x => name_text (key x)) _ r Unique Shared) as One.
  set (test := fun x => name_eqb (key r) (key x)).
  set (fn := fun x => match value x with Function _ => true | _ => false end).
  assert (Narrow : filter test (functions T) = filter test (filter fn
    (filter (fun x => String.eqb (name_text (key r)) (name_text (key x))) (shared T)))).
  { unfold functions,shared. fold fn. clear -test fn. induction (inventory T) as [|x xs IH]; [reflexivity|].
    cbn [filter]. destruct (fn x) eqn:F.
    - assert (Req : required x = true) by (unfold required; unfold fn in F; destruct (value x); [discriminate|reflexivity]).
      rewrite Req. cbn [filter]. destruct (String.eqb (name_text (key r)) (name_text (key x))) eqn:S.
      + cbn [filter]. rewrite F. cbn [filter]. now rewrite IH.
      + destruct (test x) eqn:E; [|exact IH]. unfold test in E. apply term_eqb_eq in E.
        rewrite E,String.eqb_refl in S. discriminate.
    - destruct (required x); cbn [filter]; [|exact IH].
      destruct (String.eqb _ _); cbn [filter]; now rewrite ?F. }
  unfold named. fold test. cbn beta in One. rewrite Narrow,One. cbn [filter]. change (fn r = true) in Kind. rewrite Kind.
  cbn [filter]. unfold test,name_eqb. now rewrite term_eqb_refl.
Qed.

Theorem bridge T i md n : coherent T = true ->
  function_pointer (image_env T i md) n = option_map (fun b => mkPtr b (Fn n)) (lower T n).
Proof.
  intro Good. unfold function_pointer,image_env. cbn [ge_registry ge_globals].
  destruct (lookup n (globals T i)) as [[a c]|] eqn:L; [|reflexivity].
  destruct c as [| | |k| | | ]; try reflexivity.
  destruct (visible_row _ _ _ _ _ L) as (-> & r & Here & <- & Kind).
  unfold lower. rewrite (function_row T r Good Here). cbn [option_map]. unfold pointer. now rewrite Kind.
Qed.

Theorem accepts T i md a c : coherent T = true ->
  (function_check_res (image_env T i md) (mkPtr a c) = Some ok <->
    (exists n, c = Fn n /\ lower T n = Some a) \/ (c = OpaqueFn a /\ In a (opaque_rows T))).
Proof.
  intro Good. unfold function_check_res. cbn [ptr_cap]. destruct c as [| | |n| |kind token|b];
    try (split; [discriminate|intros [(k & E & _)|[E _]]; discriminate]).
  2: { cbn [image_env ge_opaque ptr_addr].
    destruct (_ && _)%bool eqn:Seen; split.
    - apply andb_true_iff in Seen as [Same Seen]. apply Z.eqb_eq in Same. subst b.
      apply existsb_exists in Seen as (x & Here & Eq). apply Z.eqb_eq in Eq. subst x. now right.
    - reflexivity.
    - discriminate.
    - intros [(k & E & _)|[[= ->] Here]]; [discriminate|].
      rewrite Z.eqb_refl in Seen. cbn in Seen. exfalso. apply Bool.diff_true_false.
      rewrite <- Seen. symmetry. apply existsb_exists. exists a. split; [exact Here|apply Z.eqb_refl]. }
  rewrite (bridge _ _ _ _ Good). destruct (lower T n) as [b|] eqn:Low; cbn [option_map ptr_addr].
  - destruct (Z.eqb_spec b a) as [->|Ne]; split.
    + intros _. left. exists n. now split.
    + reflexivity.
    + discriminate.
    + intros [(k & E & H)|[E _]]; congruence.
  - split; [discriminate|intros [(k & E & H)|[E _]]; congruence].
Qed.

Corollary accepts_empty T i md a c : coherent T = true -> opaque_rows T = [] ->
  (function_check_res (image_env T i md) (mkPtr a c) = Some ok <->
    exists n, c = Fn n /\ lower T n = Some a).
Proof. intros Good Empty. rewrite (accepts _ _ _ _ _ Good),Empty. cbn. tauto. Qed.

Lemma disjoint T n a : coherent T = true -> lower T n = Some a -> ~ In a (opaque_rows T).
Proof.
  unfold coherent, separate, lower. rewrite !andb_true_iff. intros [_ [_ D]] Low Here.
  destruct (named (functions T) n) as [r|] eqn:Row; [|discriminate].
  injection Low as <-. apply forallb_forall with (x:=ptr_addr (pointer r)) in D; [|exact Here].
  apply andb_true_iff in D as [_ D].
  apply negb_true_iff in D. apply Bool.diff_true_false. rewrite <- D. symmetry.
  apply existsb_exists. exists r. split; [exact (proj1 (proj2 (named_spec _ _ _ Row)))|apply Z.eqb_refl].
Qed.

Theorem local_dispatch T H i md ge rt n a def : candidate T H i md = Some (ge,rt) ->
  function_pointer ge n = Some (mkPtr a (Fn n)) -> find_fn ge n = Some def ->
  exists r, named (functions T) n = Some r /\ provider r = Some i.
Proof.
  unfold candidate. destruct (_ && _)%bool eqn:C; [|discriminate]. intros [= <- <-] Ptr Find.
  rewrite !andb_true_iff in C. destruct C as [[[[[_ Good] _] _] _] Owners].
  rewrite (bridge _ _ _ _ Good) in Ptr. unfold lower in Ptr.
  destruct (named (functions T) n) as [r|] eqn:R; [|discriminate].
  destruct (named_spec _ _ _ R) as (_ & Here & Key).
  apply forallb_forall with (x:=r) in Owners; [|exact Here]. unfold local_owner in Owners. rewrite Key in Owners.
  change (find_fn (mkGenv md [] free_res) n = Some def) in Find. rewrite Find in Owners.
  exists r. split; [reflexivity|]. unfold owns in Owners. destruct (provider r); [|discriminate].
  apply Nat.eqb_eq in Owners. now subst.
Qed.
