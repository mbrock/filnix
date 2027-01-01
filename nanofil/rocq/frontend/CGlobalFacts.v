(** Value numbering and address rebasing reuse the names of earlier
    destinations. A new entry records a clean destination. The definition
    tables also remember comparison and arithmetic operands. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalAddress CGlobalArithmetic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition available a := table clean (sa_num a) /\ table root (sa_based a).
Definition valid s := table clean (ws_reps s) /\ booleans (ws_bools s) /\ facts (ws_defs s) /\ table body (ws_out s).
Definition rebased r := match r with FoundSame e => clean e | FoundOp op args => clean op /\ Forall clean args end.
Lemma numbered k l d o xs a : clean d -> available a -> available (numbered_avail k l d o xs a).
Proof. intros D A. unfold numbered_avail. destruct (numbered_key _ _ _ _); [split; [apply add; [apply A|exact D]|apply A]|exact A]. Qed.
Lemma based base d a : clean d -> available a -> available (based_avail base d a).
Proof.
  intros D A. destruct base as [[key c]|]; [|exact A]. cbn [based_avail]. destruct (nm_mem _ _); [exact A|].
  split; [apply A|apply add; [apply A|exact D]].
Qed.
Lemma rebase k o xs l base a : available a -> clean o -> Forall clean xs -> rebased (rebased_op k o xs l base a).
Proof.
  intros [N B] O X. unfold rebased_op.
  match goal with |- rebased (match ?hit with _ => _ end) => assert (H : success clean hit); [|destruct hit; [exact H|]] end.
  { destruct (numbered_key _ _ _ _); [destruct (nm_find _ _) eqn:E; [exact (N _ _ E)|exact I]|exact I]. }
  destruct base as [[key c]|]; [|now split]. destruct (nm_find key _) as [[b n]|] eqn:E; [|now split].
  assert (K : clean b) by exact (B _ _ E). destruct (Z.eqb _ _); [exact K|].
  destruct (Z.ltb _ _); destruct (numbered_key _ _ _ _); try (destruct (nm_find _ (sa_num a)) eqn:R; [exact (N _ _ R)|]);
    cbn [rebased tmp]; assemble.
Qed.

Lemma offsets d k o xs defs : facts defs -> facts (offset_facts d k o xs defs).
Proof.
  intro H. unfold offset_facts. destruct (is_atom _ _); [destruct (lin_op _ _ _); exact H|].
  destruct (is_atom _ _); [|exact H]. destruct o, xs as [|x [|y [|]]]; try exact H.
  repeat match goal with |- facts (match ?v with _ => _ end) => destruct v end; exact H.
Qed.
Lemma boolean_result op args bs : booleans bs -> success names (bool_result op args bs).
Proof.
  intro B. destruct op as [| |f [|t [|u [|]]]|]; try exact I; cbn [bool_result].
  - destruct (_ && _); [constructor|]. destruct (_ || _); [|exact I]. destruct args as [|x [|y [|]]]; try exact I.
    destruct (_ && _); constructor.
  - destruct (String.eqb _ _); [|exact I]. destruct args as [|x [|]]; try exact I.
    destruct (tmp_name x) as [|b [|]]; try exact I. destruct (nm_find _ _) eqn:E; [exact (B _ _ E)|exact I].
  - destruct (String.eqb _ _); constructor.
Qed.
Lemma record d k op args bs defs : clean d -> clean op -> Forall clean args -> booleans bs -> facts defs ->
  booleans (fst (record_facts d k op args bs defs)) /\ facts (snd (record_facts d k op args bs defs)).
Proof.
  intros D O A B [M R]. unfold record_facts. cbn [fst snd]. split.
  - pose proof (boolean_result op args _ B) as S. destruct (bool_result _ _ _); [apply add; [exact B|constructor; [exact D|exact S]]|exact B].
  - apply offsets. split; cbn [sd_main sd_arith].
    + destruct op as [| |f [|t [|u [|]]]|]; try exact M; destruct (_ && _); try exact M.
      * apply add; [exact M|exact I].
      * destruct args as [|x [|y [|]]]; try exact M. unpack.
        pose proof (CGlobalAddress.temps x ltac:(assumption)) as T.
        destruct (is_atom _ _); [destruct (tmp_name x) as [|b [|]]|]; try (apply add; [exact M|cbn [main]; now auto]).
        destruct (const_int y); [destruct (_ && _)|]; apply add; [exact M|exact (Forall_inv T)|exact M|cbn [main]; auto|exact M|cbn [main]; auto].
    + destruct (_ && _); [|exact R]. destruct args as [|x [|y [|]]]; try exact R. unpack. apply add; [exact R|now split].
Qed.
