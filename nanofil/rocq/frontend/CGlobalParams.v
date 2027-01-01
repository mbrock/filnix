(** When a function takes a structure by value, the C lowerer copies
    its incoming words into a local object. We show that these stores
    and the rest of parameter setup preserve the builder's invariant
    on global references. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLower CGlobalTerms CGlobalState.
From Frontend Require CGlobalEmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Each word arrives in a fresh [[temporary]]. The stores read the
    values themselves, rather than the parameter declarations. *)
Lemma fresh_words es s ps vs u : built s -> fresh_params es s = (ps,vs,u) ->
  Forall clean vs /\ built u.
Proof.
  revert s ps vs u. induction es as [|eb es IH]; intros s ps vs u B E.
  - injection E as _ <- <-. now split.
  - cbn [fresh_params l_fresh] in E. destruct (fresh_params _ _) as [[params vals] t] eqn:F in E.
    injection E as _ <- <-. destruct (IH (snd (l_fresh s)) _ _ _ B F) as [Words Next].
    split; [constructor; [unfold ir_tmp; assemble|exact Words]|exact Next].
Qed.

(** The allocation goes at the start of the function, even when the
    lowerer has already emitted stores for an earlier parameter. *)
Lemma slot ty mn s : built s -> forall x u, l_local_slot_min ty mn s = LOk x u -> clean x /\ built u.
Proof.
  unfold l_local_slot_min. destruct (type_size_align _ _) as [[sz al]|]; [|discriminate].
  intros B x u [= <- <-]. split; [unfold ir_tmp; assemble|].
  apply CGlobalEmit.add_alloc; [exact B|unfold ir_let,ir_tmp,ir_const; assemble].
Qed.

(** The lowerer stores parameters just as it stores values in the body.
    The first rule handles incoming words and the second handles a
    single value of a given C type. *)
Section Parameters.
Hypothesis stores : forall es ws addr s, built s -> Forall clean ws -> clean addr ->
  built (store_words es ws addr s).
Hypothesis store : forall ty v a s, built s -> clean v -> clean a ->
  forall x u, store_typed ty v a s = LOk x u -> built u.
Local Opaque l_bind_ord.

(** Only named parameters need local storage. An unnamed parameter
    consumes fresh names without emitting any instructions. *)
Lemma parameters ns ms ts ctx s ps u : built s -> lower_params ns ms ts ctx s = LOk ps u -> built u.
Proof.
  revert ms ts s ps u. induction ns as [|nm ns IH]; intros ms ts s ps u B E.
  - destruct ts; injection E as _ <-; exact B.
  - destruct ms as [|mn ms],ts as [|ty ts]; try (injection E as _ <-; exact B).
    cbn [lower_params l_fresh] in E. destruct (is_abi_memory ty).
    + destruct (arg_words _ _ _) in E; [|discriminate].
      destruct (fresh_params _ _) as [[params vs] t] eqn:F in E.
      destruct (fresh_words _ _ _ _ _ B F) as [Words Next].
      match type of E with (match ?r with _ => _ end) = _ => destruct r eqn:R in E; [|discriminate] end.
      destruct (lower_params _ _ _ _ _) eqn:L in E; [|discriminate]. injection E as _ <-.
      eapply IH; [|exact L]. destruct nm; [|injection R as _ <-; exact Next].
      destruct (l_local_slot_min _ _ _) eqn:Slot in R; [|discriminate]. injection R as _ <-.
      destruct (slot _ _ _ Next _ _ Slot) as [A Alloc].
      apply stores; [now apply CGlobalEmit.names,CGlobalEmit.bind|exact Words|exact A].
    + destruct (check_supported _ _) in E; [discriminate|]. destruct (type_class _) in E; [|discriminate].
      match type of E with (match ?r with _ => _ end) = _ => destruct r eqn:R in E; [|discriminate] end.
      destruct (lower_params _ _ _ _ _) eqn:L in E; [|discriminate]. injection E as _ <-.
      eapply IH; [|exact L]. destruct nm; [|injection R as _ <-; exact B].
      destruct (l_local_slot_min _ _ _) eqn:Slot in R; [|discriminate].
      destruct (slot _ _ (snd (l_fresh s)) B _ _ Slot) as [A Alloc].
      eapply store; [| |exact A|exact R].
      * now apply CGlobalEmit.named,CGlobalEmit.bind.
      * unfold ir_tmp. assemble.
Qed.

Lemma padding xs n acc s ps u : built s -> pad_params_aux xs n acc s = (ps,u) -> built u.
Proof.
  revert n acc s. induction xs as [|[] xs IH]; intros n acc s B E.
  - injection E as _ <-. exact B.
  - cbn [pad_params_aux l_fresh] in E. destruct (Z.eqb _ _) in E; (eapply IH; [|exact E]; exact B).
  - eapply IH; [|exact E]. exact B.
Qed.

(** The hidden return destination and alignment padding only consume
    fresh names. Both variadic functions and some fixed signatures
    emit a cursor whose offset depends on the padded parameter count. *)
Theorem entry var ty ns ms ts ctx s h s1 raw s2 ps s3 :
  built s -> sret_param ty s = (h,s1) -> lower_params ns ms ts ctx s1 = LOk raw s2 ->
  pad_params_aux raw (Z.of_nat (List.length h)) [] s2 = (ps,s3) ->
  built (variadic_entry var ty ts h ps s3).
Proof.
  intros B Hidden Params Pad.
  assert (First : built s1).
  { unfold sret_param in Hidden. destruct (is_memtype _) in Hidden;
      [destruct (ret_shape _ _ _) as [[]|] in Hidden|]; injection Hidden as _ <-; exact B. }
  pose proof (parameters _ _ _ _ _ _ _ First Params) as Second.
  pose proof (padding _ _ _ _ _ _ Second Pad) as Third.
  unfold variadic_entry. destruct var; [|destruct (_ || _); [|exact Third]].
  all: apply CGlobalEmit.emit; [exact Third|unfold ir_let,ir_tmp,ir_const; assemble].
Qed.
End Parameters.
