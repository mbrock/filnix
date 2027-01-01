(** The C lowerer emits a function and a separate record of its source
    locations. We follow the executable operands from parameter setup
    through the body and into the final list of blocks. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLower
  CGlobalTerms CLowerGlobals CLowerScope CGlobalState CGlobalFrame.
From Frontend Require CKeys CGlobalCode CGlobalParams CGlobalMemory CGlobalFinish.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The calling convention describes a result with a class name or
    a pair of class names. Neither form refers to a global. *)
Lemma return_class loc ty env cls : ret_class_of loc ty env = TOk cls -> clean cls.
Proof.
  unfold ret_class_of.
  set (r := match complex_type ty with Some (TFloatK FLDouble) => _ | _ => _ end).
  assert (R : r = TOk cls -> clean cls).
  { unfold r. set (k := match type_class ty with Some _ => _ | None => _ end).
    assert (K : k = TOk cls -> clean cls).
    { unfold k. destruct (type_class ty); [intro E; injection E as <-; constructor|].
      destruct (is_memtype ty); [|discriminate].
      destruct (ret_shape _ _ _) as [[|[|a [|b [|c xs]]]]|]; try discriminate;
        intro E; injection E as <-; assemble. }
    destruct (complex_type ty) as [[]|]; try exact K.
    destruct k0; try exact K; discriminate. }
  destruct ty; try exact R; try match goal with f : c_float_kind |- _ => destruct f end;
    try exact R; intro E; injection E as <-; assemble.
Qed.

Local Opaque lower_fuel realized_f lookup_ordinary vm_type.
(** A parameter with a variable array bound can run an expression
    before the first statement. Rebinding its type leaves both the
    emitted instructions and the hidden operands intact. *)
Lemma bounds (F : Frame lower_fuel) ns ts ctx s :
  result any s (vm_params_lower ns ts ctx s).
Proof.
  revert ts s. induction ns as [|[n|] ns IH]; intros [|ty ts] s G x u E;
    try (injection E as _ <-; now split).
  2: exact (IH _ _ G _ _ E).
  cbn [vm_params_lower] in E. destruct (vm_type ty); [|exact (IH _ _ G _ _ E)].
  destruct (lookup_ordinary _ _) as [[]|] in E; try exact (IH _ _ G _ _ E).
  destruct (realized_f _ _ _ _) eqn:R in E; [|discriminate].
  eapply IH; [|exact E]. exact (proj2 (realized _ F _ _ _ G _ _ R)).
Qed.

Local Opaque stmt_f vm_params_lower lower_params pad_params_aux sret_param variadic_entry
  fall_off label_values statement_expression_jumps reflect_params holds_vec ret_class_of
  computed_dispatch vm_jumps_check zreturn_body c_type_eqb.

(** The final pass collects source records alongside the blocks. Its
    two record accumulators never feed the instruction stream, so the
    induction allows them to contain arbitrary terms. *)
Theorem functions : Frame lower_fuel -> CKeys.functions_obey CGlobalCode.code.
Proof.
  intros F opts loc name ty dcl body env lg items e g E.
  destruct ty as [| | | | |ret types var| | | | | |]; try discriminate.
  pose (ts := match types with Some ps => ps | None => [] end).
  pose (ctx := mkCLowerCtx name ret None None loc).
  unfold lower_function in E.
  repeat match type of E with
    | (match (if zreturn_body _ _ then _ else _) with _ => _ end) = _ => fail 1
    | (match ?v with _ => _ end) = _ => destruct v; try discriminate
  end.
  match type of E with (match ?v with _ => _ end) = _ =>
    destruct v as [cls|] eqn:C in E; [|discriminate] end.
  assert (Class : clean cls).
  { destruct (zreturn_body _ _) in C; [|exact (return_class _ _ _ _ C)].
    destruct (c_type_eqb _ _) in C; [injection C as <-; constructor|discriminate]. }
  destruct (statement_expression_jumps _ _) in E; [|discriminate].
  destruct (label_values _ _) in E.
  destruct (sret_param _ _) as [h s1] eqn:H in E.
  destruct (lower_params _ _ _ _ _) as [raw s2|] eqn:P in E; [|discriminate].
  destruct (pad_params_aux _ _ _ _) as [ps s3] eqn:D in E.
  match type of H with sret_param _ ?s = _ =>
    destruct (CLowerScope.entry var ret _ _ ts ctx s _ _ _ _ _ _ eq_refl H P D)
      as [_ [Safe Params]];
    assert (Initial : built s) by repeat constructor end.
  pose proof (CGlobalParams.entry CGlobalMemory.stores CGlobalMemory.store
    var ret _ _ ts ctx _ _ _ _ _ _ _ Initial H P D) as Built.
  destruct (vm_params_lower _ _ _ _) as [[] s5|] eqn:V in E; [|discriminate].
  pose proof (proj2 (bounds F _ _ _ _ (conj Built Safe) _ _ V)) as Before.
  destruct (stmt_f _ _ _ _) as [[] s6|] eqn:B in E; [|discriminate].
  destruct (statement _ F _ _ _ Before _ _ B) as [_ [After _]].
  destruct (fall_off _ _) as [[] s7|] eqn:Fall in E; [|discriminate].
  destruct (vm_jumps_check _) as [[] s9|] eqn:J in E; [|discriminate].
  pose proof (CGlobalFinish.final_state _ _ _ _ _ _ After Fall J) as Final.
  pose proof (CGlobalState.blocks _ (term_eqb cls (TAtom "data")) Final) as Blocks.
  match type of E with (match ?loop ?bs [] [] [] with _ => _ end) = _ =>
    assert (All : forall xs acc vals sites, Forall closed xs -> Forall clean acc ->
      Forall clean (fst (fst (loop xs acc vals sites)))) end.
  { clear -s9. induction xs as [|[[[lbl phis] ins] [os jmp]] xs IH]; intros acc vals sites A K.
    - now apply Forall_rev.
    - inversion A as [|? ? Head Rest]; subst. destruct Head as [Ph [Ins Jump]].
      cbn beta iota zeta. destruct (fold_left _ phis _). destruct (fold_left _ ins _) as [[idx vs] ss].
      apply IH; [exact Rest|]. constructor; [unfold ir_block; assemble|exact K]. }
  match type of E with (match ?loop ?input [] [] [] with _ => _ end) = _ =>
    specialize (All input [] [] [] Blocks (Forall_nil _));
    destruct (loop input [] [] []) as [[bs vs] ss] in E,All end.
  injection E as <- _ _. cbn [fst] in All. constructor; [|constructor; [exact I|constructor]].
  cbn [CGlobalCode.code ir_func]. assemble.
Qed.
