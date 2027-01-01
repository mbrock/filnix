(** The C frontend can only emit an atom as a definition key.
    We prove this for every successful lowering, regardless of the
    input declarations, the options or the choice of assembler names. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Backend Require Import GetterSource.
From Frontend Require Import CAst CPp CTypeAst CTypeTables CTypes CLaunder CLowerState CLowerAsm CLower
  CKeys CTopKeys CLinkKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The frontend gathers declarations and deferred functions before
    it resolves aliases. We follow this traversal once for both the
    names of definitions and the references in function bodies. *)
Lemma assembled (P : term -> Prop) opts items result :
  (forall fuel o ext it env lg xs e g, top_item_f fuel o ext it env lg = TOk (xs,e,g) -> Forall P xs) ->
  (forall o fs env lg xs e g, Forall P fs -> with_used_inlines o fs env lg = TOk (xs,e,g) -> Forall P xs) ->
  (forall xs ys, Forall P xs -> alias_kinds xs = TOk ys -> Forall P ys) ->
  (forall ds xs ys fin, Forall P xs -> module_asm_symbols ds xs = TOk (ys,fin) -> Forall P ys) ->
  (forall a env i e, weak_alias_item a env = TOk (i,e) -> P i) ->
  (forall ws xs, Forall P xs -> Forall P (weak_linkage ws xs)) ->
  (forall xs, Forall P xs -> Forall P (unprototyped_calls xs)) ->
  (forall xs, Forall P xs -> Forall P (launder_module xs)) ->
  (forall env fin xs, Forall P (variadic_declarations env fin xs)) ->
  c_module_opts opts items = TOk result -> Forall P (cm_items result).
Proof.
  cbv beta zeta delta [c_module_opts].
  generalize top_item_f with_used_inlines alias_kinds module_asm_symbols weak_alias_item
    builtin_declarations weak_aliases weak_symbols filc_directives.
  intros step inline resolve assemble weak_item builtins prepare symbols dirs Top Used Alias Asm Weak Link Calls Launder Var E.
  match type of E with (match ?wr with _ => _ end) = _ => destruct wr as [raw|]; [|discriminate] end.
  destruct (prepare raw) as [[decls pending]|]; [|discriminate].
  match type of E with (match ?go decls ?e ?g [] with _ => _ end) = _ =>
    assert (T : forall ds e0 g0 acc xs e1 g1, Forall P acc -> go ds e0 g0 acc = TOk (xs,e1,g1) -> Forall P xs);
    [|destruct (go decls e g []) as [[[fs env] lg]|] eqn:F; [|discriminate]] end.
  { clear E. intros ds. induction ds as [|d rest IH]; intros e0 g0 acc xs e1 g1 A R.
    - injection R as <- _ _. exact A.
    - cbn beta iota zeta in R. destruct (step _ _ _ _ _ _) as [[[ys ey] gy]|] eqn:Y; [|discriminate].
      eapply IH; [|exact R]. apply Forall_app. split; [exact A|eapply Top; exact Y]. }
  match type of E with (match ?go pending env [] with _ => _ end) = _ =>
    assert (W : forall ds e0 acc xs e1, Forall P acc -> go ds e0 acc = TOk (xs,e1) -> Forall P xs);
    [|destruct (go pending env []) as [[ws env2]|] eqn:B; [|discriminate]] end.
  { clear E. intros ds. induction ds as [|d rest IH]; intros e0 acc xs e1 A R.
    - injection R as <- _. now apply Forall_rev.
    - cbn beta iota zeta in R. destruct (weak_item _ _) as [[i ei]|] eqn:Y; [|discriminate].
      eapply IH; [|exact R]. constructor; [eapply Weak; exact Y|exact A]. }
  destruct (inline _ _ _ _) as [[[expanded ex] gx]|] eqn:X; [|discriminate].
  destruct (symbols _ _); [|discriminate]. destruct (resolve _) eqn:R; [|discriminate].
  destruct (dirs _); [|discriminate]. destruct (assemble _ _) as [[linked fin]|] eqn:L; [|discriminate].
  injection E as <-. cbn [cm_items]. apply Forall_app. split.
  - apply Launder,Calls. eapply Asm; [|exact L]. eapply Alias; [|exact R]. apply Link.
    eapply Used; [|exact X]. apply Forall_app. split; [eapply T; [|exact F]|eapply W; [|exact B]]; constructor.
  - apply Var.
Qed.

Theorem lowered opts items result : c_module_opts opts items = TOk result -> keys (cm_items result).
Proof.
  refine (assembled key opts items result top used aliases directives weak_key weak calls launder _).
  intros. unfold variadic_declarations. apply Forall_map,Forall_forall. intros; reflexivity.
Qed.
