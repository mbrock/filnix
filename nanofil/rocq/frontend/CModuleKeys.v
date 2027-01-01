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

Theorem lowered opts items result : c_module_opts opts items = TOk result -> keys (cm_items result).
Proof.
  cbv beta zeta delta [c_module_opts].
  generalize top used aliases directives weak_key.
  generalize top_item_f with_used_inlines alias_kinds module_asm_symbols weak_alias_item
    builtin_declarations weak_aliases weak_symbols filc_directives.
  intros step inline resolve assemble weak_item builtins prepare symbols dirs Top Used Alias Asm Weak E.
  match type of E with (match ?wr with _ => _ end) = _ => destruct wr as [raw|]; [|discriminate] end.
  destruct (prepare raw) as [[decls pending]|]; [|discriminate].
  match type of E with (match ?go decls ?e ?g [] with _ => _ end) = _ =>
    assert (T : forall ds e0 g0 acc xs e1 g1, keys acc -> go ds e0 g0 acc = TOk (xs,e1,g1) -> keys xs);
    [|destruct (go decls e g []) as [[[fs env] lg]|] eqn:F; [|discriminate]] end.
  { clear E. intros ds. induction ds as [|d rest IH]; intros e0 g0 acc xs e1 g1 A R.
    - injection R as <- _ _. exact A.
    - cbn beta iota zeta in R. destruct (step _ _ _ _ _ _) as [[[ys ey] gy]|] eqn:Y; [|discriminate].
      eapply IH; [|exact R]. apply Forall_app. split; [exact A|eapply Top; exact Y]. }
  match type of E with (match ?go pending env [] with _ => _ end) = _ =>
    assert (W : forall ds e0 acc xs e1, keys acc -> go ds e0 acc = TOk (xs,e1) -> keys xs);
    [|destruct (go pending env []) as [[ws env2]|] eqn:B; [|discriminate]] end.
  { clear E. intros ds. induction ds as [|d rest IH]; intros e0 acc xs e1 A R.
    - injection R as <- _. now apply Forall_rev.
    - cbn beta iota zeta in R. destruct (weak_item _ _) as [[i ei]|] eqn:Y; [|discriminate].
      eapply IH; [|exact R]. constructor; [eapply Weak; exact Y|exact A]. }
  destruct (inline _ _ _ _) as [[[expanded ex] gx]|] eqn:X; [|discriminate].
  destruct (symbols _ _); [|discriminate]. destruct (resolve _) eqn:R; [|discriminate].
  destruct (dirs _); [|discriminate]. destruct (assemble _ _) as [[linked fin]|] eqn:L; [|discriminate].
  injection E as <-. cbn [cm_items]. apply Forall_app. split.
  - apply launder,calls. eapply Asm; [|exact L]. eapply Alias; [|exact R]. apply weak.
    eapply Used; [|exact X]. apply Forall_app. split; [eapply T; [|exact F]|eapply W; [|exact B]]; constructor.
  - unfold variadic_declarations. apply Forall_map,Forall_forall. intros; reflexivity.
Qed.
