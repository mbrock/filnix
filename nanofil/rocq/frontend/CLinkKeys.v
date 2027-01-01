(** The C frontend resolves aliases and assembler directives before
    it rewrites calls and integer conversions. These passes may change
    which string names an item, but they keep the name an atom. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Backend Require Import GetterSource.
From Frontend Require Import CAst CPp CTypeAst CLaunder CLowerState CLowerAsm CLower CKeys.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma weak ws xs : keys xs -> keys (weak_linkage ws xs).
Proof.
  intro H. destruct ws; [exact H|]. unfold weak_linkage. apply Forall_app. split.
  - apply Forall_map. eapply Forall_impl; [|exact H]. intros i K. unfold weak_item_rewrite.
    repeat match goal with |- key (match ?x with _ => _ end) => destruct x; try exact K end; reflexivity.
  - apply Forall_flat_map,Forall_forall. intros sym _. destruct (_ && _); repeat constructor.
Qed.

Lemma aliases xs ys : keys xs -> alias_kinds xs = TOk ys -> keys ys.
Proof.
  intro A. cbv beta delta [alias_kinds].
  match goal with |- (let chain := ?ch in _) = _ -> _ => generalize ch end.
  intros chain E. cbv zeta in E.
  match type of E with ?go xs [] = _ =>
    enough (H : forall items acc, keys items -> keys acc -> go items acc = TOk ys -> keys ys)
      by (exact (H xs [] A (Forall_nil _) E)) end.
  clear E. intros items acc K. revert acc. induction K as [|i rest I R IH]; intros acc H E.
  - injection E as <-. now apply Forall_rev.
  - cbn beta iota zeta in E.
    repeat match type of E with
    | (match ?x with _ => _ end) = _ => destruct x; try discriminate
    end; (eapply IH; [|exact E]; constructor; auto; reflexivity).
Qed.

Lemma rename fin i : key i -> key (rename_item_term fin i).
Proof.
  intro K. unfold rename_item_term.
  repeat match goal with |- key (match ?x with _ => _ end) => destruct x; try exact K end; reflexivity.
Qed.

Lemma linkage l i j : key i -> apply_item_linkage l i = TOk j -> key j.
Proof.
  intros K E. unfold apply_item_linkage in E.
  repeat match type of E with (match ?x with _ => _ end) = _ => destruct x; try discriminate end;
    injection E as <-; exact K.
Qed.

Lemma directives ds xs ys fin : keys xs -> module_asm_symbols ds xs = TOk (ys,fin) -> keys ys.
Proof.
  intros A E. unfold module_asm_symbols in E. destruct ds; [now injection E as <- _|].
  match type of E with (match ?run with _ => _ end) = _ => destruct run as [[[[cur merged] als] links]|]; [|discriminate] end.
  match type of E with (match ?go xs [] with _ => _ end) = _ =>
    assert (M : forall items acc out, keys items -> keys acc -> go items acc = TOk out -> keys out);
    [|destruct (go xs []) as [out|] eqn:B; [|discriminate]] end.
  - clear E. intros items acc out K. revert acc. induction K as [|i rest I R IH]; intros acc H E.
    + injection E as <-. now apply Forall_rev.
    + cbn beta iota zeta in E. match type of E with (if ?test then _ else _) = _ => destruct test end.
      * eapply IH; eassumption.
      * match type of E with (match ?run with _ => _ end) = _ => destruct run eqn:F; [|discriminate] end.
        eapply IH; [|exact E]. constructor; [|exact H]. destruct (ir_item_symbol i) in F.
        -- destruct (find _ _) as [[s l]|] in F; [eapply linkage; [apply rename; exact I|exact F]|].
           injection F as <-. now apply rename.
        -- injection F as <-. now apply rename.
  - injection E as <- _. apply Forall_app. split; [exact (M _ _ _ A (Forall_nil _) B)|].
    apply Forall_map,Forall_forall. intros. reflexivity.
Qed.

Lemma calls xs : keys xs -> keys (unprototyped_calls xs).
Proof.
  intro A. unfold unprototyped_calls. apply Forall_map. eapply Forall_impl; [|exact A].
  intros [| |f [|s [|l [|r [|ps [|[| | |bs] [|]]]]]]|] K; try exact K.
  destruct (String.eqb f "func"); exact K.
Qed.

Lemma function i rs : key i -> key (fst (launder_func i rs)).
Proof.
  intro K. unfold launder_func. generalize run_demands run_analysis. intros demands analysis.
  repeat match goal with |- key (fst (match ?x with _ => _ end)) => destruct x; try exact K end.
Qed.

Lemma launder xs : keys xs -> keys (launder_module xs).
Proof.
  intro A. unfold launder_module.
  match goal with |- keys (match ?run with _ => _ end) =>
    assert (H : keys (fst run)); [|destruct run as [ys m]] end.
  - eapply folded with (P:=key) (Q:=fun p => keys (fst p)); [|exact A|constructor].
    intros [acc cs] i K I. cbn beta iota zeta.
    destruct i as [| |f [|n [|l [|r [|ps [|bs [|]]]]]]|]; try now constructor.
    destruct (String.eqb f "func"); [|now constructor].
    match goal with |- keys (fst (match launder_func ?i ?rs with _ => _ end)) =>
      pose proof (function i rs I) as F; destruct (launder_func i rs) end. now constructor.
  - apply Forall_map. eapply Forall_impl; [|apply Forall_rev; exact H].
    intros [| |f [|n [|l [|]]]|] K; try exact K.
    destruct (String.eqb f "context"); [destruct (nm_find n m)|]; exact K.
Qed.
