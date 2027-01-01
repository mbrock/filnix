(** The linker can rename a symbol or turn a direct call into a copy
    followed by an indirect call. Each global reference in the resulting
    code still names an atom, including the source of the new copy. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CLowerState CLowerAsm CLower CKeys
  CGlobalTerms CLowerGlobals CGlobalCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma weak ws xs : Forall code xs -> Forall code (weak_linkage ws xs).
Proof.
  intro H. destruct ws; [exact H|]. unfold weak_linkage. apply Forall_app. split.
  - apply Forall_map. eapply Forall_impl; [|exact H]. intros i K. unfold weak_item_rewrite.
    repeat match goal with |- code (match ?x with _ => _ end) => destruct x; try exact K end;
      cbn [code] in K |- *; unpack; assemble.
  - apply Forall_flat_map,Forall_forall. intros sym _. destruct (_ && _); repeat constructor.
Qed.

(** Resolving a chain replaces the five fields of an alias declaration
    with a shorter record. No new function body enters the list. *)
Lemma aliases xs ys : Forall code xs -> alias_kinds xs = TOk ys -> Forall code ys.
Proof.
  intro A. cbv beta delta [alias_kinds].
  match goal with |- (let chain := ?ch in _) = _ -> _ => generalize ch end.
  intros chain E. cbv zeta in E.
  match type of E with ?go xs [] = _ =>
    enough (H : forall items acc, Forall code items -> Forall code acc -> go items acc = TOk ys -> Forall code ys)
      by (exact (H xs [] A (Forall_nil _) E)) end.
  clear E. intros items acc K. revert acc. induction K as [|i rest I R IH]; intros acc H E.
  - injection E as <-. now apply Forall_rev.
  - cbn beta iota zeta in E.
    repeat match type of E with
    | (match ?x with _ => _ end) = _ => destruct x; try discriminate
    end; (eapply IH; [|exact E]; constructor; auto; exact Logic.I).
Qed.

(** Assembler directives can rename a reference inside a nested term.
    The renamer treats symbol offsets specially and leaves the offset
    itself unchanged. *)
Lemma references fin t : clean t -> clean (rename_refs_term fin t).
Proof.
  induction t as [t A] using deep. destruct t as [| |f xs|xs]; try solve [intro; constructor].
  - cbn in A. intro H. inversion H as [| |? ? G S B|]; subst.
    assert (M : Forall clean (map (rename_refs_term fin) xs)).
    { apply Forall_map. rewrite Forall_forall in *. auto. }
    assert (Default : clean (TApp f (map (rename_refs_term fin) xs))).
    { constructor; [|exact S|exact M]. intros E n Eq. destruct xs as [|x [|y rest]]; try discriminate.
      injection Eq as <-. specialize (G E x eq_refl). destruct x; try discriminate. reflexivity. }
    destruct xs as [|x [|y [|z rest]]]; [exact Default| | |destruct x; exact Default].
    + destruct x; try exact Default. cbn [rename_refs_term]. destruct (_ || _); [|exact H].
      constructor; [intros _ n [= <-]; reflexivity|exact S|assemble].
    + destruct x; try exact Default. cbn [rename_refs_term]. destruct (String.eqb _ _); [|exact Default].
      unpack. assemble.
  - cbn in A. intro H. unpack. constructor. apply Forall_map. rewrite Forall_forall in *. auto.
Qed.

Lemma rename fin i : code i -> code (rename_item_term fin i).
Proof.
  intro K. unfold rename_item_term.
  repeat match goal with |- code (match ?x with _ => _ end) => destruct x; try exact K end;
    cbn [code] in K |- *; unpack; repeat first [apply references; assumption | assumption | solve [intros; discriminate] | constructor].
Qed.

Lemma linkage l i j : code i -> apply_item_linkage l i = TOk j -> code j.
Proof.
  intros K E. unfold apply_item_linkage in E.
  repeat match type of E with (match ?x with _ => _ end) = _ => destruct x; try discriminate end;
    injection E as <-; try exact K.
  cbn [code] in K |- *. unpack. repeat match goal with |- context [if ?x then _ else _] => destruct x end; assemble.
Qed.

Lemma directives ds xs ys fin : Forall code xs -> module_asm_symbols ds xs = TOk (ys,fin) -> Forall code ys.
Proof.
  intros A E. unfold module_asm_symbols in E. destruct ds; [now injection E as <- _|].
  match type of E with (match ?run with _ => _ end) = _ => destruct run as [[[[cur merged] als] links]|]; [|discriminate] end.
  match type of E with (match ?go xs [] with _ => _ end) = _ =>
    assert (M : forall items acc out, Forall code items -> Forall code acc -> go items acc = TOk out -> Forall code out);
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
    apply Forall_map,Forall_forall. intros. exact I.
Qed.

(** A call without a prototype can disagree with the definition that
    the linker finds. In that case the lowerer copies the symbol into
    a temporary and calls through it. Both paths use the string from
    the original call and keep the original arguments. *)
Lemma calls xs : Forall code xs -> Forall code (unprototyped_calls xs).
Proof.
  intro A. cbv beta delta [unprototyped_calls].
  lazymatch goal with |- Forall _ (let a := ?aliases in let d := ?defs in _) =>
    generalize aliases,defs end.
  intros names signatures. cbv zeta. apply Forall_map. eapply Forall_impl; [|exact A].
  intros [| |f [|s [|l [|r [|ps [|[| | |bs] [|]]]]]]|] K; try exact K.
  destruct (String.eqb f "func"); [|exact K]. cbn [code] in K |- *. unpack.
  lazymatch goal with |- clean (TApp _ [_;_;_;_;TList (?blocks _ _ _)]) =>
    assert (B : forall blks n acc, Forall clean blks -> Forall clean acc -> Forall clean (blocks blks n acc)) end.
  { clear -names signatures. intros blks n acc H. revert n acc. induction H as [|b rest C R IH]; intros n acc Acc.
    - now apply Forall_rev.
    - destruct b as [| |bf [|bl [|phis [|[| | |ins] [|jmp [|]]]]]|]; try (apply IH; now constructor).
      cbv beta iota zeta. destruct (String.eqb bf "block"); [|apply IH; now constructor].
      lazymatch goal with |- Forall _ (match ?loop _ _ _ with _ => _ end) =>
        assert (Body : forall insts k ia, Forall clean insts -> Forall clean ia -> Forall clean (fst (loop insts k ia))) end.
      { clear -names signatures. intros insts k ia H. revert k ia. induction H as [|i more D M Step]; intros k ia Clean.
        - now apply Forall_rev.
        - destruct i as [| |cf [|res [|[| |uf [|[|sym| |] [|]]|] [|[| | |args] [|]]]]|];
            try (apply Step; now constructor).
          cbv beta iota zeta. destruct (_ && _); [|apply Step; now constructor].
          unpack. pose proof (global_name sym).
          destruct (smap_find _ _) as [[[ks var] ret]|]; [destruct (_ || _)|]; apply Step;
            unfold ir_call,ir_let,ir_tmp; assemble. }
      unpack. specialize (Body ins n [] ltac:(assumption) (Forall_nil _)).
      lazymatch goal with |- Forall _ (match ?run with _ => _ end) => destruct run end.
      cbn [fst] in Body. apply IH. assemble. }
  specialize (B bs 0%Z [] ltac:(assumption) (Forall_nil _)). assemble.
Qed.
