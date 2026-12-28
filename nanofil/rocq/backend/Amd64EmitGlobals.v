(** We prove that the names in a validated module
    keep an earlier definition from capturing a
    label of a later function. We test the source
    spellings and use the [[validator]] to rule out
    duplicate definitions. No test on the emitted
    assembly file is needed. *)

From Stdlib Require Import List String Ascii Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AuditModule Amd64AuditPiece Amd64EmitSymbols Amd64EmitDataLabels.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Uniqueness in the source

    The validator inserts definitions into a map.
    We follow its traversal to a given item and
    recover the freshness of that name with respect
    to every preceding definition. *)

Definition insert_global (acc : option (nmap unit)) it :=
  match acc with
  | None => None
  | Some seen =>
      match defined_name it with
      | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
      | None => Some seen
      end
  end.

Lemma prior_duplicate md :
  fold_left insert_global md None = None.
Proof. induction md; [reflexivity|exact IHmd]. Qed.

Lemma fresh_at md index it n seen final :
  fold_left insert_global md (Some seen) = Some final ->
  nth_error md index = Some it -> defined_name it = Some n ->
  nm_mem n seen = false /\ forall earlier, In earlier (firstn index md) ->
    defined_name earlier <> Some n.
Proof.
  revert index seen. induction md as [|head rest IH]; intros [|index] seen Done Here Name;
    try discriminate Here.
  - injection Here as ->. cbn [fold_left insert_global] in Done. rewrite Name in Done.
    destruct (nm_mem n seen) eqn:Present.
    + rewrite prior_duplicate in Done. discriminate.
    + split; [reflexivity|intros earlier []].
  - cbn [fold_left insert_global] in Done.
    destruct (defined_name head) as [x|] eqn:First.
    + destruct (nm_mem x seen) eqn:Miss; [rewrite prior_duplicate in Done; discriminate|].
      destruct (IH _ _ Done Here Name) as [Fresh Earlier].
      rewrite nm_mem_add, orb_false_iff in Fresh. destruct Fresh as [Other Before].
      split; [exact Before|]. intros a [<-|Member]; [|now apply Earlier].
      rewrite First. intro Eq. injection Eq as ->. now rewrite term_eqb_refl in Other.
    + destruct (IH _ _ Done Here Name) as [Fresh Earlier].
      split; [exact Fresh|]. intros a [<-|Member]; [congruence|now apply Earlier].
Qed.

Theorem validated_fresh md index it n :
  valid md = Some true -> nth_error md index = Some it -> defined_name it = Some n ->
  forall earlier, In earlier (firstn index md) -> defined_name earlier <> Some n.
Proof.
  unfold valid. destruct (existsb _ md); [discriminate|].
  intro Valid. injection Valid as Items. apply andb_true_iff in Items as [Names _].
  unfold unique_names in Names.
  change (match fold_left insert_global md (Some nm_empty) with Some _ => true | None => false end = true) in Names.
  destruct (fold_left insert_global _ _) as [final|] eqn:Done; [|discriminate].
  intros Here Name. exact (proj2 (fresh_at _ _ _ _ _ _ Done Here Name)).
Qed.

(** ## Source spellings

    Global definitions use atoms without dots.
    Functions also leave the prefix reserved for
    data to the data emitter. Weak declarations
    need no spelling check because they introduce
    no labels. *)

Definition clear_name n :=
  match n with
  | TAtom s => excludes "."%char s
  | _ => false
  end.

Definition clear_item it :=
  match defined_name it with
  | None => true
  | Some n => clear_name n &&
      match it with
      | IFunc _ => negb (prefix "pizlonated" (name_text n))
      | _ => true
      end
  end.

Definition clear_globals md := forallb clear_item md.

Lemma clear_spelling n :
  clear_name n = true -> n = TAtom (name_text n) /\ excludes "."%char (name_text n) = true.
Proof. destruct n; try discriminate. intro Name. now split. Qed.

Lemma disjoint_symbols md index f earlier n s :
  valid md = Some true -> clear_globals md = true ->
  nth_error md index = Some (IFunc f) ->
  In earlier (firstn index md) -> defined_name earlier = Some n ->
  owns (name_text (fn_name f)) s -> ~ defines (name_text n) s.
Proof.
  intros Valid Clear Fn Prior Name Owner Other.
  unfold clear_globals in Clear. rewrite forallb_forall in Clear.
  pose proof (Clear _ (nth_error_In _ _ Fn)) as FunctionName.
  apply andb_true_iff in FunctionName as [Simple Free]. apply negb_true_iff in Free.
  assert (Member : In earlier md).
  { rewrite <- (firstn_skipn index md). apply in_or_app. now left. }
  specialize (Clear earlier Member). unfold clear_item in Clear. rewrite Name in Clear.
  apply andb_true_iff in Clear as [Plain _].
  destruct (clear_spelling _ Simple) as [F Left]. destruct (clear_spelling _ Plain) as [N Right].
  pose proof (separate_symbols _ _ _ Left Right Free Owner Other) as Same.
  apply (validated_fresh _ _ _ (fn_name f) Valid Fn eq_refl earlier Prior). congruence.
Qed.


(** ## Definitions in earlier pieces

    The module emitter preserves item order and
    appends the thunks at the end. Any label in
    the lines before an item must therefore be
    defined by an earlier item. *)

Lemma prefix_origin sy md rest outputs index it s :
  force_pieces (map (item_piece_allocated sy) md ++ rest) = Some outputs ->
  nth_error md index = Some it ->
  In s (symbolic_labels (lines_before outputs index)) ->
  exists earlier code, In earlier (firstn index md) /\
    item_code_allocated sy earlier = Some code /\ In s (symbolic_labels code).
Proof.
  unfold force_pieces. revert outputs index.
  induction md as [|head md IH]; intros outputs [|index] Done Here Present;
    try discriminate Here; try contradiction Present.
  cbn [map app all_some] in Done. unfold item_piece_allocated at 1 in Done.
  destruct (item_code_allocated sy head) as [code|] eqn:Emit; [|discriminate].
  destruct (all_some _ _) as [more|] eqn:Tail; [|discriminate].
  injection Done as <-.
  change (In s (symbolic_labels (code ++ lines_before more index))) in Present.
  rewrite symbolic_labels_app, in_app_iff in Present.
  destruct Present as [First|Later].
  - exists head,code. split; [now left|now split].
  - destruct (IH _ index eq_refl Here Later) as (earlier & ls & Member & Proof).
    exists earlier,ls. split; [now right|exact Proof].
Qed.

Definition function_names md sy :=
  forall f ls, In (IFunc f) md -> item_code_allocated sy (IFunc f) = Some ls ->
    labels_obey (owns (name_text (fn_name f))) ls.

Lemma definition_origin md sy it code s :
  function_names md sy -> In it md -> item_code_allocated sy it = Some code ->
  In s (symbolic_labels code) ->
  exists n, defined_name it = Some n /\ defines (name_text n) s.
Proof.
  intros Functions Member Emit Present.
  destruct it as [f|n t|n lk al items|n lk target]; try discriminate.
  - exists (fn_name f). split; [reflexivity|]. apply PublicName.
    exact (proj1 (Forall_forall _ _) (Functions _ _ Member Emit) _ Present).
  - cbn [item_code_allocated] in Emit. injection Emit as <-.
    destruct (defined_name (IData n lk al items)) as [x|] eqn:Name.
    + assert (Same : x = n) by (destruct lk; inversion Name; reflexivity).
      subst x. exists n. split; [reflexivity|].
      exact (proj1 (Forall_forall _ _) (data_labels _ _ _ _) _ Present).
    + destruct lk; try discriminate. rewrite weak_no_labels in Present. contradiction.
  - cbn [item_code_allocated] in Emit. injection Emit as <-.
    exists n. split; [reflexivity|].
    exact (proj1 (Forall_forall _ _) (alias_labels _ _ _ _) _ Present).
Qed.

Theorem separated_function md outputs index f code :
  valid md = Some true -> clear_globals md = true ->
  function_names md (module_symbols md) ->
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) ->
  item_code_allocated (module_symbols md) (IFunc f) = Some code ->
  separated_piece (lines_before outputs index) code.
Proof.
  intros Valid Clear Functions Built Fn Emit s Target Earlier.
  destruct (prefix_origin _ _ _ _ _ _ _ Built Fn Earlier) as (it & ls & Prior & Lines & Present).
  assert (Member : In it md).
  { rewrite <- (firstn_skipn index md). apply in_or_app. now left. }
  destruct (definition_origin _ _ _ _ _ Functions Member Lines Present) as (n & Name & Def).
  pose proof (Functions _ _ (nth_error_In _ _ Fn) Emit) as Scope.
  exact (disjoint_symbols _ _ _ _ _ _ Valid Clear Fn Prior Name (proj1 (Forall_forall _ _) Scope _ Target) Def).
Qed.
