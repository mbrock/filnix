(** The whole-file checker visits the same emitted code for many calls.
    We share the listing and its return-address bound across those checks.
    We also check calls likely to fail before scanning every other site. *)
From Stdlib Require Import List Bool Btauto.
From Nanofil Require Import Term Syntax Cfg Transport ValidFast.
From Backend Require Import Asm Plan Checks Compile Amd64Compiled Amd64AuditCompiler
  Amd64Labels Gimso SelectDriver SelectReads.
From Backend Require Certified SelectFamilies SelectInvoke SelectOutsideForm
  SelectGetterForm SelectNamedTarget SelectNamedSpan SelectLibrarySpan.
Import ListNotations.

(** Long signatures and callers with local objects can fail before the
    checker needs the [[thunk]] body. This choice changes only the order
    of the tests. The two passes cover every site for any predicate. *)
Definition priority x := match action x with
  | Instruction _ _ _ op => match SelectInvoke.decode_named (SelectFamilies.unmark op) with
    | Some (_,_,TEntry _ (SigNever _ _),_) => true
    | Some _ => match local_objects (fn x) with [] => false | _ => true end
    | None => false end
  | _ => false end.

Definition pass (p : plan_item -> bool) (test : plan_item -> bool) :=
  forallb (fun part : option (list plan_item) => match part with
    | Some xs => forallb (fun x => if p x then test x else true) xs
    | None => false end).

Lemma split_pass p test xs : pass p test xs && pass (fun x => negb (p x)) test xs =
  forallb (fun part => match part with Some ys => forallb test ys | None => false end) xs.
Proof.
  assert (Each : forall ys, forallb (fun x => if p x then test x else true) ys &&
    forallb (fun x => if negb (p x) then test x else true) ys = forallb test ys).
  { induction ys as [|x ys IH]; [reflexivity|]. cbn [forallb]. rewrite <- IH.
    destruct (p x), (test x); cbn; now rewrite ?andb_false_r. }
  unfold pass. induction xs as [|[ys|] xs IH]; [reflexivity| |reflexivity].
  cbn [forallb]. rewrite <- IH, <- Each. btauto.
Qed.

(** Several selection rules ask the compiler for the whole module's
    output. Copying the rules here would give us two versions to maintain.
    Instead, Ltac unfolds the paths to that request and abstracts the
    expression as an argument. Rocq checks the resulting Gallina term. *)
Definition with_output (md : Syntax.module) (out : option (list (list (list line)))) : plan_item -> bool :=
  ltac:(let t := eval cbv beta iota zeta delta [SelectFamilies.family SelectFamilies.family_for
    SelectFamilies.family_with SelectFamilies.fam_free SelectFamilies.thunk_family
    SelectFamilies.thunk_for SelectFamilies.thunk_with SelectGetterForm.fam_get
    SelectGetterForm.plt_ok SelectGetterForm.imported_ok SelectNamedTarget.accepts]
    in (SelectFamilies.family md) in
    let body := eval pattern (force_pieces (Regs.module_code_allocated md)) in t in
    lazymatch body with ?k _ => exact (k out) end).

(** Once the output is known, each span check can use the same listing
    and upper bound on return addresses. The two let bindings sit outside
    the function that the extracted checker calls for each site. *)
Definition shared md os : plan_item -> bool :=
  let code := output_lines os in
  let bound := SelectOutsideForm.item_end os md in
  ltac:(let t := eval cbv beta iota zeta delta [with_output SelectOutsideForm.thunk_spans
    SelectLibrarySpan.check SelectLibrarySpan.check_for SelectNamedSpan.spans
    SelectNamedSpan.spans_for SelectOutsideForm.span SelectOutsideForm.quiet SelectOutsideForm.shortcut]
    in (with_output md (Some os)) in
    let body := eval pattern (output_lines os), (SelectOutsideForm.item_end os md) in t in
    lazymatch body with ?k _ _ => exact (k code bound) end).

Lemma same md os : force_pieces (Regs.module_code_allocated md) = Some os ->
  shared md os = SelectFamilies.family md.
Proof.
  intro E. change (with_output md (Some os) = with_output md (force_pieces (Regs.module_code_allocated md))).
  now rewrite E.
Qed.

(** The symbol table belongs to the module. Building it inside the
    callback in [pieces] would scan the module once for every item. *)
Definition prepared md :=
  let sy := Abi.module_symbols md in
  numbered (fun i it => [items_of sy i it]) 0 md.

(** The first pass uses the original predicate because it can reject
    a call without emitting the file. Preparing [shared] before that pass
    would force the entire listing and compute its bound even on failure.
    The second pass checks the remaining sites against the emitted file. *)
Definition checked md :=
  match valid_fast md with
  | Some true => if plain_reads md then
      let xs := prepared md in
      if pass priority (SelectFamilies.family md) xs then
        match force_pieces (Regs.module_code_allocated md) with
        | Some os => if pass (fun x => negb (priority x)) (shared md os) xs then
            let code := output_lines os in if unique_labels code then Some code else None
            else None
        | None => None end
      else None
    else None
  | _ => None end.

Theorem checked_eq md : checked md = Certified.checked md.
Proof.
  unfold checked,Certified.checked,all_in_family.
  destruct (valid_fast md) as [[]|]; try reflexivity.
  rewrite <- (split_pass priority). change (prepared md) with (pieces md).
  destruct (plain_reads md); [|reflexivity].
  destruct (pass priority (SelectFamilies.family md) (pieces md)); [|reflexivity].
  cbn [andb]. destruct (force_pieces (Regs.module_code_allocated md)) as [os|] eqn:E.
  - now rewrite (same md os E).
  - destruct (pass _ _ _); reflexivity.
Qed.

Definition copied (mode : checks_mode) (src : term) : option (list line) :=
  let* encoded := Pizlonate.pizlonate_module src in
  let* md := decode_module encoded in
  match valid_fast md with
  | Some true => checked (checks_module mode md)
  | _ => None end.

Definition full (mode : checks_mode) (src : term) : option (list line) :=
  let* promoted := Promote.promote_module src in
  let* propagated := Copy.copy_module promoted in
  copied mode propagated.

(** The frontend can use either entry point. Both return exactly the
    listing or refusal specified by [Certified], for every input. *)
Theorem copied_eq mode src : copied mode src = Certified.copied mode src.
Proof.
  unfold copied,Certified.copied. destruct (Pizlonate.pizlonate_module src) as [e|]; [|reflexivity].
  destruct (decode_module e) as [md|]; [|reflexivity].
  destruct (valid_fast md) as [[]|]; try reflexivity. apply checked_eq.
Qed.

Theorem full_eq mode src : full mode src = Certified.full mode src.
Proof.
  unfold full,Certified.full. destruct (Promote.promote_module src) as [p|]; [|reflexivity].
  destruct (Copy.copy_module p); [apply copied_eq|reflexivity].
Qed.
