(** ResultCheck.v tests that both sides of every direct call plan the same
    result area. The test plans every function. The compiler has already built
    those plans, or is about to build them, so the test does its most expensive
    work twice.

    In this file we run the same test on plans that exist already. We first put
    the protocol of every function in a table. We then test one plan at a time
    against the table. The emitter can test a plan just before it prints the
    function, and the certified checker can test the plans that it keeps with
    its items. We also give a cheaper form of the separate check, for a caller
    that has no plans. The theorems compare each form with ResultCheck.v, for
    every module.

    The compiler and the admission rules do not use any of these tests yet. *)
From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Regs Amd64Compiled ResultCheck.
From Backend Require SelectDriver Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope list_scope.

(** ## The table

    The test needs only the return type of a callee, so it never needs the
    callee's plan. ResultCheck.v searches the module for the callee of every
    call. We visit the module once and record the protocol of every name. The
    first item with a name wins, as it does in the search. *)
Definition add_protocol table it := let add n p := if nm_mem n table then table else nm_add n p table in
  match it with IFunc f => add (fn_name f) (return_protocol (fn_ret f)) | IOutside n _ => add n None | _ => table end.
Definition protocols md := fold_left add_protocol md (nm_empty : nmap (option protocol)).
Lemma table_found g md : forall table, nm_find g (fold_left add_protocol md table) = match nm_find g table with
  | Some p => Some p
  | None => option_map (fun d => match d with Semantics.Defined h => return_protocol (fn_ret h) | Semantics.Outside _ => None end) (find_direct g md) end.
Proof.
  induction md as [|it md IH]; intro table; [cbn [fold_left find_direct option_map]; now destruct (nm_find g table)|]. cbn [fold_left]. rewrite IH. clear IH.
  assert (Add : forall n p, nm_find g (if nm_mem n table then table else nm_add n p table) = match nm_find g table with Some q => Some q | None => if name_eqb n g then Some p else None end).
  { intros n p. destruct (nm_mem n table) eqn:M; unfold nm_mem in M.
    - destruct (nm_find g table) eqn:G; [reflexivity|]. destruct (name_eqb n g) eqn:E; [|reflexivity]. apply term_eqb_eq in E as ->. now rewrite G in M.
    - rewrite nm_find_add. destruct (name_eqb g n) eqn:E.
      + apply term_eqb_eq in E as ->. unfold name_eqb. rewrite term_eqb_refl. now destruct (nm_find n table).
      + destruct (nm_find g table); [reflexivity|]. destruct (name_eqb n g) eqn:E'; [|reflexivity]. apply term_eqb_eq in E' as ->. unfold name_eqb in E. now rewrite term_eqb_refl in E. }
  destruct it as [f|n t|n lk al its|n lk t]; cbn [add_protocol find_direct]; rewrite ?Add; try (now destruct (nm_find g table)); destruct (nm_find g table); try reflexivity; now destruct (name_eqb _ _).
Qed.

(** ## The test of one plan

    We look up the callee of each direct call in the table. The theorem
    [plan_fits_eq] says that this answers as the search does, for any plan. *)
Definition action_fits (table : nmap (option protocol)) a := match a with
  | AInvoke (TImplementation g _) q _ => match nm_find g table with Some (Some p) => same_protocol p q | _ => false end
  | _ => true end.
Definition plan_fits table p := forallb (fun b => forallb (fun i => match i with PAbi acts => forallb (action_fits table) acts | PInst _ => true end) (pb_insts b)) (pl_blocks p).
Lemma action_fits_eq md a : action_fits (protocols md) a = action_agrees md a.
Proof.
  destruct a; try reflexivity. destruct t as [g s|g s]; [|reflexivity]. cbn [action_fits action_agrees]. unfold protocols. rewrite table_found. change (nm_find g nm_empty) with (@None (option protocol)).
  destruct (find_direct g md) as [[h|n]|]; cbn [option_map]; [now destruct (return_protocol _)|reflexivity|reflexivity].
Qed.
Lemma forallb_same {A} (f g : A -> bool) xs : (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intro E. induction xs as [|x xs IH]; [reflexivity|]. cbn. now rewrite E, IH. Qed.
Theorem plan_fits_eq md p : plan_fits (protocols md) p = plan_agrees md p.
Proof. apply forallb_same. intro b. apply forallb_same. intros [i|acts]; [reflexivity|]. apply forallb_same. apply action_fits_eq. Qed.

(** ## Planning once more, with one symbol table

    Some callers may have no plans at hand. They can still run the check of
    ResultCheck.v, but that definition builds the symbol table of the module
    inside the test of each function. An extracted program then builds the
    table once for every function. Here we build both tables once. *)
Definition results_agree_once md := let sy := module_symbols md in let table := protocols md in
  forallb (fun it => match it with
    | IFunc f => match lower_function sy f with Some p => plan_fits table p | None => false end
    | IOutside _ _ => false
    | _ => true end) md.
Theorem results_agree_once_eq md : results_agree_once md = results_agree md.
Proof. apply forallb_same. intros [f|n t|n lk al its|n lk t]; try reflexivity. destruct (lower_function _ f); [apply plan_fits_eq|reflexivity]. Qed.

(** ## Testing while emitting

    The emitter plans a function and prints it from that plan. We place the
    test between the two steps, so each function is planned once. This is also
    the path for a function that calls [setjmp]. A piece that fails the test
    gives nothing. *)
Definition agreeing_item sy table it (_ : unit) : option (list (list line)) := match it with
  | IFunc f => match lower_function sy f with
      | Some p => if plan_fits table p then option_map wrap_single_lines (function_code_allocated sy f p) else None
      | None => None end
  | _ => item_piece_allocated sy it tt end.
Definition agreeing_code md := let sy := module_symbols md in let table := protocols md in
  map (agreeing_item sy table) md ++ [thunks_piece_allocated sy md; EmitModule.end_piece].
Definition item_agrees md it := match it with
  | IFunc f => match lower_function (module_symbols md) f with Some p => plan_agrees md p | None => false end
  | IOutside _ _ => false
  | _ => true end.
Theorem agreeing_item_eq md it : agreeing_item (module_symbols md) (protocols md) it tt = if item_agrees md it then item_piece_allocated (module_symbols md) it tt else None.
Proof.
  destruct it as [f|n t|n lk al its|n lk t]; try reflexivity. cbn [agreeing_item item_agrees]. unfold item_piece_allocated. cbn [item_code_allocated].
  destruct (lower_function _ f) as [p|]; [|reflexivity]. rewrite plan_fits_eq. reflexivity.
Qed.
(** The whole module gives the ordinary output if it passes the check of
    ResultCheck.v. Otherwise it gives nothing. This speaks of all the pieces
    together. A driver that prints each piece at once may print several
    functions before it meets the one that fails. *)
Theorem agreeing_code_eq md : force_pieces (agreeing_code md) = if results_agree md then force_pieces (module_code_allocated md) else None.
Proof.
  unfold agreeing_code, module_code_allocated. cbv zeta. set (rest := [_; _]). change (results_agree md) with (forallb (item_agrees md) md).
  enough (H : forall its, force_pieces (map (agreeing_item (module_symbols md) (protocols md)) its ++ rest) =
    if forallb (item_agrees md) its then force_pieces (map (item_piece_allocated (module_symbols md)) its ++ rest) else None) by apply H.
  induction its as [|it its IH]; [reflexivity|]. unfold force_pieces in *. cbn [map app all_some forallb]. rewrite agreeing_item_eq, IH.
  destruct (item_agrees md it); [|reflexivity]. cbn [andb]. destruct (item_piece_allocated _ it tt); [|now destruct (forallb _ its)]. now destruct (forallb _ its).
Qed.

(** ## Plans kept by the certified checker

    The certified checker makes a list of items for every function, and each
    item holds the plan. We test the plan of the first item. The checker
    refuses a function that calls [setjmp], so it keeps no plan for one, and
    the test fails there. *)
Definition part_fits table (part : option (list SelectDriver.plan_item)) := match part with
  | Some (x::_) => plan_fits table (SelectDriver.lowered x)
  | Some [] => true
  | None => false end.
Definition parts_fit md (parts : list (option (list SelectDriver.plan_item))) := let table := protocols md in forallb (part_fits table) parts.
Definition present (part : option (list SelectDriver.plan_item)) := match part with Some _ => true | None => false end.
Definition no_outside (md : module) := forallb (fun it => match it with IOutside _ _ => false | _ => true end) md.
(** When the checker has items for every function, the test on its items
    answers as the check of ResultCheck.v does. The list of items says nothing
    about an outside item, which that check refuses, so we ask for it
    separately. *)
Theorem parts_fit_eq md : (parts_fit md (SelectDriver.pieces md) && no_outside md = results_agree md && forallb present (SelectDriver.pieces md))%bool.
Proof.
  unfold parts_fit, SelectDriver.pieces, no_outside. cbv zeta. change (results_agree md) with (forallb (item_agrees md) md). generalize 0%nat.
  enough (H : forall its n, (forallb (part_fits (protocols md)) (SelectDriver.numbered (fun i it => [SelectDriver.items_of (module_symbols md) i it]) n its) &&
    forallb (fun it => match it with IOutside _ _ => false | _ => true end) its = forallb (item_agrees md) its &&
    forallb present (SelectDriver.numbered (fun i it => [SelectDriver.items_of (module_symbols md) i it]) n its))%bool) by apply H.
  induction its as [|it its IH]; intro n; [reflexivity|]. cbn [SelectDriver.numbered app forallb]. specialize (IH (S n)).
  set (a := forallb (part_fits _) _) in *. set (b := forallb _ its) in *. set (c := forallb (item_agrees md) its) in *. set (d := forallb present _) in *.
  assert (One : (part_fits (protocols md) (SelectDriver.items_of (module_symbols md) n it) && match it with IOutside _ _ => false | _ => true end =
    item_agrees md it && present (SelectDriver.items_of (module_symbols md) n it))%bool).
  { destruct it as [f|m t|m lk al its'|m lk t]; try reflexivity. cbn [SelectDriver.items_of item_agrees].
    destruct (setjmp_func f); [now rewrite !andb_false_r|]. destruct (lower_function _ f) as [p|]; [|reflexivity]. destruct (Amd64StaticUsesLines.allocated_context _ f p) as [r|]; [|now rewrite !andb_false_r].
    cbn [part_fits SelectDriver.function_items SelectDriver.lowered present]. now rewrite plan_fits_eq. }
  destruct (part_fits _ _), (item_agrees md it), (present _), a, b, c, d; destruct it; cbn in *; congruence.
Qed.
