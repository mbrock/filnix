(** A large function can define thousands of [[temporary|temporaries]].
    The [[validator]] checks the class of every operand and counts
    definitions to find the names that can justify later accesses.
    Repeated searches through the list of definitions can dominate
    the time spent compiling a function.

    This module builds a [[name-map|name map]] for each task. It proves
    that the faster validator gives the same answer as the simpler
    specification in [Validate](Validate.v).
    Existing safety proofs continue to use the original specification,
    while the [[extraction|extracted]] program runs the faster validator.

    Speeding up validation must not accidentally accept bad programs,
    reject good ones, or change which modules the model cannot judge.
    The final theorem [valid_fast_eq] proves that every module receives
    exactly the original answer, covering all three possible verdicts. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate IndexedEvidence.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

(** ## Counting definitions

    A temporary can serve as an unambiguous proof source only when its
    name has exactly one definition in the function.
    The following functions count definitions by name and filter the
    original list, retaining both its entries and their order. *)

(** The original duplicate test counts definitions of one name through
    [def_count], which filters the complete definition list before taking its length. *)
Definition def_count (n : name) (ds : list (name * def)) : nat :=
  length (filter (fun d' => name_eqb n (fst d')) ds).

(** Counting every name in one traversal produces [def_counts], whose
    map entries record positive counts while absent names have no entry. *)
Definition def_counts (ds : list (name * def)) : nmap nat :=
  fold_left (fun m d => nm_add (fst d)
                               (match nm_find (fst d) m with Some c => S c | None => 1%nat end)
                               m) ds nm_empty.

(** Selecting definitions whose recorded count is one gives
    [single_definitions_fast], preserving the same entries and order as the original single-definition computation. *)
Definition single_definitions_fast (f : func) : list (name * def) :=
  let ds := all_defs f in
  let counts := def_counts ds in
  filter (fun d => match nm_find (fst d) counts with
                   | Some c => (c =? 1)%nat
                   | None => false
                   end) ds.

(** Extending an existing count map adds each name's new occurrences
    to its previous count, as [def_counts_fold] proves for the counting traversal.
    A previously absent name remains absent when the new list contains
    no definition of that name, rather than acquiring a zero entry. *)
Lemma def_counts_fold : forall n ds m,
  nm_find n (fold_left (fun m d => nm_add (fst d)
                                          (match nm_find (fst d) m with
                                           | Some c => S c
                                           | None => 1%nat
                                           end) m) ds m)
  = match nm_find n m with
    | Some c => Some (c + def_count n ds)%nat
    | None => if (def_count n ds =? 0)%nat then None else Some (def_count n ds)
    end.
Proof.
  intros n ds. induction ds as [|d ds IH]; intros m.
  - simpl. destruct (nm_find n m); [rewrite Nat.add_0_r|]; reflexivity.
  - cbn [fold_left]. rewrite IH, nm_find_add. unfold def_count. cbn [filter].
    destruct (name_eqb n (fst d)) eqn:E.
    + apply term_eqb_eq in E. subst n. cbn [length].
      destruct (nm_find (fst d) m); simpl; f_equal; lia.
    + reflexivity.
Qed.

(** Looking up a defined name returns its exact occurrence count,
    while [def_counts_find] shows that a name with no definitions has no map entry. *)
Lemma def_counts_find : forall n ds,
  nm_find n (def_counts ds)
  = if (def_count n ds =? 0)%nat then None else Some (def_count n ds).
Proof.
  intros n ds. unfold def_counts. rewrite def_counts_fold, nm_find_empty. reflexivity.
Qed.

(** Replacing repeated counting scans with map lookups leaves the whole
    selected definition list unchanged, as [single_definitions_fast_eq] proves for every function. *)
Theorem single_definitions_fast_eq : forall f,
  single_definitions_fast f = single_definitions f.
Proof.
  intros f. unfold single_definitions_fast, single_definitions.
  apply filter_ext. intros d. rewrite def_counts_find. fold (def_count (fst d) (all_defs f)).
  destruct (def_count (fst d) (all_defs f)) as [|c]; reflexivity.
Qed.

(** ## Checking operand classes

    Each use of a [[temporary]] asks for the [[class]] of its first
    definition. We build one index for the function and use it to check
    both definitions and operands. The rules for instructions, jumps and
    [[phi]] nodes come from [Validate](Validate.v). *)

(** The table in [temp_classes_ok] keeps its existing entries. For
    any other name it records the first definition from the list. *)
Local Lemma first_class_lookup ds m n :
  nm_find n (fold_left (fun m d => if nm_mem (fst d) m then m else nm_add (fst d) (snd d) m)
                       (ds : list (name * class)) m)
  = match nm_find n m with Some k => Some k | None => lookup n ds end.
Proof.
  revert m. induction ds as [|[d k] ds IH]; intros m.
  - cbn. destruct (nm_find n m); reflexivity.
  - cbn [fold_left fst snd lookup]. rewrite IH. unfold nm_mem.
    destruct (nm_find d m) eqn:D; [|rewrite nm_find_add];
      destruct (name_eqb n d) eqn:E; try reflexivity;
      apply term_eqb_eq in E; subst n; now rewrite D.
Qed.

(** The indexed pass also checks the name of each definition.
    It uses the same table for the class test and operand checks. *)
Definition classes_match (classes : nmap class) (defs : list (name * class)) : bool :=
  forallb (fun d => allowed_temp (fst d) &&
                    match nm_find (fst d) classes with
                    | Some k => class_eqb k (snd d)
                    | None => false
                    end) defs.

(** The validator checks all members of a list with the same verdict
    when the two tests agree on each member. *)
Local Lemma forallb_pointwise {T : Type} (p q : T -> bool) xs :
  (forall x, p x = q x) -> forallb p xs = forallb q xs.
Proof.
  intros H. induction xs as [|x xs IH]; cbn [forallb]; [reflexivity|now rewrite H, IH].
Qed.

(** Sharing the index with the operand checks preserves the verdict
    even if two definitions of the same name disagree. *)
Local Lemma classes_match_eq defs :
  classes_match (index_first defs) defs = temp_classes_ok defs.
Proof.
  unfold classes_match, temp_classes_ok. apply forallb_pointwise. intros [n k].
  now rewrite index_first_eq, first_class_lookup, nm_find_empty.
Qed.

(** A block uses the index for ordinary operands and for the stricter
    check on inputs to fixed registers. *)
Definition valid_block_fast (md : module) (f : func) (classes : nmap class) (b : block) : bool :=
  let find_class := fun n => nm_find n classes in
  let use := valid_use_by find_class in
  let fixed := valid_fixed_by find_class use in
  let preds := preds_of (fn_blocks f) (b_label b) in
  forallb (valid_phi_by use preds) (b_phis b)
  && forallb (valid_inst_by md use fixed) (b_insts b)
  && valid_jump_by f use (b_jump b)
  && (match b_phis b, preds with _ :: _, [] => false | _, _ => true end).

(** Only temporary operands consult the index. *)
Local Lemma use_index_eq ds k v :
  valid_use_by (fun n => nm_find n (index_first ds)) k v = valid_use ds k v.
Proof.
  destruct v; [unfold valid_use_by, valid_use; now rewrite index_first_eq|reflexivity|reflexivity].
Qed.

(** A fixed register requires the exact input class even when a wider
    temporary would otherwise be an acceptable operand. *)
Local Lemma fixed_index_eq ds m ins outs :
  let find_class := fun n => nm_find n (index_first ds) in
  valid_fixed_by find_class (valid_use_by find_class) m ins outs = valid_fixed ds m ins outs.
Proof.
  cbn beta zeta. unfold valid_fixed_by, valid_fixed. destruct (fixed_regs m).
  f_equal. apply forallb_pointwise. intros [r v]. cbn [snd]. rewrite use_index_eq.
  destruct v; [now rewrite index_first_eq|reflexivity|reflexivity].
Qed.

(** Every instruction performs the same operand checks after indexing.
    Calls and arithmetic operations check their argument lists element by element. *)
Local Lemma inst_index_eq md ds i :
  let find_class := fun n => nm_find n (index_first ds) in
  let use := valid_use_by find_class in
  valid_inst_by md use (valid_fixed_by find_class use) i = valid_inst md ds i.
Proof.
  cbn beta zeta.
  destruct i as [d k o vs|d o args lw|w off v a|off v a eff|r cl args|r cl args| | |q| |];
    cbn [valid_inst_by valid_inst]; try reflexivity.
  - assert (H : forall ks,
        forallb (fun kv => valid_use_by (fun n => nm_find n (index_first ds)) (fst kv) (snd kv)) (combine ks vs) =
        forallb (fun kv => valid_use ds (fst kv) (snd kv)) (combine ks vs)).
    { intro ks. apply forallb_pointwise. intros [c v]. apply use_index_eq. }
    destruct (op_arg_classes o k); rewrite ?H; reflexivity.
  - f_equal.
    + f_equal. apply forallb_pointwise. intros []; apply use_index_eq.
    + destruct lw; [reflexivity|apply use_index_eq].
  - destruct (width_value_ok w); now rewrite ?use_index_eq.
  - now rewrite !use_index_eq.
  - destruct cl; rewrite ?use_index_eq; try reflexivity;
      f_equal; apply forallb_pointwise; intro; apply use_index_eq.
  - rewrite use_index_eq. f_equal. apply forallb_pointwise. intro. apply use_index_eq.
  - apply use_index_eq.
  - apply fixed_index_eq.
Qed.

(** The index also preserves the checks on values entering a block
    through its phi nodes and leaving it through its jump. *)
Local Lemma valid_block_fast_eq md f ds b :
  valid_block_fast md f (index_first ds) b = valid_block md f ds b.
Proof.
  unfold valid_block_fast, valid_block. f_equal. f_equal.
  - f_equal.
    + apply forallb_pointwise. intros [d k pairs]. cbn [valid_phi_by valid_phi].
      f_equal. apply forallb_pointwise. intro. apply use_index_eq.
    + apply forallb_pointwise. intro. apply inst_index_eq.
  - destruct (b_jump b); cbn [valid_jump_by valid_jump]; rewrite ?use_index_eq; try reflexivity;
      destruct (fn_ret f); rewrite ?use_index_eq; try reflexivity.
    f_equal. apply forallb_pointwise. intro. apply use_index_eq.
Qed.

(** The function checks every block against the same class index. *)
Local Lemma valid_blocks_fast_eq md f ds bs :
  forallb (valid_block_fast md f (index_first ds)) bs = forallb (valid_block md f ds) bs.
Proof. apply forallb_pointwise. intro. apply valid_block_fast_eq. Qed.

(** ## Checking functions and modules

    Each function needs its own table of operand classes and sources
    of memory proofs. We use both tables while checking the function
    and leave the checks on data and aliases unchanged. *)

(** A second return from setjmp can invalidate earlier checks.
    The validator leaves the four evidence tables empty in that case.
    Otherwise it builds a single index for renewal sources and getters. *)
Definition stage_sources_fast (md : module) (f : func) (doms : nmap (Z * Z)) : src :=
  if setjmp_func f then mkSrc [] [] [] [] else
  let once := single_definitions_fast f in
  let index := index_first once in
  collect_sources once (fun n => nm_mem n index) md f doms.

(** Checking a function's proof evidence uses [stage_func_fast], which
    combines the faster source collection with unchanged limit-use and cycle-poll checks. *)
Definition stage_func_fast (md : module) (f : func) (doms : nmap (Z * Z)) : bool :=
  evidence_pass (stage_sources_fast md f doms) f && limit_reads f && polls_every_cycle f.

(** A valid function must still use correctly typed values, place
    definitions before their uses, and justify memory accesses with suitable checks.
    The function [valid_func_fast] builds one class index for all
    blocks, including blocks that have no reusable proof sources. *)
Definition valid_func_fast (md : module) (f : func) : bool :=
  let bs := fn_blocks f in
  let defs := temp_defs f in
  let classes := index_first defs in
  match bs, block_intervals bs with
  | [], _ | _, None => false
  | entry :: _, Some doms =>
      fresh_temps nm_empty (map fst defs)
      && match fn_linkage f with TAtom ("export" | "local" | "weak") => true | _ => false end
      && match fn_ret f with
         | RTuple ks =>
             (length ks =? 2)%nat
             && forallb (fun k => existsb (class_eqb k) [L; P; Single; Double]) ks
         | RClass k => any_class k
         | RVoid | RData => true
         end
      && negb (extended_crosses f)
      && no_dups (map b_label bs)
      && classes_match classes defs
      && negb (existsb (fun b => mem (b_label entry) (succ_labels (b_jump b))) bs)
      && proof_class_defs f
      && definitions_dominate f doms
      && valid_locals f
      && forallb (valid_block_fast md f classes) bs
      && (negb (module_checked md) || stage_func_fast md f doms)
  end.

(** A module's items pass [valid_items_fast] under the original name,
    data, and alias checks, while functions use the faster validator. *)
Definition valid_items_fast (md : module) : bool :=
  unique_names md &&
  forallb (fun it => match it with
                     | IFunc f => valid_func_fast md f
                     | IData n lk al its => valid_data md n lk al its
                     | IAlias n lk t => valid_alias md n lk t
                     | IOutside _ _ => true
                     end) md.

(** The extracted program calls [valid_fast], which declines unsupported
    modules and otherwise returns the result of checking every supported module item. *)
Definition valid_fast (md : module) : option bool :=
  if existsb (fun it => match it with IOutside _ _ => true | _ => false end) md then None
  else Some (valid_items_fast md).

(** ## Preserving validator verdicts

    A faster implementation must preserve rejection and unsupported
    answers too, not merely accept the programs that previously passed.
    The following equalities connect each copied stage to its original,
    ending with equality of the complete validator functions. *)

Lemma stage_sources_fast_eq : forall md f doms,
  stage_sources_fast md f doms = stage_sources md f doms.
Proof.
  intros md f doms. unfold stage_sources_fast, stage_sources.
  destruct (setjmp_func f); [reflexivity|].
  rewrite single_definitions_fast_eq. apply collect_sources_eq.
  intros n. unfold nm_mem, once_has. now rewrite index_first_eq.
Qed.

Lemma stage_func_fast_eq : forall md f doms,
  stage_func_fast md f doms = stage_func md f doms.
Proof.
  intros md f doms. unfold stage_func_fast, stage_func.
  rewrite stage_sources_fast_eq. reflexivity.
Qed.

(** The two validators agree on each function because the class checks
    and the evidence pass agree separately. *)
Theorem valid_func_fast_eq : forall md f, valid_func_fast md f = valid_func md f.
Proof.
  intros md f. unfold valid_func_fast, valid_func.
  destruct (fn_blocks f) as [|entry bs]; [reflexivity|].
  destruct (block_intervals (entry :: bs)) as [doms|]; [|reflexivity].
  rewrite classes_match_eq, valid_blocks_fast_eq, stage_func_fast_eq. reflexivity.
Qed.

Lemma valid_items_fast_eq : forall md, valid_items_fast md = valid_items md.
Proof.
  intros md. unfold valid_items_fast, valid_items. f_equal.
  assert (H : forall its,
    forallb (fun it => match it with
                       | IFunc f => valid_func_fast md f
                       | IData n lk al its => valid_data md n lk al its
                       | IAlias n lk t => valid_alias md n lk t
                       | IOutside _ _ => true
                       end) its
    = forallb (fun it => match it with
                         | IFunc f => valid_func md f
                         | IData n lk al its => valid_data md n lk al its
                         | IAlias n lk t => valid_alias md n lk t
                         | IOutside _ _ => true
                         end) its).
  { induction its as [|it its IH]; [reflexivity|]. cbn [forallb]. rewrite IH.
    destruct it; try rewrite valid_func_fast_eq; reflexivity. }
  apply H.
Qed.

(** Every module receives exactly the original verdict, including an
    unsupported answer, as [valid_fast_eq] proves by equating the complete validator functions. *)
Theorem valid_fast_eq : forall md, valid_fast md = valid md.
Proof.
  intros md. unfold valid_fast, valid. rewrite valid_items_fast_eq. reflexivity.
Qed.
