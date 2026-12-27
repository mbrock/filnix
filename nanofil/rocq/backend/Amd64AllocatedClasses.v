(** The validator checks the class of each definition. The
    register allocator assigns a number the first time it sees
    a name and records the class at that number. We show that
    every value definition has a number with its original class. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan FrameSlots Abi Regs Amd64AllocatedState
  Amd64AllocatedDefs Amd64AllocatedChoice.
Import ListNotations.
Local Open Scope list_scope.

(** ## Numbering the definitions

    The allocator processes the parameters, the phis and then
    the instructions of each block. We express these traversals
    as one pass over the list of original definitions. *)

Local Definition record st (d : name * class) := record_temp_def st (fst d) (snd d).

Local Lemma number_definitions ps bs st :
  number_func_blocks bs (number_params ps st) =
  fold_left record (original_temps ps bs) st.
Proof.
  assert (Params : forall args state,
    number_params args state = fold_left record (map (fun p => (snd p,fst p)) args) state).
  { induction args as [|[k d] args IH]; intro state; [reflexivity|apply IH]. }
  assert (Phis : forall ph state,
    number_phis ph state = fold_left record (map phi_dest ph) state).
  { induction ph as [|[d k vals] ph IH]; intro state; [reflexivity|apply IH]. }
  assert (Defs : forall ds state, number_inst_defs ds state = fold_left record ds state).
  { induction ds as [|[d k] ds IH]; intro state; [reflexivity|apply IH]. }
  assert (Insts : forall ins state,
    number_block_insts ins state = fold_left record (flat_map Validate.inst_temp_defs ins) state).
  { induction ins as [|i ins IH]; intro state; [reflexivity|].
    cbn [number_block_insts flat_map]. now rewrite fold_left_app, IH, Defs. }
  unfold original_temps. rewrite fold_left_app, Params.
  generalize (fold_left record (map (fun p => (snd p,fst p)) ps) st).
  induction bs as [|b bs IH]; intro state; [reflexivity|].
  cbn [number_func_blocks flat_map]. now rewrite IH, Insts, Phis, !fold_left_app.
Qed.

Local Lemma assigned defs tm cm ns count n :
  (forall i, (i < count)%nat -> exists k, zmap_find_nat i cm = Some k) ->
  (In n (map fst defs) \/ exists i, nm_find n tm = Some i) ->
  let '(tm',cm',_,count') := fold_left record defs (tm,cm,ns,count) in
  (forall i, (i < count')%nat -> exists k, zmap_find_nat i cm' = Some k) /\
  exists i, nm_find n tm' = Some i.
Proof.
  revert tm cm ns count. induction defs as [|[d k] defs IH]; intros tm cm ns count Types Seen.
  - destruct Seen as [[]|Here]. now split.
  - cbn [fold_left map fst snd record record_temp_def] in *.
    destruct (nm_mem d tm) eqn:Used.
    + apply IH; [exact Types|]. destruct Seen as [[<-|Rest]|Old]; auto.
      unfold nm_mem in Used. destruct (nm_find d tm); [eauto|discriminate].
    + apply IH.
      * intros i Range. unfold zmap_find_nat, zmap_add_nat.
        destruct (Nat.eq_dec i count) as [->|Other].
        -- exists k. now apply ZF.add_eq_o.
        -- rewrite ZF.add_neq_o by lia. apply Types. lia.
      * destruct Seen as [[<-|Rest]|[i Old]].
        -- right. exists count. now rewrite nm_find_add, term_eqb_refl.
        -- now left.
        -- right. rewrite nm_find_add. destruct (name_eqb n d); eauto.
Qed.

Lemma numbered_definition f n k :
  In (n,k) (original_temps (body_params f) (fn_blocks f)) ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists i c, nm_find n tm = Some i /\ nth_error (rev' ns) i = Some n /\
    zmap_find_nat i cm = Some c /\ In (n,c) (original_temps (body_params f) (fn_blocks f)).
Proof.
  intro Def. pose proof (function_numbered f) as Numbered.
  pose proof (Amd64AllocatedDefs.classified_function f) as Classes.
  assert (Empty : forall i, (i < O)%nat ->
    exists k, zmap_find_nat i (ZMap.empty class) = Some k).
  { intros i Bound. lia. }
  pose proof (assigned _ nm_empty _ [] O n Empty (or_introl (in_map fst _ _ Def))) as Names.
  rewrite <- number_definitions in Names.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [Length [_ [Lookup _]]].
  destruct Names as [Types [i Name]]. pose proof (proj2 (Lookup i n) Name) as At.
  assert (Range : (i < count)%nat).
  { assert (InRange : nth_error (rev' ns) i <> None) by (rewrite At; discriminate).
    apply nth_error_Some in InRange. unfold rev' in InRange.
    now rewrite <- rev_alt, length_rev, Length in InRange. }
  destruct (Types i Range) as [c Class].
  destruct Classes as [_ Table]. destruct (Table i c Class) as [_ [m [Index Here]]].
  exists i,c. split; [exact Name|]. split; [exact At|]. split; [exact Class|].
  unfold rev' in At. rewrite <- rev_alt, Index in At. now injection At as <-.
Qed.

(** ## The validator's class check

    Every definition of the same name must agree with the first
    class recorded for that name. A variadic function has one
    extra parameter for the argument packet. The validator
    reserves its name, so it cannot change the class of any
    parameter or result in the source function. *)

Local Lemma classes_ok md f :
  Validate.valid md = Some true -> In (IFunc f) md ->
  Validate.temp_classes_ok (Validate.temp_defs f) = true.
Proof.
  unfold Validate.valid. intros Valid Fn.
  destruct (existsb _ md); [discriminate|]. injection Valid as Valid.
  unfold Validate.valid_items in Valid. apply andb_true_iff in Valid as [_ Items].
  apply forallb_forall with (x := IFunc f) in Items; [|exact Fn].
  change (Validate.valid_func md f = true) in Items.
  unfold Validate.valid_func in Items. destruct (fn_blocks f) as [|entry bs]; [discriminate|].
  destruct (block_intervals (entry :: bs)); [|discriminate].
  repeat rewrite andb_true_iff in Items. tauto.
Qed.

(** Only the backend and interpreter can introduce their internal
    names. This applies to every source of [[temporary]] definitions,
    including [[phi]] results and formal parameters. *)
Lemma validated_name md f n k :
  Validate.valid md = Some true -> In (IFunc f) md ->
  In (n,k) (Validate.temp_defs f) -> Validate.allowed_temp n = true.
Proof.
  intros Valid Fn Def. pose proof (classes_ok _ _ Valid Fn) as All.
  unfold Validate.temp_classes_ok in All. rewrite forallb_forall in All.
  specialize (All _ Def). apply andb_true_iff in All. exact (proj1 All).
Qed.

Local Lemma unique_class defs n k c :
  Validate.temp_classes_ok defs = true ->
  In (n,k) defs -> In (n,c) defs -> c = k.
Proof.
  unfold Validate.temp_classes_ok. intro All. rewrite forallb_forall in All.
  intros K C. specialize (All _ K) as First. specialize (All _ C) as Second.
  apply andb_true_iff in First as [_ First], Second as [_ Second].
  cbn [fst snd] in First, Second. destruct (nm_find _ _) as [found|]; [|discriminate].
  destruct found,k,c; try discriminate; reflexivity.
Qed.

Local Lemma original_classes f n c :
  In (n,c) (original_temps (body_params f) (fn_blocks f)) <->
  In (n,c) (Validate.temp_defs f) \/
  (variadic_func f = true /\ n = va_snapshot /\ c = P).
Proof.
  unfold body_params, Validate.temp_defs, original_temps, phi_dest.
  destruct (variadic_func f).
  - rewrite map_app, !in_app_iff. cbn [map In fst snd].
    split.
    + intros [[Param|[Eq|[]]]|Body]; [left; now left| |left; now right].
      injection Eq as <- <-. right. auto.
    + intros [[Param|Body]|[_ [-> ->]]]; [left; now left|now right|left; right; now left].
  - split; [intro Here; now left|intros [Here|[Eq _]]; [exact Here|discriminate]].
Qed.

(** The allocator gives every value definition a number and
    records the source class at that number. *)
Theorem validated_value_index md f n k :
  Validate.valid md = Some true -> In (IFunc f) md ->
  In (n,k) (Validate.temp_defs f) -> Validate.proof_class k = false ->
  let '(tm,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists i, nm_find n tm = Some i /\ nth_error (rev' ns) i = Some n /\
    value_index cm i /\ zmap_find_nat i cm = Some k.
Proof.
  intros Valid Fn Def Value.
  pose proof (numbered_definition f n k (proj2 (original_classes f n k) (or_introl Def)))
    as Number.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as [i [c [Lookup [At [Class Here]]]]].
  exists i. split; [exact Lookup|]. split; [exact At|].
  apply original_classes in Here as [Source|[_ [-> _]]].
  - pose proof (unique_class _ _ _ _ (classes_ok _ _ Valid Fn) Def Source) as Same.
    subst c. split; [exists k; auto|exact Class].
  - pose proof (validated_name _ _ _ _ Valid Fn Def). discriminate.
Qed.

(** The destination of a raw load is one such definition. The
    proof temporary read by the load needs no corresponding
    machine word. *)
Corollary validated_let_index md f b n k op args :
  Validate.valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In (Let n k op args) (b_insts b) ->
  Validate.proof_class k = false ->
  let '(_,cm,ns,_) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  exists i, nth_error (rev' ns) i = Some n /\ value_index cm i.
Proof.
  intros Valid Fn Block Inst Value.
  assert (Def : In (n,k) (Validate.temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
    apply in_or_app. right. apply in_flat_map. exists (Let n k op args).
    split; [exact Inst|now left]. }
  pose proof (validated_value_index _ _ _ _ Valid Fn Def Value) as Number.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as [i [_ [At [Class _]]]]. exists i. auto.
Qed.
