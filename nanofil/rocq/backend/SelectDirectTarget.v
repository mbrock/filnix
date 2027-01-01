(** A direct call can name an implementation in this file or a
    [[thunk]] that asks the linker for a function. We separate the
    compiler's choice of label from the checks on arguments, results
    and the lifetime of the caller's objects. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Memory Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64AuditCompiler ImageEnvironment.
From Backend Require ResultRow ResultCheck SelectCallee SelectPollStep Amd64ByteOpenLookup
  SelectObligations SelectExternal SelectGetterSymbols SelectStubGetter EmitData ImageRows ImageCalls Encode.
Import ListNotations.
Local Open Scope string_scope.

(** The caller uses its own allocation context to choose the private
    entry. The allocator installs the same symbol table in every
    context it builds for the module. *)
Local Lemma symbols sy f pl rc : allocated_context sy f pl = Some rc -> rc_sy rc = sy.
Proof.
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (function_registers _ _ _ _ _); [|discriminate]. now injection 1 as <-.
Qed.

(** A local function has a private entry only for register returns.
    The scalar call rule must still rule out a local callee that
    returns through a buffer. *)
Theorem implementation md os f p caller n sig name tag :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  allocated_context (module_symbols md) f p = Some caller ->
  direct_target (module_symbols md) n sig = Some (TImplementation name tag) ->
  exists g pl rc, In (IFunc g) md /\ fn_name g = n /\ name = n /\
    find_direct n md = Some (Semantics.Defined g) /\ variadic_func g = false /\
    lower_function (module_symbols md) g = Some pl /\ allocated_context (module_symbols md) g pl = Some rc /\
    pl_sig pl = tag /\ (setjmp_func g = false ->
      let private := private_callee caller name in
      let target := if private then private_label (name_text name) else impl_symbol tag (name_text name) in
      String.eqb (SelectCallee.body_label g pl rc) target =
        match pl_return pl with Registers => true | Buffer _ => negb private end).
Proof.
  intros V Built C T. destruct (ResultCheck.fast_symbol _ _ _ _ _ V T) as (g & G & <- & Direct).
  destruct (In_nth_error _ _ G) as [i At].
  destruct (SelectObligations.function_at Built _ _ At) as (pl & rc & code & Low & Alloc & _).
  pose proof (ResultRow.own_symbol _ _ V G) as Own. unfold direct_target in T. rewrite Own in T.
  cbn [ResultRow.entry_of fe_variadic fe_sig] in T. destruct (variadic_func g) eqn:Fixed; [discriminate|].
  destruct (_ && _)%bool in T; [|discriminate]. destruct (Abi.signature _ _) eqn:Sig; [|discriminate].
  injection T as <- <-.
  assert (Fields : pl_sig pl = z /\ pl_linkage pl = fn_linkage g).
  { unfold lower_function in Low. rewrite Sig in Low.
    repeat match type of Low with (match ?x with _ => _ end) = _ => destruct x; [|discriminate] end.
    injection Low as <-. now split. }
  destruct Fields as [Tag Link]. exists g,pl,rc. repeat split; try assumption.
  intro Plain. unfold private_callee,SelectCallee.body_label,has_private_entry,entry_plan,share_param_lowers.
  rewrite (symbols _ _ _ _ C),Own,(SelectPollStep.context_name _ _ _ _ Low Alloc).
  cbn [ResultRow.entry_of fe_linkage fe_setjmp]. rewrite Plain,andb_true_r,Tag.
  destruct (shared_flights g); cbn [pl_linkage pl_return]; rewrite Link;
    destruct (is_atom _ _), (pl_return pl); cbn [andb negb]; now rewrite ?String.eqb_refl.
Qed.

(** The alias validator tests calls in the first definition of each
    function. Direct lookup picks that same definition. *)
Local Lemma first md f : find_direct (fn_name f) md = Some (Semantics.Defined f) ->
  forall seen, Validate.mem (fn_name f) seen = false -> In (IFunc f) (first_funcs seen md).
Proof.
  induction md as [|it md IH]; [discriminate|]. intros D seen Fresh.
  destruct it as [g|n t| |]; cbn [find_direct] in D; cbn [first_funcs]; try now apply IH.
  - destruct (name_eqb (fn_name g) (fn_name f)) eqn:E in D.
    + injection D as ->. rewrite Fresh. now left.
    + destruct (Validate.mem (fn_name g) seen); [now apply IH|]. right. apply IH; [exact D|].
      change (name_eqb (fn_name f) (fn_name g) || Validate.mem (fn_name f) seen = false).
      rewrite Fresh,orb_false_r. destruct (name_eqb (fn_name f) (fn_name g)) eqn:N; [|reflexivity].
      apply term_eqb_eq in N. rewrite N in E. now rewrite term_eqb_refl in E.
  - destruct (name_eqb n (fn_name f)) eqn:E in D; [discriminate|].
    destruct (Validate.mem n seen); [now apply IH|]. right. apply IH; [exact D|].
    change (name_eqb (fn_name f) n || Validate.mem (fn_name f) seen = false).
    rewrite Fresh,orb_false_r. destruct (name_eqb (fn_name f) n) eqn:N; [|reflexivity].
    apply term_eqb_eq in N. rewrite N in E. now rewrite term_eqb_refl in E.
Qed.

Local Lemma unbound md f b d n args : valid md = Some true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In (Call d (Global n) args) (b_insts b) ->
  find_fn (mkGenv md [] free_res) n = None -> find_direct n md = None /\ find_alias n md = None.
Proof.
  intros V F B CallAt. unfold find_fn. cbn [ge_module]. destruct (find_direct n md) eqn:D; [discriminate|].
  destruct (find_alias n md) as [t|] eqn:A; [|now split]. intro No.
  assert (Alias : exists lk, In (IAlias n lk t) md).
  { clear -A. induction md as [|it md IH]; [discriminate|]. destruct it as [| | |x lk y]; cbn [find_alias] in A.
    4: { destruct (name_eqb x n) eqn:E.
      - apply term_eqb_eq in E. subst x. injection A as ->. exists lk. now left.
      - destruct (IH A) as [l I]. exists l. now right. }
    all: destruct (IH A) as [l I]; exists l; now right. }
  destruct Alias as [lk I]. pose proof (Amd64ByteOpenLookup.valid_member_direct _ _ V F) as Here.
  pose proof (proj2 (SelectGetterSymbols.lookup md t V)) as Target. rewrite No in Target.
  unfold valid,valid_items in V. destruct (existsb _ _) in V; [discriminate|]. injection V as V.
  apply andb_true_iff in V as [_ V]. apply forallb_forall with (x:=IAlias n lk t) in V; [|exact I].
  change (valid_alias md n lk t = true) in V. unfold valid_alias in V.
  apply andb_true_iff in V as [_ V]. rewrite Target,orb_false_l in V.
  destruct (first_data_linkage _ _) as [[]|] in V; try discriminate.
  all: apply negb_true_iff in V; apply Bool.not_true_iff_false in V; exfalso; apply V;
    apply existsb_exists; exists (IFunc f); split; [exact (first _ _ Here [] eq_refl)|];
    cbn [item_name calls_global]; destruct (name_eqb (fn_name f) n) eqn:Eq;
    [apply term_eqb_eq in Eq; congruence|]; apply existsb_exists; exists b; split; [exact B|];
    apply existsb_exists; exists (Call d (Global n) args); split; [exact CallAt|apply term_eqb_refl].
Qed.

(** An accepted image has no unresolved weak data declarations.
    An external variadic declaration does not define an object. *)
Local Lemma strong md i rs : forallb (item_ok md i rs) md = true ->
  forall n, nm_mem n (sy_weak (module_symbols md)) = false.
Proof.
  intros Items n. unfold module_symbols.
  match goal with |- context [fold_left ?step md _] =>
    enough (Keep : forall xs sy, forallb (item_ok md i rs) xs = true ->
      nm_mem n (sy_weak (fold_left step xs sy)) = nm_mem n (sy_weak sy)) by now rewrite Keep
  end.
  induction xs as [|it xs IH]; intros sy Ok; [reflexivity|]. apply andb_true_iff in Ok as [One More].
  cbn [fold_left]. rewrite IH by exact More. destruct it as [f|x t|x lk a ds|]; try reflexivity.
  - now destruct (nm_mem (fn_name f) (sy_funcs sy)).
  - destruct (outside_entry t); [now destruct (nm_mem x (sy_funcs sy))|reflexivity].
  - destruct lk,ds; try discriminate; try reflexivity; now destruct (nm_mem x (sy_data sy)).
Qed.

(** A reader cannot own the function it imports. A data definition
    with the same name would need a second visible row. The table
    forbids both cases. Atomic names then rule out a different local
    definition that prints the same getter label. *)
Theorem imported T H i md ge rt os f b d s args r :
  candidate T H i md = Some (ge,rt) -> valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> SelectExternal.atomic_definitions md ->
  In (IFunc f) md -> In b (fn_blocks f) -> In (Call d (Global (TAtom s)) args) (b_insts b) ->
  named (functions T) (TAtom s) = Some r -> reads i r = true ->
  SelectStubGetter.external md (output_lines os) RefStrong (TAtom s) = true.
Proof.
  intros Accepted V Built Atoms F B CallAt Named Read.
  unfold candidate in Accepted. destruct (_ && _)%bool eqn:E in Accepted; [|discriminate].
  rewrite !andb_true_iff in E. destruct E as [[[[[[_ Unique] _] _] Fits] Items] Owners].
  destruct (ImageRows.named_spec _ _ _ Named) as (_ & R & Key).
  pose proof (proj1 (forallb_forall _ _) Owners r R) as Owner.
  apply filter_In in R as [R Kind].
  assert (Visible : In r (rows T i)).
  { apply filter_In. split; [exact R|]. unfold visible. now rewrite Read,orb_true_r. }
  pose proof (proj1 (forallb_forall _ _) Fits r Visible) as Fit.
  unfold fits in Fit. apply andb_true_iff in Fit as [No _]. rewrite Read,andb_true_r in No.
  unfold local_owner in Owner. rewrite Key in Owner.
  destruct (find_fn _ _) eqn:Lookup in Owner; [now rewrite Owner in No|].
  destruct (unbound _ _ _ _ _ _ V F B CallAt Lookup) as [Direct Alias].
  assert (Data : forall lk a ds, In (IData (TAtom s) lk a ds) md -> lk = LExternVariadic).
  { intros lk a ds M. pose proof (proj1 (forallb_forall _ _) Items _ M) as D. cbn [item_ok] in D.
    destruct (EmitData.linkage_flags lk) as [[tag flags]|]; [|destruct lk,ds; discriminate || reflexivity].
    destruct (named (rows T i) (TAtom s)) as [other|] eqn:N; [|discriminate].
    destruct (ImageRows.named_spec _ _ _ N) as (_ & Other & K).
    assert (Same : In other [r]).
    { rewrite <- (ImageRows.single (fun x => name_text (key x)) _ _ Unique Visible).
      apply filter_In. split; [exact Other|]. now rewrite K,Key,String.eqb_refl. }
    destruct Same as [<-|[]]. rewrite !andb_true_iff in D. now rewrite (proj1 (proj1 (proj1 D))) in No. }
  assert (Absent : data_named md (TAtom s) = false).
  { clear -Data. unfold data_named. induction md as [|it md IH]; [reflexivity|].
    specialize (IH (fun l a ds M => Data l a ds (or_intror M))).
    destruct it as [| |x lk a ds|]; try exact IH. destruct (name_eqb x (TAtom s)) eqn:N.
    - apply term_eqb_eq in N. subst x. rewrite (Data lk a ds (or_introl eq_refl)). exact IH.
    - destruct lk; cbn [first_data_linkage]; now rewrite ?N. }
  pose proof (SelectExternal.atom_import _ _ _ Built Atoms Direct Alias Absent) as Outside.
  destruct (SelectGetterSymbols.lookup md (TAtom s) V) as [P DirectName].
  rewrite DirectName,Direct,Absent in P. unfold SelectGetterSymbols.present in P.
  unfold SelectStubGetter.external,getter_target. rewrite Direct,Alias,P,(strong _ _ _ Items).
  change (name_text (TAtom s)) with s. rewrite Outside. cbn [orb andb]. unfold name_eqb at 1. rewrite term_eqb_refl.
  cbn [andb negb]. apply negb_true_iff,Bool.not_true_iff_false. rewrite existsb_exists.
  intros ([| |x lk a ds|] & M & Hit); try discriminate.
  destruct lk; try discriminate; apply term_eqb_eq in Hit; subst x; specialize (Data _ _ _ M); discriminate.
Qed.

(** The import scan asks whether any file reads the row. Here the
    caller owns a weak function and another file reads it. The call
    goes through a thunk, but the caller supplies its own getter. *)
Local Definition callee := TAtom "callee".
Local Definition caller := IFunc (mkFunc (TAtom "caller") (TAtom "export") RVoid []
  [mkBlock (TAtom "start") [] [Call CVoid (Global callee) []] JRetVoid]).
Local Definition weak := IFunc (mkFunc callee (TAtom "weak") RVoid []
  [mkBlock (TAtom "start") [] [] JRetVoid]).
Local Definition table_for owner reader := Table (fun _ => match owner with
  | Some _ => [(function_object_symbol "callee",4080%Z)] | None => [] end)
  [Row callee owner [reader] (Function 4096)] (fun _ _ n => n)
  (fun _ => None) (fun _ => false) (fun _ => []) 16.
Local Definition trial md T :=
  match valid md,candidate T (Helpers (fun _ _ => None) (fun _ _ => None)) O md,
        force_pieces (module_code_allocated md) with
  | Some true,Some _,Some os => match Encode.encode_lines false (output_lines os) with
    | inl _ => Some (ImageCalls.imports_ok T md,getter_target (module_symbols md) callee,
        SelectStubGetter.external md (output_lines os) RefStrong callee)
    | _ => None end
  | _,_,_ => None end.

Example other_reader : trial [caller;weak] (table_for (Some O) 1) = Some (true,GetExternal callee,false) /\
  trial [caller] (table_for None O) = Some (true,GetExternal callee,true).
Proof. vm_compute. now split. Qed.
