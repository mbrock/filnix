(** A direct call in an allocated block still names its source symbol.
    We recover the call at the same block index and separate the
    compiler's choice of entry from the linker's check on readers. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64AuditCompiler Amd64EmitAllocation SelectDriver ImageEnvironment.
From Backend Require ResultRow ResultCheck LocatedAbi MarkCall SelectOperands SelectObligations
  SelectDirectTarget SelectExternal SelectStubGetter ImageCalls ImageRows EmitData SelectGetterSymbols SelectCallee.
Import ListNotations.

(** The optional copy filter can bracket a call, but it cannot
    contribute another invocation. *)
Local Lemma origin sy payload reads fi acts t q ws :
  lower_inst sy payload reads fi = Some (PAbi acts) -> In (AInvoke t q ws) acts ->
  let n := MarkCall.symbol t in
  exists d args sig c, fi = FPlain (Call d (Global n) args) /\
    call_symbol_signature d args = Some sig /\ direct_target sy n sig = Some t /\
    Abi.fast_result d = Some (q,c) /\ fast_args args = ws /\
    MarkCall.actions n (Call d (Global n) args) acts.
Proof.
  intros L I. destruct fi as [i|o a|a|r p args]; try (cbn [lower_inst] in L; discriminate).
  2: { cbn [lower_inst] in L. destruct (call_signature r args); [|discriminate].
    destruct (Abi.fast_result r); [|discriminate]. cbv beta iota zeta in L. injection L as <-. cbn in I. intuition discriminate. }
  destruct i as [d k o xs| | | |r v args| |x size| | | |]; [| | | |destruct v as [?|?|n]| | | | | |];
    cbn [lower_inst] in L; try discriminate.
  1: { exfalso. destruct o; try discriminate; destruct k; try discriminate;
    repeat match type of L with context [match ?e with _ => _ end] => destruct e; try discriminate end;
    injection L as <-; cbn in I; intuition discriminate. }
  2: { injection L as <-. cbn in I. intuition discriminate. }
  destruct (call_symbol_signature r args) as [sig|] eqn:Sg; [|discriminate].
  destruct (direct_target sy n sig) as [target|] eqn:T; [|discriminate].
  assert (Name : MarkCall.symbol target = n).
  { unfold direct_target in T. destruct (nm_find _ _) as [fe|];
      [destruct (_ && _)%bool; [destruct (fe_sig fe)|]|]; try discriminate; now injection T as <-. }
  destruct (Abi.fast_result r) as [[ret c]|] eqn:R; [|discriminate]. cbv beta iota zeta in L.
  destruct (small_copy sy n r args) as [a|] eqn:Sm; injection L as <-.
  - destruct (LocatedAbi.copy_filter _ _ _ _ _ Sm) as (dst & src & len & ->).
    cbn in I. destruct I as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; try discriminate.
    injection E as <- <- <-. rewrite Name. exists r,args,sig,c. repeat split; try assumption. now apply MarkCall.copy.
  - cbn in I. destruct I as [E|[E|[E|[E|[E|[]]]]]]; try discriminate.
    injection E as <- <- <-. rewrite Name. exists r,args,sig,c. repeat split; try assumption. now apply MarkCall.invoke.
Qed.

Theorem source md os x j eb off idx acts t q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke t q ws) acts -> let n := MarkCall.symbol t in
  In (IFunc (fn x)) md /\ allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) /\
  exists b d args sig c, nth_error (fn_blocks (fn x)) j = Some b /\
    In (Call d (Global n) args) (b_insts b) /\
    valid_inst md (temp_defs (fn x)) (Call d (Global n) args) = true /\
    call_symbol_signature d args = Some sig /\ direct_target (module_symbols md) n sig = Some t /\
    Abi.fast_result d = Some (q,c) /\ fast_args args = ws /\ MarkCall.actions n (Call d (Global n) args) acts.
Proof.
  intros V Built M A Invoke. apply (SelectObligations.enumerated Built) in M as
    (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in A. subst a. destruct Need as [H|[[_ H]|(k & e & Block & [[_ H]|[(u & op & Inst & H)|H]])]];
    try discriminate. injection H as <- <- <- <-. apply nth_error_In in Inst. apply nth_error_In in At.
  cbn [fn lowered context]. split; [exact At|]. split; [exact C|].
  rewrite allocated_blocks_map,nth_error_map in Block. destruct (nth_error (pl_blocks pl) j) as [pb|] eqn:P; [|discriminate].
  injection Block as <-. pose proof (proj1 (SelectOperands.block_bound (MarkCall.symbol t) _ pb nm_empty) idx _ Inst) as Pi.
  destruct (lowered_blocks _ _ _ Low) as (payload & reads & _ & All).
  assert (Pair : exists b, nth_error (fn_blocks f) j = Some b /\ block_lowered (module_symbols md) f (pl_return pl) payload reads b pb).
  { clear -All P. revert j P. induction All; intros [|j] P; try discriminate.
    - injection P as ->. eexists. now split.
    - now apply IHAll. }
  destruct Pair as (b & B & _ & _ & _ & ins & Fu & Run).
  destruct (ResultRow.all_some_in _ _ _ _ Run Pi) as (fi & Fi & L).
  destruct (origin _ _ _ _ _ _ _ _ L Invoke) as (d & args & sig & c & -> & Sg & T & R & W & Shape).
  apply (ResultCheck.fused_call _ d (MarkCall.symbol t) args _ _ _ _ _ (Nat.le_refl _)) in Fu.
  apply Fu in Fi as [I|[]]. apply (proj1 (ResultCheck.prepared_call _ _ _ _)) in I.
  exists b,d,args,sig,c. repeat split; try assumption.
  exact (ResultCheck.valid_call _ _ _ _ _ _ V At (nth_error_In _ _ B) I).
Qed.

(** The import scan accepts a function with any reader. If the caller
    itself reads that row, the image checks exclude a local definition
    that would intercept the call. *)
Theorem entry T H i md ge rt os x j eb off idx acts s sig q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TEntry (TAtom s) sig) q ws) acts ->
  ImageCalls.imports_ok T md = true -> getter_target (module_symbols md) (TAtom s) = GetExternal (TAtom s) ->
  is_free_name (TAtom s) = false -> exists r, named (functions T) (TAtom s) = Some r /\ readers r <> [] /\
    (candidate T H i md = Some (ge,rt) -> SelectExternal.atomic_definitions md -> reads i r = true ->
      SelectStubGetter.accepts md (output_lines os) RefStrong (TAtom s) = true).
Proof.
  intros V Built M A Invoke All Target Free.
  destruct (source _ _ _ _ _ _ _ _ _ _ _ V Built M A Invoke) as (F & _ & b & d & args & sg & c & B & I & _).
  apply nth_error_In in B. unfold ImageCalls.imports_ok in All.
  apply forallb_forall with (x:=IFunc (fn x)) in All; [|exact F]. cbn beta iota in All.
  apply forallb_forall with (x:=b) in All; [|exact B].
  apply forallb_forall with (x:=Call d (Global (TAtom s)) args) in All; [|exact I].
  unfold ImageCalls.called in All. rewrite Target,Free,orb_false_l in All. unfold foreign_function in All.
  destruct (named _ _) as [r|] eqn:N; [|discriminate]. exists r. split; [reflexivity|].
  split; [destruct (readers r); discriminate|]. intros Cand Atoms Reader.
  unfold SelectStubGetter.accepts. rewrite Free,andb_true_r.
  exact (SelectDirectTarget.imported _ _ _ _ _ _ _ _ _ _ _ _ _ Cand V Built Atoms F B I N Reader).
Qed.

(** A checked foreign route already excludes a local function and a
    data pointer. The caller need not take the function's address,
    so its global table need not contain a row for the function. *)
Theorem foreign T H i md ge rt os x j eb off idx acts s sig q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TEntry (TAtom s) sig) q ws) acts ->
  candidate T H i md = Some (ge,rt) -> SelectExternal.atomic_definitions md ->
  find_fn ge (TAtom s) = None -> external_target ge (TAtom s) = true -> is_free_name (TAtom s) = false ->
  SelectStubGetter.accepts md (output_lines os) RefStrong (TAtom s) = true.
Proof.
  intros V Built M A Invoke Cand Atoms No Ext Free.
  destruct (source _ _ _ _ _ _ _ _ _ _ _ V Built M A Invoke) as (F & _ & b & d & args & sg & c & B & I & _).
  pose proof Cand as Checked. unfold candidate in Checked.
  destruct (_ && _)%bool eqn:E in Checked; [|discriminate]. injection Checked as <- <-.
  rewrite !andb_true_iff in E. destruct E as [[_ Items] _].
  destruct (SelectDirectTarget.unbound md (fn x) b d (TAtom s) args V F (nth_error_In _ _ B) I No) as [Direct Alias].
  assert (Data : forall lk a ds, In (IData (TAtom s) lk a ds) md -> lk = LExternVariadic).
  { intros lk a ds Member. pose proof (proj1 (forallb_forall _ _) Items _ Member) as D. cbn [item_ok] in D.
    destruct (EmitData.linkage_flags lk) as [[tag flags]|]; [|destruct lk,ds; discriminate || reflexivity].
    destruct (named (rows T i) (TAtom s)) as [r|] eqn:N; [|discriminate].
    destruct (ImageRows.named_spec _ _ _ N) as (_ & Row & Key).
    pose proof (ImageRows.rows_lookup _ _ _ _ _ _ _ Cand Row) as Found. rewrite Key in Found.
    unfold external_target in Ext. rewrite Found in Ext. unfold pointer in Ext.
    rewrite !andb_true_iff in D. destruct D as [[[_ _] Kind] _].
    destruct (value r) as [g []|]; discriminate. }
  assert (Absent : data_named md (TAtom s) = false).
  { clear -Data. unfold data_named. induction md as [|it md IH]; [reflexivity|].
    specialize (IH (fun l a ds M => Data l a ds (or_intror M))).
    destruct it as [| |x lk a ds|]; try exact IH. destruct (name_eqb x (TAtom s)) eqn:N.
    - apply term_eqb_eq in N. subst x. rewrite (Data lk a ds (or_introl eq_refl)). exact IH.
    - destruct lk; cbn [first_data_linkage]; now rewrite ?N. }
  pose proof (SelectExternal.atom_import _ _ _ Built Atoms Direct Alias Absent) as Outside.
  destruct (SelectGetterSymbols.lookup md (TAtom s) V) as [P DirectName].
  rewrite DirectName,Direct,Absent in P. unfold SelectGetterSymbols.present in P.
  unfold SelectStubGetter.accepts. rewrite Free,andb_true_r.
  unfold SelectStubGetter.external,getter_target. rewrite Direct,Alias,P,(SelectDirectTarget.strong _ _ _ Items).
  change (name_text (TAtom s)) with s. rewrite Outside. cbn [orb andb]. unfold name_eqb at 1. rewrite term_eqb_refl.
  cbn [andb negb]. apply negb_true_iff,Bool.not_true_iff_false. rewrite existsb_exists.
  intros ([| |x' lk a ds|] & Member & Hit); try discriminate.
  destruct lk; try discriminate; apply term_eqb_eq in Hit; subst x'; specialize (Data _ _ _ Member); discriminate.
Qed.

(** A direct implementation needs no import check. A private entry
    still requires a register return, and the label rule excludes
    callees that use the separate setjmp backend. *)
Theorem local_call md os x j eb off idx acts n tag q ws :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TImplementation n tag) q ws) acts ->
  exists g pl rc, In (IFunc g) md /\ fn_name g = n /\ find_direct n md = Some (Semantics.Defined g) /\
    variadic_func g = false /\ lower_function (module_symbols md) g = Some pl /\
    allocated_context (module_symbols md) g pl = Some rc /\ pl_sig pl = tag /\
    (setjmp_func g = false ->
      let private := private_callee (context x) n in
      let target := if private then private_label (name_text n) else impl_symbol tag (name_text n) in
      String.eqb (SelectCallee.body_label g pl rc) target =
        match pl_return pl with Registers => true | Buffer _ => negb private end).
Proof.
  intros V Built M A Invoke.
  destruct (source _ _ _ _ _ _ _ _ _ _ _ V Built M A Invoke) as (_ & C & b & d & args & sg & c & _ & _ & _ & _ & T & _).
  destruct (SelectDirectTarget.implementation _ _ _ _ _ _ _ _ _ V Built C T) as (g & pl & rc & G & N & _ & Rest).
  exists g,pl,rc. split; [exact G|]. split; [exact N|exact Rest].
Qed.
