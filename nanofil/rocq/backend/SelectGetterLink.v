(** The linker can supply the requested object even when the caller
    defines a different object with the same printed name. We identify
    the exact condition on the caller's listing that rules this out. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Plan Abi Layout Amd64ProcedureLoop.
From Backend Require Gimso SelectGetterAlias SelectExternal ImageSymbols.
From Backend Require Encode CertifiedShared CertifiedStructure SelectValidated SelectObligations.
From Backend Require Compile GetterSource GetterPromotion.
From Backend Require Import Amd64Compiled Amd64AuditCompiler ImageEnvironment SelectGetterSymbols SelectGetterCandidate.
From Backend Require Regs ResolutionControl ImageBuild ImageGetterBindings ImageCalls Resolution Placement SelectRuntime SelectGetterForm SelectGetterSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section File.
Context {T H i md ge rt os} (Accepted : candidate T H i md = Some (ge,rt))
  (V : valid md = Some true) (Built : force_pieces (Regs.module_code_allocated md) = Some os)
  (Ordinary : forall f, In (IFunc f) md -> setjmp_func f = false).

(** The table checks each source copy before the linker chooses any
    addresses for the code. A copy that needs an imported [[getter]]
    cannot name a local function, alias or data object in the IR. *)
Local Lemma imported n : Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
  find_direct n md = None /\ find_alias n md = None /\ data_named md n = false /\ is_free_name n = false.
Proof.
  intros (f & b & d & F & B & Op) Get.
  unfold candidate in Accepted. destruct (_ && _)%bool eqn:E in Accepted; [|discriminate].
  rewrite !andb_true_iff in E. destruct E as [[_ Items] _].
  pose proof (proj1 (forallb_forall _ _) Items _ F) as File. cbn [item_ok] in File.
  apply (proj1 (forallb_forall _ _) File) in B. apply (proj1 (forallb_forall _ _) B) in Op.
  cbn beta iota in Op. unfold copy_ok in Op. rewrite Get in Op.
  destruct (named _ _); [|discriminate]. destruct (find_direct _ _) eqn:D; [discriminate|].
  destruct (find_alias _ _) eqn:A; [discriminate|]. rewrite !andb_true_iff,!negb_true_iff in Op. tauto.
Qed.

(** Even when the IR lookup finds no definition, the machine looks
    for the printed label in this file before it calls the provider. *)
Theorem targeting : SelectGetterSource.covered md = true <->
  forall n, Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
    label_pc (output_lines os) (getter_symbol (name_text n)) = None.
Proof.
  rewrite (spelling_only Accepted V Ordinary). unfold SelectGetterAlias.spellings.
  rewrite forallb_forall. split.
  - intros All n Copy Get. destruct (imported _ Copy Get) as (D & A & Data & Free).
    destruct Copy as (f & b & d & F & B & Op).
    specialize (All _ F). cbn beta iota in All. rewrite (Ordinary f F),orb_false_l in All.
    specialize (proj1 (forallb_forall _ _) All b B) as Block.
    pose proof (proj1 (forallb_forall _ _) Block _ Op) as Name.
    cbn beta iota in Name. rewrite Get in Name. destruct (SelectGetterSymbols.lookup _ n V) as [P Direct].
    cbn [SelectGetterAlias.spelling] in Name. rewrite P,Direct,D,Data,Free,A in Name.
    now apply (proj1 (SelectExternal.exact_spelling _ _ _ Built)).
  - intros Clear it M. destruct it as [f| | |]; try reflexivity. apply orb_true_iff. right.
    apply forallb_forall. intros b B. apply forallb_forall. intros op I.
    destruct op as [d k o args| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. destruct o; try reflexivity.
    destruct args as [|[| |n] [|v rest]]; try reflexivity.
    assert (Copy : Gimso.copies_global md n) by (exists f,b,d; auto).
    specialize (Clear n Copy). unfold getter_target in *. destruct (_ && _)%bool; [reflexivity|].
    destruct (nm_mem _ _); [reflexivity|]. cbn [SelectGetterAlias.spelling].
    destruct (_ || _)%bool; [reflexivity|]. destruct (find_alias _ _); [reflexivity|].
    now apply (proj2 (SelectExternal.exact_spelling _ _ _ Built)),Clear.
Qed.

(** When definitions and copied imports use strings as their IR names,
    printing preserves their identity. The compiler and the table then
    settle every getter without a further test on the assembly. *)
Theorem atomic : SelectExternal.atomic_definitions md ->
  (forall n, Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
    n = TAtom (name_text n)) -> SelectGetterSource.covered md = true.
Proof.
  intros Definitions Imports. apply targeting. intros n Copy Get.
  destruct (imported _ Copy Get) as (D & A & Data & _).
  pose proof (Imports _ Copy Get) as Atom. rewrite Atom in D,A,Data.
  exact (SelectExternal.atom_import _ _ _ Built Definitions D A Data).
Qed.
End File.

(** Both the standalone checker and the linker can use the same
    argument about names. Their rules for calls differ, but both
    require every function to use the ordinary backend. *)
Lemma body_names borrowed enabled {T H i md ge rt os} :
  candidate T H i md = Some (ge,rt) -> valid md = Some true ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  SelectExternal.atomic_definitions md ->
  (forall n, Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
    n = TAtom (name_text n)) ->
  (SelectGetterSource.covered md = true /\ SelectValidated.bodies borrowed enabled md <->
    SelectValidated.bodies borrowed enabled md).
Proof.
  intros Table V Built Definitions Imports. split; [apply proj2|].
  intro Bodies. split; [|exact Bodies].
  refine (atomic Table V Built _ Definitions Imports).
  intros f M. destruct (In_nth_error _ _ M) as [j At].
  destruct (SelectObligations.function_at Built j f At) as (pl & rc & code & L & C & _).
  exact (proj1 (Bodies j f pl rc At L C)).
Qed.

Theorem certification {T H i md ge rt os pad obj} :
  candidate T H i md = Some (ge,rt) -> valid md = Some true ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  SelectExternal.atomic_definitions md ->
  (forall n, Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
    n = TAtom (name_text n)) ->
  (CertifiedShared.checked md = Some (output_lines os) <-> SelectValidated.bodies false false md).
Proof.
  intros Table V Built Enc. rewrite (CertifiedStructure.checked _ _ _ _ V Built Enc).
  exact (body_names false false Table V Built).
Qed.

(** We can check the names before the compiler inserts or removes
    checks. Each definition keeps its name and each global copy in
    the final IR names an object that the input already mentioned. *)
Definition string_name (n : name) := n = TAtom (name_text n).

Lemma named_bodies borrowed enabled {T H i md ge rt os} :
  GetterSource.result string_name md -> candidate T H i md = Some (ge,rt) -> valid md = Some true ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  (SelectGetterSource.covered md = true /\ SelectValidated.bodies borrowed enabled md <->
    SelectValidated.bodies borrowed enabled md).
Proof.
  intros Keys Table V Built.
  assert (Definitions : SelectExternal.atomic_definitions md).
  { intros it n M D. pose proof (proj1 (GetterSource.member _ _ _ Keys M)) as Key.
    destruct it as [| |x lk a xs|]; try destruct lk; try discriminate; injection D as <-; exact Key. }
  assert (Imports : forall n, Gimso.copies_global md n -> getter_target (module_symbols md) n = GetExternal n ->
    string_name n).
  { intros n (f & b & d & F & B & Copy) _. exact (GetterSource.copied _ _ _ _ _ _ Keys F B Copy). }
  exact (body_names borrowed enabled Table V Built Definitions Imports).
Qed.

Lemma named_module {T H i md ge rt os} :
  GetterSource.result string_name md -> candidate T H i md = Some (ge,rt) -> valid md = Some true ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  (CertifiedStructure.remaining md <-> SelectValidated.bodies false false md).
Proof.
  exact (named_bodies false false (T:=T) (H:=H) (i:=i) (ge:=ge) (rt:=rt) (os:=os)).
Qed.

Theorem copied {T H i md ge rt mode src ps os pad obj} :
  GetterSource.source string_name (GetterSource.original string_name) src ->
  Compile.checked_lines_allocated_checks mode src = Compile.Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  checked_final mode src = Some md -> candidate T H i md = Some (ge,rt) ->
  (CertifiedShared.copied mode src = Some (output_lines os) <-> SelectValidated.bodies false false md).
Proof.
  intros Names Ordinary Built Enc Final Table.
  rewrite (CertifiedStructure.copied _ _ _ _ _ _ Ordinary Built Enc),Final.
  destruct (checked_allocated_valid _ _ _ Ordinary) as (m & Same & V & ->).
  rewrite Final in Same. injection Same as <-.
  rewrite <- (named_module (GetterSource.checked _ _ _ _ Names Final) Table V Built).
  split.
  - intros [m [E R]]. now injection E as <-.
  - intro R. now exists md.
Qed.

(** When the compiler promotes a local variable, a load can become
    a copy of the global address last stored there. Checking those
    stored names at input covers the extra copies after promotion. *)
Theorem full {T H i md ge rt mode src ps os pad obj} :
  GetterSource.source string_name (GetterPromotion.input string_name) src ->
  Compile.cc_allocated_checks mode src = Compile.Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  final_module mode src = Some md -> candidate T H i md = Some (ge,rt) ->
  (CertifiedShared.full mode src = Some (output_lines os) <-> SelectValidated.bodies false false md).
Proof.
  intros Names Ordinary Built Enc Final Table.
  rewrite (CertifiedStructure.full _ _ _ _ _ _ Ordinary Built Enc),Final.
  destruct (allocated_valid _ _ _ Ordinary) as (m & Same & V & ->).
  rewrite Final in Same. injection Same as <-.
  rewrite <- (named_module (GetterPromotion.final _ _ _ _ Names Final) Table V Built).
  split.
  - intros [m [E R]]. now injection E as <-.
  - intro R. now exists md.
Qed.

(** We give every emitted label its listing offset. The imported atom
    names a library object, so the table names no compiled provider.
    The integer names a function or an alias in the caller. *)
Definition tests md v :=
  let ls := fun _ : nat => match force_pieces (Regs.module_code_allocated md) with
    | Some os => output_lines os | None => [] end in
  let T := Table (ResolutionControl.names ls) [Row (TAtom "1") None [0%nat] v]
    (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16 in
  let src := fun _ : nat => md in let pts := ResolutionControl.points ls in
  let patches := fun _ : nat => @nil (string * Z) in
  let linked := ImageBuild.check T 0 src ls pts 1 &&
    ImageGetterBindings.checked T (fun _ => O) (fun _ => md) (fun _ => ls O) (@Fin.F1 0) (fun _ => None) &&
    ImageCalls.imports_ok T md && ImageSymbols.symbols_ok T O &&
    Resolution.check T 0 ls pts 1 ResolutionControl.same patches (fun _ _ => None) &&
    Placement.check T 0 src ls pts 1 ResolutionControl.same (Resolution.resolve T patches) [] in
  (linked,SelectGetterForm.imported_ok md (TAtom "1"),SelectGetterSource.covered md).
Definition data := Data (SelectRuntime.Cache 8192 4096) false.
Definition alias := IAlias (TInt 1) (TAtom "weak") (TAtom "fetch").
Definition identity := mkFunc (TInt 1) (TAtom "export") (RClass P) [(P,TAtom "p")]
  [mkBlock (TAtom "start") [] [] (JRet (Tmp (TAtom "p")))].

Example intercepted_imports : tests [IFunc fetch;alias] (Function 4096) = (true,false,false) /\
  tests [IFunc fetch;IFunc identity] data = (true,false,false).
Proof. vm_compute. now split. Qed.

Example clear_imports : tests [IFunc fetch] (Function 4096) = (true,true,true) /\
  tests [IFunc fetch] data = (true,true,true).
Proof. vm_compute. now split. Qed.
