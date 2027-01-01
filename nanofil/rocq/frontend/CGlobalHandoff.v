(** The linker needs the same spelling of a global name at its
    definition and at each use. We can establish this property before
    optimization. Even when inlining turns a call argument into a
    global copy, the copy still names the object with a string. *)
From Stdlib Require Import List.
From Backend Require Import GetterSource Amd64Compiled Amd64AuditCompiler.
From Backend Require Compile Encode Certified CertifiedShared ImageEnvironment SelectValidated
  Gimso SelectFamilies SelectRuntime SelectRep SelectLibrary.
From Frontend Require Import CAst CTypeAst CLowerState CLower CAudit CKeys CModuleKeys
  COptFunctions CGetterInput CGlobalCode.
From Frontend Require CGlobalInput CGlobalSimplify CGlobalTop CGlobalLink CGlobalLaunder
  CGlobalFunction CGlobalComplete CGlobalOptimizer COptKeys.

(** Once each function uses string names, the frontend can defer
    functions, resolve aliases and rewrite calls without introducing
    a different kind of name. *)
Lemma module_code opts items result :
  c_module_opts opts items = TOk result -> Forall code (cm_items result).
Proof.
  pose proof (CGlobalFunction.functions (CGlobalComplete.frame lower_fuel)) as Func.
  refine (assembled code opts items result (CGlobalTop.top Func) (CGlobalTop.used Func)
    CGlobalLink.aliases CGlobalLink.directives CGlobalTop.weak_alias CGlobalLink.weak
    CGlobalLink.calls CGlobalLaunder.launder _).
  intros. unfold variadic_declarations. apply Forall_map,Forall_forall. intros; exact I.
Qed.

(** The translation unit's attributes can change the choice of passes.
    The selected program still uses string names, and its functions
    contain none of the checks that the backend introduces later. *)
Theorem chosen opts levels items opt src :
  prepare_translation opts levels items = InputIR opt src -> named src /\ program src.
Proof.
  intro Ready.
  unfold prepare_translation in Ready. destruct (c_module_opts opts items) as [res|] eqn:L in Ready; [|discriminate].
  destruct (CLowerAsm.c_toplevel_asm items) as [[|a asm]|]; try discriminate.
  assert (K : named (source_ir res)) by exact (lowered _ _ _ L).
  assert (P : program (source_ir res)) by exact (module_code _ _ _ L).
  destruct (levels _) as [passes|].
  - destruct (choose_ir _ _) as [m|] eqn:E; [|discriminate]. injection Ready as <- <-.
    split; [exact (COptKeys.optimize_keys passes _ _ K E)|].
    exact (CGlobalOptimizer.optimize_code passes _ _ (CGlobalSimplify.all_levels passes) P E).
  - injection Ready as <- <-. now split.
Qed.

Lemma translation opts levels items opt src :
  prepare_translation opts levels items = InputIR opt src -> residual opt src = true.
Proof.
  intro Ready. apply (handoff _ _ _ _ _ Ready).
  destruct (chosen _ _ _ _ _ Ready) as [K P]. exact (CGlobalInput.input opt _ K P).
Qed.

(** Both compiler paths certify exactly the ordinary listing when
    the function bodies pass. The linker supplies the only evidence
    about global names that the compiler cannot supply on its own. *)
Theorem certification opts levels c23 file input opt src mode ps os pad obj md T H i ge rt :
  prepare_chars opts levels c23 file input = InputIR opt src ->
  (if opt then Compile.checked_lines_allocated_checks else Compile.cc_allocated_checks) mode src = Compile.Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  (if opt then checked_final else final_module) mode src = Some md ->
  ImageEnvironment.candidate T H i md = Some (ge,rt) ->
  ((if opt then CertifiedShared.copied else CertifiedShared.full) mode src = Some (output_lines os) <->
    SelectValidated.bodies false false md).
Proof.
  intro Ready. refine (CGetterInput.certification opts levels c23 file input opt src mode ps os pad obj md T H i ge rt Ready _).
  unfold prepare_chars,prepare_tokens in Ready. destruct (CLex.lex_chars file input); try discriminate.
  destruct (CParse.c_parse _) as [items|]; [|discriminate].
  exact (translation _ _ _ _ _ Ready).
Qed.

(** The ordinary compiler need not run the certified compiler again.
    The remaining checks concern function bodies and the destinations
    of indirect calls. The runtime and library still have to meet
    their contracts when the machine executes the listing. *)
Theorem ordinary_safe opts levels c23 file input opt src mode ps os pad obj md T H i ge rt E w table :
  prepare_chars opts levels c23 file input = InputIR opt src ->
  (if opt then Compile.checked_lines_allocated_checks else Compile.cc_allocated_checks) mode src = Compile.Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  (if opt then checked_final else final_module) mode src = Some md ->
  ImageEnvironment.candidate T H i md = Some (ge,rt) ->
  SelectValidated.bodies false false md -> SelectFamilies.dispatch_closed w md ->
  Gimso.memory_safe E (SelectRuntime.honest w) (SelectRuntime.ready w) SelectRep.FileCall.owned
    (SelectLibrary.links E w table) (SelectFamilies.sites w) md (output_lines os).
Proof.
  intros Ready Ordinary Built Enc Final Table Bodies Registry.
  pose proof (proj2 (certification _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Ready Ordinary Built Enc Final Table) Bodies) as Accepted.
  assert (Closed : forall m, (if opt then checked_final else final_module) mode src = Some m ->
    SelectFamilies.dispatch_closed w m).
  { intros m Same. rewrite Final in Same. now injection Same as <-. }
  assert (Safe : Certified.certified_output E w table (Some md) (Compile.Pieces ps) (output_lines os)).
  { rewrite <- Final, <- Ordinary. destruct opt.
    - rewrite CertifiedShared.copied_eq in Accepted. exact (Certified.copied_safe _ _ _ E w table Closed Accepted).
    - rewrite CertifiedShared.full_eq in Accepted. exact (Certified.full_safe _ _ _ E w table Closed Accepted). }
  destruct Safe as (m & Same & _ & _ & _ & _ & Run). now injection Same as <-.
Qed.
