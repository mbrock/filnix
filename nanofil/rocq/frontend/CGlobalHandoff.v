(** The linker needs the same spelling of a global name at its
    definition and at each use. We can establish this property before
    optimization. Even when inlining turns a call argument into a
    global copy, the copy still names the object with a string. *)
From Stdlib Require Import List.
From Backend Require Import GetterSource Amd64Compiled Amd64AuditCompiler.
From Backend Require Compile Encode CertifiedShared ImageEnvironment SelectValidated.
From Frontend Require Import CAst CTypeAst CLowerState CLower CAudit CKeys CModuleKeys
  COptFunctions CGetterInput CGlobalCode.
From Frontend Require CGlobalInput CGlobalSimplify CGlobalTop CGlobalLink CGlobalLaunder.

(** Once each function uses string names, the frontend can defer
    functions, resolve aliases and rewrite calls without introducing
    a different kind of name. *)
Lemma module_code opts items result : functions_obey code ->
  c_module_opts opts items = TOk result -> Forall code (cm_items result).
Proof.
  intro Func. refine (assembled code opts items result (CGlobalTop.top Func) (CGlobalTop.used Func)
    CGlobalLink.aliases CGlobalLink.directives CGlobalTop.weak_alias CGlobalLink.weak
    CGlobalLink.calls CGlobalLaunder.launder _).
  intros. unfold variadic_declarations. apply Forall_map,Forall_forall. intros; exact I.
Qed.

(** We need the operand invariant only for the translation unit that
    the parser hands to the lowerer. The choice of passes can depend
    on the attributes of that very unit. *)
Lemma translation opts levels items opt src :
  (forall result, c_module_opts opts items = TOk result -> Forall code (cm_items result)) ->
  prepare_translation opts levels items = InputIR opt src -> residual opt src = true.
Proof.
  intros Lower Ready. apply (handoff _ _ _ _ _ Ready).
  unfold prepare_translation in Ready. destruct (c_module_opts opts items) as [res|] eqn:L in Ready; [|discriminate].
  destruct (CLowerAsm.c_toplevel_asm items) as [[|a asm]|]; try discriminate.
  assert (K : named (source_ir res)) by exact (lowered _ _ _ L).
  assert (P : program (source_ir res)) by exact (Lower _ L).
  destruct (levels _) as [passes|].
  - destruct (choose_ir _ _) as [m|] eqn:E; [|discriminate]. injection Ready as <- <-.
    exact (CGlobalSimplify.optimized passes _ _ K P E).
  - injection Ready as <- <-. exact (CGlobalInput.input false _ K P).
Qed.

(** Both compiler paths certify exactly the ordinary listing when
    the function bodies pass. Once lowering establishes the operand
    invariant, the linker supplies the only remaining evidence about
    global names. *)
Theorem certification opts levels c23 file input opt src mode ps os pad obj md T H i ge rt :
  functions_obey code ->
  prepare_chars opts levels c23 file input = InputIR opt src ->
  (if opt then Compile.checked_lines_allocated_checks else Compile.cc_allocated_checks) mode src = Compile.Pieces ps ->
  force_pieces ps = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  (if opt then checked_final else final_module) mode src = Some md ->
  ImageEnvironment.candidate T H i md = Some (ge,rt) ->
  ((if opt then CertifiedShared.copied else CertifiedShared.full) mode src = Some (output_lines os) <->
    SelectValidated.bodies false false md).
Proof.
  intros Lower Ready. refine (CGetterInput.certification opts levels c23 file input opt src mode ps os pad obj md T H i ge rt Ready _).
  unfold prepare_chars,prepare_tokens in Ready. destruct (CLex.lex_chars file input); try discriminate.
  destruct (CParse.c_parse _) as [items|]; [|discriminate].
  exact (translation _ _ _ _ _ (fun r => module_code opts items r Lower) Ready).
Qed.
