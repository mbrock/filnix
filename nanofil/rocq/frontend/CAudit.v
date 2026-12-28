(** A programmer can ask Nanofil for assembly whose memory
    accesses have passed a final audit. We start with the
    characters of a preprocessed file or the tokens
    of a C translation unit. Parsing, lowering and
    optimization can all fail. We release the assembly only
    when every function passes the audit.

    The proof concerns the safety of that assembly at typed
    Fil-C entries. It does not need a semantics for the C
    source. In particular it leaves open whether the program
    computes the value the C programmer intended. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Compiled Amd64AuditCompiler Amd64AuditCompilerExplain Amd64AuditContracts
  Amd64AuditContractReport Amd64AuditContractSafety Amd64AuditOptimized
  Amd64AuditInterface Amd64AuditIsolation Amd64AuditContractIndexed Amd64AuditWriteContract.
From Opt Require Import Opt.
From Frontend Require Import CAst CLex CParse CTypeAst CLowerState CLowerAsm CLower.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The caller's choice

    The basic audit needs a stack, a thread record and valid
    [[capability]] registers. We report the first function
    that would need a stronger contract unless the caller
    explicitly allows these contracts. *)

Inductive c_audit :=
| TranslationFailed (message : string)
| FileAssembly
| NeedsContract (item : nat) (kind : entry_contract)
| AuditFailed (issue : compiler_issue)
| Audited (md : Syntax.module) (outputs : list (list (list line)))
    (cs : list (option entry_contract)).

Fixpoint extra_contract item cs :=
  match cs with
  | [] => None
  | None :: rest | Some RegisterInputs :: rest => extra_contract (S item) rest
  | Some c :: _ => Some (item,c)
  end.

Definition release (allow : bool) result :=
  match result with
  | RejectedContracts issue => AuditFailed issue
  | AcceptedContracts md outputs cs =>
      if allow then Audited md outputs cs
      else match extra_contract 0 cs with
           | Some (item,c) => NeedsContract item c
           | None => Audited md outputs cs
           end
  end.

Lemma basic_contracts cs start :
  extra_contract start cs = None ->
  forall item c, nth_error cs item = Some (Some c) -> c = RegisterInputs.
Proof.
  revert start. induction cs as [|[head|] rest IH]; intros start Basic item c At.
  - destruct item; discriminate At.
  - destruct head; try discriminate Basic.
    destruct item.
    + now injection At as <-.
    + exact (IH _ Basic _ _ At).
  - destruct item; [discriminate At|exact (IH _ Basic _ _ At)].
Qed.

(** ## From C tokens to the backend

    The frontend can append assembly directives after it
    emits the last function. We reject such a file because
    those lines would fall outside the audit. An optimizer
    failure also stops compilation. *)

Definition source_ir (result : c_module_res) :=
  TApp "module" [TList (without_symver_aliases [] (cm_items result))].

Definition choose_ir (level : option opt_level) source :=
  match level with
  | None => Some source
  | Some passes => optimize passes source
  end.

Definition optimized (level : option opt_level) :=
  match level with Some _ => true | None => false end.

(** Both assembly audits use the same path from the C
    input to the optimizer's output. A file with extra
    assembly cannot supply unchecked entry points. *)
Inductive audit_input :=
| InputFailed (message : string)
| InputAssembly
| InputIR (passes : bool) (source : term).

Definition prepare_translation opts
    (levels : list (string * string) -> option opt_level) items :=
  match c_module_opts opts items with
  | TErr err => InputFailed (l_tr_msg unknown_loc err)
  | TOk result =>
      match c_toplevel_asm items with
      | TErr err => InputFailed (l_tr_msg unknown_loc err)
      | TOk (_ :: _) => InputAssembly
      | TOk [] =>
          let level := levels (cm_attrs result) in
          match choose_ir level (source_ir result) with
          | None => InputFailed "optimizer failed"
          | Some source => InputIR (optimized level) source
          end
      end
  end.

Definition prepare_tokens opts levels tokens :=
  match c_parse tokens with
  | CErr message => InputFailed message
  | COk items => prepare_translation opts levels items
  end.

(** The driver can hand us the bytes of a preprocessed
    source file. In C23 mode it also classifies the new
    keywords before parsing. *)
Definition prepare_chars opts levels (c23 : bool) file input :=
  match lex_chars file input with
  | CErr message => InputFailed message
  | COk tokens =>
      prepare_tokens opts levels (if c23 then c23_tokens tokens else tokens)
  end.

Definition check_prepared rounds mode allow input :=
  match input with
  | InputFailed message => TranslationFailed message
  | InputAssembly => FileAssembly
  | InputIR passes source => release allow (audit_ir passes rounds mode source)
  end.

Definition check_translation opts levels rounds mode allow items :=
  check_prepared rounds mode allow (prepare_translation opts levels items).

Definition audit_tokens opts levels rounds mode allow tokens :=
  check_prepared rounds mode allow (prepare_tokens opts levels tokens).

Definition audit_chars opts levels rounds mode allow c23 file input :=
  check_prepared rounds mode allow (prepare_chars opts levels c23 file input).

(** ## The safety statement

    A successful compilation identifies the parsed input,
    the optimizer's output and the exact assembly pieces.
    The guarantee covers every visit to an instruction,
    including an access that would fault. A caller that
    disallowed extra contracts needs only the basic one. *)

Definition approved (allow : bool) cs :=
  forall item c, nth_error cs item = Some (Some c) ->
    allow = true \/ c = RegisterInputs.

Lemma released allow result md outputs cs :
  release allow result = Audited md outputs cs ->
  result = AcceptedContracts md outputs cs /\ approved allow cs.
Proof.
  destruct result as [m lines choices|issue]; [|discriminate].
  unfold release. destruct allow.
  - intro Done. injection Done as <- <- <-.
    split; [reflexivity|]. intros item c At. now left.
  - destruct (extra_contract 0 choices) as [[n other]|] eqn:Basic; [discriminate|].
    intro Done. injection Done as <- <- <-.
    split; [reflexivity|]. intros item c At.
    right. exact (basic_contracts _ _ Basic _ _ At).
Qed.

Definition ordinary_translation opts levels mode tokens md outputs :=
  exists items result source,
    let level := levels (cm_attrs result) in
    c_parse tokens = COk items /\ c_module_opts opts items = TOk result /\
    c_toplevel_asm items = TOk [] /\ choose_ir level (source_ir result) = Some source /\
    allocate_ir (optimized level) mode source = Pieces (module_code_allocated md) /\
    force_pieces (module_code_allocated md) = Some outputs.

(** A backend that checks the selected IR can reuse the
    same source correspondence. Its success must establish
    the exact compiler pieces and complete output. *)
Lemma prepared_translation opts levels mode tokens passes ir md outputs :
  prepare_tokens opts levels tokens = InputIR passes ir ->
  allocate_ir passes mode ir = Pieces (module_code_allocated md) ->
  force_pieces (module_code_allocated md) = Some outputs ->
  ordinary_translation opts levels mode tokens md outputs.
Proof.
  unfold prepare_tokens, prepare_translation.
  destruct (c_parse tokens) as [items|] eqn:Parse; [|discriminate].
  destruct (c_module_opts opts items) as [result|] eqn:Lower; [|discriminate].
  destruct (c_toplevel_asm items) as [[|line rest]|] eqn:Asm; try discriminate.
  destruct (choose_ir _ _) as [source|] eqn:IR; [|discriminate].
  intro Ready. injection Ready as <- <-. intros Build Forced.
  exists items,result,source.
  exact (conj Parse (conj Lower (conj Asm (conj IR (conj Build Forced))))).
Qed.

Theorem audited_translation opts levels rounds mode allow tokens md outputs cs :
  audit_tokens opts levels rounds mode allow tokens = Audited md outputs cs ->
  ordinary_translation opts levels mode tokens md outputs /\
  approved allow cs /\ contract_program md outputs cs /\ contract_guarantee md outputs cs.
Proof.
  unfold audit_tokens. destruct (prepare_tokens _ _ _) as [message| |passes source] eqn:Ready;
    try discriminate.
  intro Success.
  destruct (released _ _ _ _ _ Success) as (Accepted & Choice).
  destruct (audited_ir_safe _ _ _ _ _ _ _ Accepted) as (Build & Forced & Proof & Safe).
  split; [|exact (conj Choice (conj Proof Safe))].
  exact (prepared_translation _ _ _ _ _ _ _ _ Ready Build Forced).
Qed.

Theorem audited_source opts levels rounds mode allow c23 file input md outputs cs :
  audit_chars opts levels rounds mode allow c23 file input = Audited md outputs cs ->
  (exists tokens, lex_chars file input = COk tokens /\
    ordinary_translation opts levels mode (if c23 then c23_tokens tokens else tokens) md outputs) /\
  approved allow cs /\ contract_program md outputs cs /\ contract_guarantee md outputs cs.
Proof.
  unfold audit_chars, prepare_chars.
  destruct (lex_chars file input) as [tokens|] eqn:Lex; [|discriminate].
  intro Success.
  destruct (audited_translation _ _ _ _ _ _ _ _ _ Success) as [Translation Safe].
  split; [|exact Safe]. exists tokens. exact (conj eq_refl Translation).
Qed.

(** ## Protecting a caller's other objects

    The caller may pass an arbitrary address, even one
    inside an object it intends to keep private. Under
    the basic contract, no instruction's memory operand
    can reach an object unless the caller also passes a
    capability for it. A read-only capability cannot
    authorize a store. *)

Theorem token_isolation opts levels rounds mode input md outputs cs item f :
  audit_tokens opts levels rounds mode false input = Audited md outputs cs ->
  nth_error md item = Some (IFunc f) ->
  exists spec, function_interface (module_symbols md) f = Some spec /\
    isolates (bounds spec) (output_lines outputs) (symbol spec).
Proof.
  intros Success At.
  destruct (audited_translation _ _ _ _ _ _ _ _ _ Success) as (_ & Basic & Program & _).
  destruct (contract_entries _ _ _ Program _ _ At) as (spec & code & c & Choice & _).
  destruct (Basic _ _ Choice) as [Bad| ->]; [discriminate|].
  exact (register_isolation _ _ _ _ _ Program At Choice).
Qed.

Theorem audited_isolation opts levels rounds mode c23 file input md outputs cs item f :
  audit_chars opts levels rounds mode false c23 file input = Audited md outputs cs ->
  nth_error md item = Some (IFunc f) ->
  exists spec, function_interface (module_symbols md) f = Some spec /\
    isolates (bounds spec) (output_lines outputs) (symbol spec).
Proof.
  unfold audit_chars, prepare_chars. destruct (lex_chars file input); [|discriminate].
  apply token_isolation.
Qed.

(** A pointer load can also read a shadow array with an
    indexed instruction. The array and the exact slot must
    belong to a pointer the function has permission to load. *)
Theorem audited_indexed_reads opts levels rounds mode allow c23 file input md outputs cs :
  audit_chars opts levels rounds mode allow c23 file input = Audited md outputs cs ->
  indexed_contracts md outputs cs.
Proof.
  intro Success.
  destruct (audited_source _ _ _ _ _ _ _ _ _ _ _ Success) as (_ & _ & Program & _).
  exact (indexed_program _ _ _ Program).
Qed.

(** A pointer assignment writes the lower word into a
    shadow array before it stores the address. We locate
    both instructions and identify the arguments that
    authorize the writes, even when either store faults. *)
Theorem audited_indexed_writes opts levels rounds mode allow c23 file input md outputs cs :
  audit_chars opts levels rounds mode allow c23 file input = Audited md outputs cs ->
  indexed_write_contracts md outputs cs.
Proof.
  intro Success.
  destruct (audited_source _ _ _ _ _ _ _ _ _ _ _ Success) as (_ & _ & Program & _).
  exact (indexed_write_program _ _ _ Program).
Qed.
