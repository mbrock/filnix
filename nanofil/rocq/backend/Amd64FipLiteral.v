(** We vary the integer stored by the callee in the
    [read_after] example. The source IR has no [[check]]
    instructions. We prove exactly which checks the
    backend inserts, then identify the resulting assembly
    for both procedures and every literal.

    The emitter uses a signed immediate when it fits.
    Otherwise it loads a full word into a scratch register.
    Both choices leave the caller's instructions unchanged. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs IrText Checks Compile
  PizlonateEvidenceProof Amd64Word Amd64Machine Amd64Asm Amd64Compiled
  Amd64AuditCompiler Amd64FipProfiles Amd64FipDirectory Amd64FipPairs
  Amd64ByteFamily.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input and the final IR

    Both functions take the same pointer parameter.
    The second passes it to the first, then reads through
    the original pointer. The two accesses require separate
    checks on opposite sides of the call. *)

Definition argument := Tmp (TAtom "v0").
Definition check_value := Tmp (TAtom "chk0").
Definition set_call := Call CVoid (Global (TAtom "set_value")) [Arg P argument].

Definition literal_source n :=
  PizlonateProof.enc_umodule
    [UIFunc (mkUFunc (TAtom "set_value") (TAtom "export") RVoid [(P,TAtom "v0")]
       [mkUBlock (TAtom "start") [] [UStore Wl (Const n) argument] JRetVoid]);
     UIFunc (mkUFunc (TAtom "read_after") (TAtom "export") (RClass L) [(P,TAtom "v0")]
       [mkUBlock (TAtom "start") [] [UCore set_call; ULoad (TAtom "v4") L LdL argument]
          (JRet (Tmp (TAtom "v4")))])].

Definition setter n :=
  mkFunc (TAtom "set_value") (TAtom "export") RVoid [(P,TAtom "v0")]
    [mkBlock (TAtom "start") []
      [Let (TAtom "chk0") A (Check 0 8 Write 1) [argument];
       RawStore Wl 0 (Const n) check_value] JRetVoid].

Definition reader :=
  mkFunc (TAtom "read_after") (TAtom "export") (RClass L) [(P,TAtom "v0")]
    [mkBlock (TAtom "start") []
      [set_call; Let (TAtom "chk0") A (Check 0 8 Read 1) [argument];
       Let (TAtom "v4") L (RawLoad LdL 0) [check_value]] (JRet (Tmp (TAtom "v4")))].

Definition literal_ir n := [IFunc (setter n); IFunc reader].
Definition literal_sy n := module_symbols (literal_ir n).

Example literal_original :
  read_module (list_ascii_of_string read_after_ir) = Some (literal_source 1234).
Proof. vm_compute. reflexivity. Qed.

Theorem literal_final n :
  final_module CMCombined (literal_source n) = Some (literal_ir n).
Proof. vm_compute. reflexivity. Qed.

Theorem literal_pieces n :
  compile_allocated_checks CMCombined (literal_source n) =
  Pieces (module_code_allocated (literal_ir n)).
Proof.
  change (promoted_code CMCombined module_code_allocated (literal_source n) =
          Pieces (module_code_allocated (literal_ir n))).
  generalize module_code_allocated. intro emit. vm_compute. reflexivity.
Qed.

(** ## Emitting the two functions

    We take the surrounding instructions from the output
    for zero. Position 27 holds the first instruction of
    the store. A wide literal adds exactly one line. *)

Definition emit_setter n := item_code_allocated (literal_sy n) (IFunc (setter n)).
Definition emit_reader n := item_code_allocated (literal_sy n) (IFunc reader).

Definition base_setter := match emit_setter 0 with Some ls => ls | None => [] end.
Definition reader_lines := match emit_reader 0 with Some ls => ls | None => [] end.

Definition setter_lines form :=
  firstn 27 base_setter ++ store_lines form ++ skipn 28 base_setter.

Definition literal_output form :=
  [[setter_lines form]; [reader_lines]; []; [EmitModule.end_lines]].

Theorem literal_setter n :
  emit_setter n = Some (setter_lines (choose_store n)).
Proof.
  lazy -[integer_immediate load_const_reg choose_store setter_lines
    literal_sy lines_reach_safepoint rentry_lines rexc_exit_lines
    rcheck_fail_block not_function_block runreachable_block
    EmitObject.function_object_lines origins unreachable_message ins].
  unfold choose_store. destruct (integer_immediate false n) as [v|] eqn:Imm.
  - vm_compute. reflexivity.
  - rewrite (materialize_wide n Imm). generalize (signed_literal n). intro i.
    vm_compute. reflexivity.
Qed.

Theorem literal_reader n : emit_reader n = Some reader_lines.
Proof. vm_compute. reflexivity. Qed.

Theorem literal_emission n :
  force_pieces (module_code_allocated (literal_ir n)) = Some (literal_output (choose_store n)).
Proof.
  cbn [force_pieces module_code_allocated literal_ir Plan.all_some map app].
  unfold item_piece_allocated. fold (literal_sy n). fold (emit_setter n). fold (emit_reader n).
  rewrite literal_setter, literal_reader. reflexivity.
Qed.

Definition literal_profiles :=
  match describe_module (literal_ir 0) with Some ps => ps | None => [] end.

Definition literal_file form := RootedFile (output_lines (literal_output form)) literal_profiles.

Lemma literal_interfaces n : describe_module (literal_ir n) = Some literal_profiles.
Proof. vm_compute. reflexivity. Qed.
