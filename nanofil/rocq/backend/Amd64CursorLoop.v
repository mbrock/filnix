(** The loop takes a pointer, a count and a seed.
    It writes the seed once. On each trip it reads
    the word and its fourth byte, adds them and counts
    down. The loop returns the last sum.

    The back edge can call the poll helper. The compiler
    renews the permission to read the word on each trip.
    It reuses that [[proof]] for the byte load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64Word Amd64Machine Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditClaims Amd64AuditCheck Amd64AuditABIRun
  Amd64AuditInterface Amd64AuditSafety Amd64AuditControl Amd64CursorPermission.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input

    The caller passes the address and lower word in
    two registers. The other inputs are integers. The
    source explicitly reads both values that contribute
    to the return value. *)

Definition repeat_byte_source :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_repeat") (TAtom "export") (RClass L)
      [(P,TAtom "p");(L,TAtom "n");(L,TAtom "seed")]
      [mkUBlock (TAtom "entry") []
        [UStore Wl (Tmp (TAtom "seed")) (Tmp (TAtom "p"))]
        (JGoto (To (TAtom "body")));
       mkUBlock (TAtom "body")
        [Phi (TAtom "i") L [(TAtom "entry",Tmp (TAtom "n"));(TAtom "body",Tmp (TAtom "next"))]]
        [ULoad (TAtom "now") L LdL (Tmp (TAtom "p"));
         UCore (Let (TAtom "a") P Add [Tmp (TAtom "p");Const 3]);
         ULoad (TAtom "y") L (LdNarrow Ub) (Tmp (TAtom "a"));
         UCore (Let (TAtom "z") L Add [Tmp (TAtom "now");Tmp (TAtom "y")]);
         UCore (Let (TAtom "next") L Sub [Tmp (TAtom "i");Const 1]);
         UCore (Let (TAtom "more") W (Cmp Ne L) [Tmp (TAtom "next");Const 0])]
        (JBranch (Tmp (TAtom "more")) (To (TAtom "body")) (To (TAtom "exit")));
       mkUBlock (TAtom "exit") [] [] (JRet (Tmp (TAtom "z")))])].

Definition repeat_byte_read :=
  Let (TAtom "y") L (RawLoad (LdNarrow Ub) 3) [Tmp (TAtom "chk1")].

Definition repeat_byte_tail :=
  [Let (TAtom "z") L Add [Tmp (TAtom "now");Tmp (TAtom "y")];
   Let (TAtom "next") L Sub [Tmp (TAtom "i");Const 1];
   Let (TAtom "more") W (Cmp Ne L) [Tmp (TAtom "next");Const 0]].

Definition repeat_byte_body :=
  mkBlock (TAtom "body")
    [Phi (TAtom "i") L [(TAtom "entry",Tmp (TAtom "n"));(TAtom "body",Tmp (TAtom "next"))]]
    ([Let (TAtom "chk1") A (Renew 0 8 Read 1) [Tmp (TAtom "chk0");Tmp (TAtom "p")];
      Let (TAtom "now") L (RawLoad LdL 0) [Tmp (TAtom "chk1")];
      Flight (TAtom "a") Add [FAddress (Tmp (TAtom "p"));FValue (Const 3)]
        (LowerOf (Tmp (TAtom "p")));
      repeat_byte_read] ++ repeat_byte_tail)
    (JBranch (Tmp (TAtom "more")) (Poll (TAtom "body")) (To (TAtom "exit"))).

Definition repeat_byte_function :=
  mkFunc (TAtom "read_repeat") (TAtom "export") (RClass L)
    [(P,TAtom "p");(L,TAtom "n");(L,TAtom "seed")]
    [mkBlock (TAtom "entry") []
      [Let (TAtom "chk0") A (Check 0 8 Write 1) [Tmp (TAtom "p")];
       RawStore Wl 0 (Tmp (TAtom "seed")) (Tmp (TAtom "chk0"))]
      (JGoto (To (TAtom "body")));
     repeat_byte_body;
     mkBlock (TAtom "exit") [] [] (JRet (Tmp (TAtom "z")))].

Definition repeat_byte_module := [IFunc repeat_byte_function].
Definition repeat_byte_symbols := module_symbols repeat_byte_module.
Definition repeat_byte_entry := "pizlonatedFIP18622_read_repeat".
Definition repeat_byte_bounds := CallBounds 104 [RCX].
Definition repeat_byte_code :=
  match item_code_allocated repeat_byte_symbols (IFunc repeat_byte_function) with
  | Some code => code
  | None => []
  end.

Definition repeat_byte_fact := mkFact (TAtom "chk1") (Tmp (TAtom "p")) 0 8 Read 1.

(** The validator finds the new read permission at
    the byte load. It needs no other spans from the
    entry block to cover this byte. *)
Lemma repeat_byte_checked :
  final_module CMCombined repeat_byte_source = Some repeat_byte_module /\
  valid repeat_byte_module = Some true /\
  cursor_witness repeat_byte_module repeat_byte_function repeat_byte_body 3 =
    Some (repeat_byte_fact,[]).
Proof. vm_compute. repeat split. Qed.

Theorem repeat_byte_compiled :
  compile_allocated_checks CMCombined repeat_byte_source =
    Pieces (module_code_allocated repeat_byte_module) /\
  force_pieces (module_code_allocated repeat_byte_module) =
    Some [[repeat_byte_code]; []; [EmitModule.end_lines]] /\
  item_code_allocated repeat_byte_symbols (IFunc repeat_byte_function) =
    Some repeat_byte_code.
Proof. vm_compute. repeat split. Qed.

(** ## The native certificate

    We compute facts for the emitted instructions.
    The procedure checker verifies them at entry and
    along every control edge, including the jump from
    the poll back to the read. *)

Definition repeat_byte_context := mkCtx "read_repeat" nm_empty nm_empty 0 0 nm_empty.

Definition repeat_byte_table :=
  infer_table 3 repeat_byte_code repeat_byte_entry starts weaker
    (abi_transfer repeat_byte_bounds repeat_byte_code repeat_byte_context) common.

Lemma repeat_byte_certificate :
  abi_table repeat_byte_bounds repeat_byte_code repeat_byte_entry repeat_byte_context
    repeat_byte_table = true /\
  option_map (fun spec => (bounds spec, symbol spec))
    (function_interface repeat_byte_symbols repeat_byte_function) =
    Some (repeat_byte_bounds,repeat_byte_entry).
Proof. vm_compute. now split. Qed.

Theorem repeat_byte_abi :
  procedure_abi repeat_byte_bounds repeat_byte_code repeat_byte_entry.
Proof. exact (abi_table_sound _ _ _ _ _ (proj1 repeat_byte_certificate)). Qed.

Theorem repeat_byte_safe :
  exists spec, function_interface repeat_byte_symbols repeat_byte_function = Some spec /\
    bounds spec = repeat_byte_bounds /\ symbol spec = repeat_byte_entry /\
    safe_entry repeat_byte_symbols repeat_byte_function spec repeat_byte_code.
Proof.
  pose proof (proj2 repeat_byte_certificate) as Caller.
  destruct (function_interface _ _) as [spec|] eqn:Spec; [|discriminate].
  cbn [option_map] in Caller. injection Caller as Bounds Entry.
  exists spec. split; [reflexivity|]. split; [exact Bounds|]. split; [exact Entry|].
  apply entry_permissions; [exact Spec|]. rewrite Bounds, Entry. exact repeat_byte_abi.
Qed.
