(** We take the unchecked [widths] function from
    [tests/filc/basic.ir]. It allocates sixteen bytes
    and writes an eight-byte word, a four-byte word
    and one final byte. Its last read spans the upper
    eight bytes. No single store covers that read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64AuditInterface Amd64AuditCompiler Amd64AuditCompilerExplain
  Amd64AuditSelected Amd64AuditContracts Amd64AuditContractReport Amd64AuditContractSafety
  Amd64AuditExamples Amd64AuditAllocExamples Amd64CursorBranch Amd64AllocCursor
  Amd64AllocCursorEntry Amd64AllocCursorScan Amd64AllocCursorReport Amd64AllocCursorCompiler.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition widths :=
  UIFunc (mkUFunc (TAtom "widths") (TAtom "export") (RClass L) [(W,TAtom "k")]
    [mkUBlock (TAtom "start") []
       [UCore ir{ %"p" : P = (Alloc 8) #16 };
        UStore Wl (Const (-2)) (Tmp (TAtom "p"));
        UCore ir{ %"q" : P = Add %"p", #8 };
        UStore Ww (Const 305419896) (Tmp (TAtom "q"));
        UCore ir{ %"r" : P = Add %"p", #15 };
        UStore Wb (Const 255) (Tmp (TAtom "r"));
        ULoad (TAtom "a") L (LdNarrow Sb) (Tmp (TAtom "p"));
        ULoad (TAtom "b") L LdL (Tmp (TAtom "q"))]
       ir{ br %"k" ? "one" : "zero" };
     mkUBlock (TAtom "zero") [] [] ir{ ret %"a" };
     mkUBlock (TAtom "one") [] [] ir{ ret %"b" }]).

Definition widths_source := PizlonateProof.enc_umodule [widths].
Definition widths_entry := "pizlonatedFIP135_widths".

(** ## The contract marker

    We recover the previously refused procedure at
    index zero. We check the actual instruction where
    an earlier proof fell short. *)

Definition report_summary (report : contract_result * list (nat * string)) :=
  (match fst report with
   | AcceptedContracts _ _ cs => Some cs
   | RejectedContracts _ => None
   end, snd report).

Definition widths_report := compile_alloc_contracts 3 CMCombined widths_source.

Example widths_accepted :
  report_summary (compile_contracts 3 CMCombined widths_source,[]) = (None,[]) /\
  report_summary widths_report = (Some [Some AllocationInputs],[(0%nat,widths_entry)]).
Proof. vm_compute. now split. Qed.

Definition widths_ir :=
  match final_module CMCombined widths_source with Some md => md | None => [] end.
Definition widths_code :=
  match compile_allocated_checks CMCombined widths_source with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Definition check_widths code :=
  match widths_ir with
  | IFunc f :: _ =>
      match function_interface (module_symbols widths_ir) f with
      | Some spec => result_entry 3 widths_ir (SelectedEntry f spec code code)
      | None => false
      end
  | _ => false
  end.

Example last_read :
  nth_error widths_code 75 = Some (ins "mov" "q" [mem 0 "rax";reg "r11"]) /\
  check_widths widths_code = true.
Proof. vm_compute. now split. Qed.

(** The last check no longer covers the last byte if
    we move its address back by one. Moving the read
    one byte forward fails for the same reason. *)

Example changed_ranges :
  check_widths (at_line widths_code 61 (ins "lea" "q" [mem 14 "r10";reg "rbx"])) = false /\
  check_widths (at_line widths_code 74 (ins "lea" "q" [mem 1 "r11";reg "rax"])) = false.
Proof. vm_compute. now split. Qed.

(** ## A dynamically sized object

    The second store starts twelve bytes from the first.
    This example also exercises a separate alignment
    argument and an unsuccessful second allocation check. *)

Definition fresh_hull align :=
  UIFunc (mkUFunc (TAtom "allocated_hull") (TAtom "export") (RClass W) [(L,TAtom "n")]
    [mkUBlock (TAtom "entry") []
      (UCore ir{ %"p" : P = (Alloc align) %"n" } :: first_stores ++ upper_read)
      ir{ ret %"answer" }]).

Definition hull_source align := PizlonateProof.enc_umodule [fresh_hull align].

Example either_helper :
  map (fun al => report_summary (compile_alloc_contracts 3 CMCombined (hull_source al)))
    [8;64] =
    repeat (Some [Some AllocationInputs],[(0%nat,"pizlonatedFIP135_allocated_hull")]) 2.
Proof. vm_compute. reflexivity. Qed.

Example only_one_allocation :
  report_summary (compile_alloc_contracts 3 CMCombined (unchecked_allocation 8 true)) = (None,[]).
Proof. vm_compute. reflexivity. Qed.

(** We also compile a file that fails after the accepted
    procedure. The second function needs the separate
    checker for cursor hints on a parameter. *)

Definition mixed_widths := PizlonateProof.enc_umodule [widths;branch_hull].

Example refused_after_success :
  report_summary (compile_alloc_contracts 3 CMCombined mixed_widths) =
    (None,[(0%nat,widths_entry)]).
Proof. vm_compute. reflexivity. Qed.
