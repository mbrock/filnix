(** We start with two unchecked stores twelve bytes
    apart. A branch then reads one of the two words
    between them. The optimizer turns the second check
    into a [[half_check|half check]] and removes the
    checks on both loads.

    The two loads need different translations of the
    checked ranges. We use the same analysis on both
    successors and check all the emitted pieces. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64AuditInterface Amd64AuditCompiler Amd64AuditSafety
  Amd64AuditReport Amd64CursorPermission Amd64CursorEntry Amd64CursorReport.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition first_stores :=
  [UStore Ww (Const 17) (Tmp (TAtom "p"));
   UCore ir{ %"v" : P = Add %"p", #12 };
   UStore Ww (Const 18) (Tmp (TAtom "v"))].

Definition upper_read :=
  [UCore ir{ %"middle" : P = Add %"p", #8 };
   ULoad (TAtom "answer") W (LdNarrow Uw) (Tmp (TAtom "middle"))].

Definition straight_hull :=
  UIFunc (mkUFunc (TAtom "hull_load") (TAtom "export") (RClass W) [(P,TAtom "p")]
    [mkUBlock (TAtom "entry") [] (first_stores ++ upper_read) ir{ ret %"answer" }]).

Definition branch_hull :=
  UIFunc (mkUFunc (TAtom "bridge") (TAtom "export") (RClass W) [(P,TAtom "p");(W,TAtom "b")]
    [mkUBlock (TAtom "entry") [] first_stores ir{ br %"b" ? "yes" : "no" };
     mkUBlock (TAtom "yes") [] upper_read ir{ ret %"answer" };
     mkUBlock (TAtom "no") []
       [UCore ir{ %"alt" : P = Add %"p", #4 };
        ULoad (TAtom "other") W (LdNarrow Uw) (Tmp (TAtom "alt"))]
       ir{ ret %"other" }]).

Definition branch_source := PizlonateProof.enc_umodule [branch_hull].

Definition bridge :=
  ir_fn{ "export" "bridge"(P %"p", W %"b") -> (RClass W) {
    @"entry":
      %"chk0" : A = (Check 0 4 Write 1) %"p";
      store Ww [%"chk0" + 0] <- #17;
      %"v" = %"p" +p #12;
      %"chk1" : A = (HalfCheck Upper 0 4 Write 1) %"chk0", %"v";
      store Ww [%"chk1" + 0] <- #18
      => br %"b" ? "yes" : "no";
    @"yes":
      %"middle" = %"p" +p #8;
      %"answer" : W = (RawLoad (LdNarrow Uw) (-4)) %"chk1"
      => ret %"answer";
    @"no":
      %"alt" = %"p" +p #4;
      %"other" : W = (RawLoad (LdNarrow Uw) 4) %"chk0"
      => ret %"other"
  } }.

Definition bridge_ir := [IFunc bridge].
Definition bridge_code :=
  match item_code_allocated (module_symbols bridge_ir) (IFunc bridge) with
  | Some code => code
  | None => []
  end.
Definition bridge_file := [[bridge_code]; []; [EmitModule.end_lines]].

Example branch_lowering :
  final_module CMCombined branch_source = Some bridge_ir /\
  compile_cursor_report_with_sites 3 CMCombined branch_source =
    (AcceptedAssembly bridge_ir bridge_file,[0%nat]).
Proof. vm_compute. now split. Qed.

Definition branch_reason j :=
  match nth_error (fn_blocks bridge) j with
  | Some b => cursor_witness bridge_ir bridge b 1
  | None => None
  end.

Example opposite_displacements :
  branch_reason 1 = Some (mkFact (TAtom "chk1") (Tmp (TAtom "v")) 0 4 Write 1,
    [(-12,-8,Write);(0,4,Write)]) /\
  branch_reason 2 = Some (mkFact (TAtom "chk0") (Tmp (TAtom "p")) 0 4 Write 1,
    [(0,4,Write);(12,16,Write)]).
Proof. vm_compute. now split. Qed.

Theorem branch_safe :
  exists spec, function_interface (module_symbols bridge_ir) bridge = Some spec /\
    safe_entry (module_symbols bridge_ir) bridge spec (output_lines bridge_file).
Proof.
  exact (accepted_cursor_memory_safety 3 CMCombined branch_source bridge_ir bridge_file
    (or_introl (f_equal fst (proj2 branch_lowering))) 0%nat bridge eq_refl).
Qed.

(** ## Which procedures needed the extra check?

    The scan skips a data item and accepts an identity
    function by the ordinary rules. The two functions
    that read between the endpoints need extra claims. *)

Definition report_sites source :=
  let '(out,sites) := compile_cursor_report_with_sites 3 CMCombined source in
  match out with
  | AcceptedAssembly _ _ => Some sites
  | RejectedAssembly _ => None
  end.

Definition passthrough :=
  UIFunc (mkUFunc (TAtom "passthrough") (TAtom "export") (RClass P) [(P,TAtom "p")]
    [mkUBlock (TAtom "entry") [] [] ir{ ret %"p" }]).

Definition mixed_hulls :=
  PizlonateProof.enc_umodule
    [passthrough;straight_hull;UIData (TAtom "slot") LExport 8 [Zero 8];branch_hull].

Example mixed_indices :
  report_sites (PizlonateProof.enc_umodule [straight_hull]) = Some [0%nat] /\
  report_sites mixed_hulls = Some [1%nat;3%nat].
Proof. vm_compute. now split. Qed.

Example reference_needs_no_hint :
  match compile_cursor_report_with_sites 3 CMReference branch_source with
  | (AcceptedAssembly _ _,[]) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example both_frontends :
  match compile_cursor 3 CMCombined branch_source 0, cc_cursor 3 CMCombined branch_source 0 with
  | Some _, Some _ => true
  | _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
