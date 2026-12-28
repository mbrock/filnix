(** We take the four functions that call [free] in
    [tests/filc/reuse.ir]. Their control flow includes
    both a join between paths with different lifetimes
    and a loop that reads through a stale alias on the
    second iteration. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64AuditInterface Amd64AuditCompiler Amd64AuditSelected
  Amd64AuditWorld Amd64AuditExamples Amd64AuditDiagnostic Amd64AuditAlloc
  Amd64AuditAllocStep Amd64AuditAllocCompiler Amd64Release Amd64ReleaseModel
  Amd64ReleaseTransfer Amd64ReleaseRun Amd64ReleaseCompiler.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition allocate_eight := UCore ir{ %"p" : P = (Alloc 8) #8 }.
Definition release_p := UCore ir{ call void $"free" (P %"p") }.
Definition read_p x := ULoad (TAtom x) L LdL (Tmp (TAtom "p")).

Definition stale :=
  UIFunc (mkUFunc (TAtom "stale") (TAtom "export") (RClass L) [(W,TAtom "yes")]
    [mkUBlock (TAtom "start") []
       [allocate_eight;UStore Wl (Const 5) (Tmp (TAtom "p"));read_p "x";
        ULoad (TAtom "y") W (LdNarrow Sw) (Tmp (TAtom "p"))]
       ir{ br %"yes" ? "freed" : "kept" };
     mkUBlock (TAtom "freed") []
       [read_p "w";release_p;read_p "z";UCore ir{ %"r" : L = Add %"z", %"w" }]
       ir{ ret %"r" };
     mkUBlock (TAtom "kept") []
       [UCore ir{ %"y1" : L = (Ext Sw) %"y" };UCore ir{ %"sum" : L = Add %"x", %"y1" }]
       ir{ ret %"sum" }]).

Definition branches :=
  UIFunc (mkUFunc (TAtom "branches") (TAtom "export") (RClass L) [(W,TAtom "yes")]
    [mkUBlock (TAtom "start") []
       [allocate_eight;UStore Wl (Const 3) (Tmp (TAtom "p"))]
       ir{ br %"yes" ? "release" : "join" };
     mkUBlock (TAtom "release") [] [release_p] ir{ goto "join" };
     mkUBlock (TAtom "join") [] [read_p "x"] ir{ ret %"x" }]).

Definition loop_free :=
  UIFunc (mkUFunc (TAtom "loop_free") (TAtom "export") (RClass L) []
    [mkUBlock (TAtom "start") []
       [allocate_eight;UStore Wl (Const 7) (Tmp (TAtom "p"))] ir{ goto "head" };
     mkUBlock (TAtom "head") [] [read_p "x"] ir{ goto "body" };
     mkUBlock (TAtom "body") [] [release_p] ir{ goto "head" }]).

Definition fields_free :=
  UIFunc (mkUFunc (TAtom "fields_free") (TAtom "export") (RClass L) [(W,TAtom "k")]
    [mkUBlock (TAtom "start") []
       [allocate_eight;UCore ir{ %"a" : P = Add %"p", #0 };
        UStore Wl (Const 4) (Tmp (TAtom "a"));UCore ir{ %"c" : W = (Cmp Eq W) %"k", #1 }]
       ir{ br %"c" ? "freed" : "other" };
     mkUBlock (TAtom "freed") []
       [release_p;UCore ir{ %"b" : P = Add %"p", #0 };
        ULoad (TAtom "x") L LdL (Tmp (TAtom "b"))] ir{ ret %"x" };
     mkUBlock (TAtom "other") [] [UCore ir{ %"d" : W = (Cmp Eq W) %"k", #2 }]
       ir{ br %"d" ? "past" : "across" };
     mkUBlock (TAtom "past") []
       [UCore ir{ %"e" : P = Add %"p", #8 };ULoad (TAtom "y") L LdL (Tmp (TAtom "e"))]
       ir{ ret %"y" };
     mkUBlock (TAtom "across") []
       [UCore ir{ %"f" : P = Add %"p", #0 };ULoad (TAtom "z") L LdL (Tmp (TAtom "f"))]
       ir{ ret %"z" }]).

(** ## The ordinary output

    We put the procedures in one module. The checker
    must locate the selected function in that file,
    even for an entry reached after earlier pieces. *)

Definition release_source := PizlonateProof.enc_umodule [stale;branches;loop_free;fields_free].
Local Open Scope nat_scope.
Definition release_example item := compile_release 4 CMCombined release_source item.
Definition release_entry_name item :=
  option_map (fun p => (symbol (entry_spec p),stack_depth (bounds (entry_spec p))))
    (release_example item).

Example all_four :
  map release_entry_name [0;1;2;3] =
    [Some ("pizlonatedFIP135_stale",88%Z);
     Some ("pizlonatedFIP135_branches",88%Z);
     Some ("pizlonatedFIP2_loop_free",72%Z);
     Some ("pizlonatedFIP135_fields_free",120%Z)].
Proof. vm_compute. reflexivity. Qed.

Definition branches_entry := "pizlonatedFIP135_branches".
Definition branches_code :=
  match release_example 1 with Some p => entry_code p | None => [] end.

Example actual_site :
  nth_error branches_code 51 = Some release_instruction /\
  nth_error branches_code 66 = Some (ins "mov" "q" [mem 0 "rax";reg "r10"]) /\
  compile_allocation 4 CMCombined release_source 1 = None.
Proof. vm_compute. repeat split. Qed.

(** ## A stale read at a join

    The branch that calls [free] and the branch that
    skips it meet at a load. We remove its check and
    leave the load in place. The earlier store cannot
    justify the load on both paths. *)

Definition branch_diagnostic code :=
  match release_example 1 with
  | Some p =>
      let spec := entry_spec p in
      let a := bounds spec in let entry := symbol spec in let cx := context spec in
      diagnose_control (release_code code) entry allocation_start_row allocation_weaker
        (release_transfer a code cx) (release_rows 4 a code entry cx)
  | None => Some (LengthMismatch 0 0)
  end.

Definition omitted_guard := firstn 57 branches_code ++ skipn 66 branches_code.
Definition changed_call pc l := branch_diagnostic (at_line branches_code pc l).

Example stale_join_refused :
  nth_error omitted_guard 57 = Some (ins "mov" "q" [mem 0 "rax";reg "r10"]) /\
  branch_diagnostic omitted_guard = Some (RejectedLine 57 RejectedTransfer).
Proof. vm_compute. now split. Qed.

(** Changing the tag, shifting the address or replacing
    the lower word with the thread pointer each makes
    the call itself fail the check. *)

Example changed_arguments_refused :
  let reject := Some (RejectedLine 51 RejectedTransfer) in
  changed_call 50 (ins "mov" "l" [imm 1;reg "esi"]) = reject /\
  changed_call 47 (ins "lea" "q" [mem 1 "rbx";reg "rdx"]) = reject /\
  changed_call 48 (ins "mov" "q" [reg "rdi";reg "rcx"]) = reject.
Proof. vm_compute. repeat split. Qed.
