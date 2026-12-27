(** We run the range analysis through a join and a loop.
    The join keeps the evidence established before either
    branch. The loop must justify the load at every trip,
    including trips after the poll helper returns. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64AuditInterface Amd64AuditCompiler Amd64AuditSafety
  Amd64AuditReport Amd64CursorPermission Amd64CursorEntry Amd64CursorReport
  Amd64CursorBranch Amd64CursorEvidence Amd64CursorVisit Amd64CursorFileVisit
  Amd64CursorVisitExamples Amd64Word Amd64Machine Amd64AuditWorld.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition join_hull :=
  UIFunc (mkUFunc (TAtom "at_join") (TAtom "export") (RClass W) [(P,TAtom "p");(W,TAtom "b")]
    [mkUBlock (TAtom "entry") [] first_stores ir{ br %"b" ? "yes" : "no" };
     mkUBlock (TAtom "yes") [] [UCore ir{ %"x" : W = Add %"b", #1 }] ir{ goto "tail" };
     mkUBlock (TAtom "no") [] [UCore ir{ %"y" : W = Sub %"b", #1 }] ir{ goto "tail" };
     mkUBlock (TAtom "tail")
       [Phi (TAtom "z") W [(TAtom "yes",Tmp (TAtom "x"));(TAtom "no",Tmp (TAtom "y"))]]
       (upper_read ++ [UCore ir{ %"total" : W = Add %"answer", %"z" }])
       ir{ ret %"total" }]).

Definition loop_hull :=
  UIFunc (mkUFunc (TAtom "per_trip") (TAtom "export") (RClass W) [(P,TAtom "p");(W,TAtom "b")]
    [mkUBlock (TAtom "entry") [] [] ir{ goto "body" };
     mkUBlock (TAtom "body")
       [Phi (TAtom "i") W [(TAtom "entry",Tmp (TAtom "b"));(TAtom "body",Tmp (TAtom "next"))]]
       (first_stores ++ upper_read ++ [UCore ir{ %"next" : W = Sub %"i", #1 }])
       ir{ br %"next" ? "body" : "done" };
     mkUBlock (TAtom "done") [] [] ir{ ret %"answer" }]).


Definition joined_loop_source := PizlonateProof.enc_umodule [join_hull;loop_hull].
Definition joined_report source := compile_cursor_report_with_sites 3 CMCombined source.

Definition observed_loads source :=
  match joined_report source with
  | (AcceptedAssembly md outputs,sites) =>
      Some (sites,file_visit 3 md outputs 0 3 1,file_visit 3 md outputs 1 1 6)
  | _ => None
  end.

(** ## Two scalar sites in a single output file

    The function with the join uses [%rbx] for the
    second pointer. The loop uses [%r10] and a different
    lower slot. The second line number includes all of
    the preceding function. *)

Definition join_bounds := CallBounds 88 [RCX].
Definition trip_bounds := CallBounds 104 [RCX].
Definition join_entry := "pizlonatedFIP2529_at_join".
Definition trip_entry := "pizlonatedFIP2529_per_trip".
Definition join_evidence := read32_evidence 51 "v" 3 HRbx 48 12 (-4).
Definition trip_evidence := read32_evidence 219 "v" 4 HR10 56 12 (-4).

Example load_positions :
  observed_loads joined_loop_source = Some ([0%nat;1%nat],
    Some (join_bounds,join_entry,join_evidence),Some (trip_bounds,trip_entry,trip_evidence)).
Proof. vm_compute. reflexivity. Qed.

Lemma from_positions source :
  observed_loads source = Some ([0%nat;1%nat],
    Some (join_bounds,join_entry,join_evidence),Some (trip_bounds,trip_entry,trip_evidence)) ->
  exists md outputs,
    joined_report source = (AcceptedAssembly md outputs,[0%nat;1%nat]) /\
    exact_attempt join_bounds join_entry (output_lines outputs) join_evidence /\
    exact_attempt trip_bounds trip_entry (output_lines outputs) trip_evidence.
Proof.
  intro Found. unfold observed_loads in Found.
  destruct (joined_report source) as [[md outputs|why] sites] eqn:Report; [|discriminate].
  unfold joined_report, compile_cursor_report_with_sites in Report.
  injection Found as Sites Join Trip. subst sites. exists md,outputs. split; [reflexivity|].
  split.
  - exact (reported_visit 3 CMCombined source
      (compile_allocated_checks CMCombined source) md outputs [0%nat;1%nat] _ _ _ _ _ _
      (or_introl eq_refl) Report Join).
  - exact (reported_visit 3 CMCombined source
      (compile_allocated_checks CMCombined source) md outputs [0%nat;1%nat] _ _ _ _ _ _
      (or_introl eq_refl) Report Trip).
Qed.

Theorem both_loads :
  exists md outputs,
    joined_report joined_loop_source = (AcceptedAssembly md outputs,[0%nat;1%nat]) /\
    exact_attempt join_bounds join_entry (output_lines outputs) join_evidence /\
    exact_attempt trip_bounds trip_entry (output_lines outputs) trip_evidence.
Proof. exact (from_positions joined_loop_source load_positions). Qed.
