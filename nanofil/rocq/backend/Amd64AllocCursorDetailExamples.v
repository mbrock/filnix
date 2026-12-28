(** We explain the two loads in [widths]. The
    compiler uses a byte load at the base and an
    eight-byte load in the upper half of the new
    object. A failure in a later procedure leaves
    these two explanations intact. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile PizlonateEvidenceProof Amd64Word Amd64Machine
  Amd64AuditContracts Amd64AuditContractReport Amd64AuditAllocExamples
  Amd64CursorBranch Amd64AllocCursorReport Amd64AllocCursorExamples
  Amd64AllocCursorSite Amd64AllocCursorSites Amd64AllocCursorDetails.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition details source := compile_alloc_details 3 CMCombined source.

Definition shifted_source :=
  PizlonateProof.enc_umodule
    [passthrough;UIData (TAtom "slot") LExport 8 [Zero 8];widths;branch_hull].

Definition width_sites item shift :=
  [AllocationSite item 0 9 widths_entry (shift+73) RAX 0 1 Read 1;
   AllocationSite item 0 10 widths_entry (shift+75) RAX 8 8 Read 1].

Example both_loads : snd (details widths_source) = width_sites 0 0.
Proof. vm_compute. reflexivity. Qed.

(** The file also has a function and data before the
    selected procedure. A later procedure fails. The
    reported PCs count all the preceding lines in the
    output that the ordinary compiler would emit. *)

Example shifted_refusal :
  let report := details shifted_source in
  (report_summary (fst report),snd report) =
    ((None,[(2,widths_entry)]),width_sites 2 142).
Proof. vm_compute. reflexivity. Qed.

(** The aligned allocator needs another instruction to
    set up its arguments. The alignment of the operand
    and its offset from the payload remain the same. *)

Definition hull_site pc :=
  AllocationSite 0 0 7 "pizlonatedFIP135_allocated_hull" pc RAX 8 4 Read 1.

Example both_hulls :
  snd (details (hull_source 8)) = [hull_site 61] /\
  snd (details (hull_source 64)) = [hull_site 62].
Proof. vm_compute. now split. Qed.

Example prior_result_unchanged :
  let report := details (unchecked_allocation 8 false) in
  (report_summary (fst report),snd report) =
    ((Some [Some AllocationInputs],[]),[]).
Proof. vm_compute. reflexivity. Qed.

Example rejected_allocation :
  details (unchecked_allocation 8 true) =
    ((compile_contracts 3 CMCombined (unchecked_allocation 8 true),[]),[]).
Proof. vm_compute. reflexivity. Qed.
