(** We compile a function that follows a pointer and
    reads a word through it. The compiler returns the
    ordinary assembly and infers where the first lookup
    ends and the second [[check]] begins. The proof
    starts at the typed entry of the complete file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan PlanTerm Layout Abi Regs Checks Compile
  PizlonateEvidenceProof Amd64Word Amd64Machine Amd64Step Amd64Compiled
  Amd64AuditWorld Amd64AuditInterface Amd64AuditCompiler Amd64AuditSelected
  Amd64AuditDerefPlan Amd64AuditDerefCheck Amd64AuditDerefRun
  Amd64AuditDerefCompiler Amd64AuditDerefInfer.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The two reads

    The first instruction loads a pointer from
    the argument's object. The next one reads an
    integer from the object named by that pointer.
    Either check can reject the access. *)

Definition follow_function name cls width :=
  UIFunc (mkUFunc (TAtom name) (TAtom "export") (RClass cls)
    [(P,TAtom "p")]
    [mkUBlock (TAtom "entry") []
      [ULoadPtr (TAtom "q") (Tmp (TAtom "p"));
       ULoad (TAtom "y") cls width (Tmp (TAtom "q"))]
      (JRet (Tmp (TAtom "y")))]).

Definition unchecked_follow :=
  PizlonateProof.enc_umodule [follow_function "follow" L LdL].

Definition follow_file :=
  match compile_allocated_checks CMCombined unchecked_follow with
  | Pieces ps =>
      match force_pieces ps with Some outputs => output_lines outputs | _ => [] end
  | _ => []
  end.

Definition follow_plan :=
  DereferencePlan 27 (TAtom "entry") "0" (Some (R10,(-24)%Z)) S64 R10 1.

Definition follow_build := compile_inferred 2 CMCombined unchecked_follow 0.

Definition unchecked_pair :=
  PizlonateProof.enc_umodule
    [follow_function "first" L LdL; follow_function "second" L LdL].

Definition inferred_at source item :=
  match compile_inferred 2 CMCombined source item with
  | None => None
  | Some selected =>
      let spec := entry_spec selected in
      option_map (fun plan =>
        (symbol spec,lookup_pc plan,second_reads (context spec) plan))
        (infer_dereference 2 selected)
  end.

Definition follow_bounds := CallBounds 72 [RCX].
Definition follow_entry := "pizlonatedFIP1066_follow".

Lemma follow_selected :
  match follow_build with
  | Some selected =>
      entry_file selected = follow_file /\ bounds (entry_spec selected) = follow_bounds /\
      symbol (entry_spec selected) = follow_entry /\
      infer_dereference 2 selected = Some follow_plan
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Theorem follow_checked :
  exists cx, procedure_dereference follow_bounds follow_file follow_entry cx follow_plan.
Proof.
  pose proof follow_selected as Result.
  destruct follow_build as [selected|] eqn:Build; [|contradiction].
  destruct Result as (File & Bounds & Entry & Inferred).
  pose proof (infer_dereference_sound _ _ _ Inferred) as Procedure.
  rewrite File, Bounds, Entry in Procedure. now exists (context (entry_spec selected)).
Qed.

(** ## Positions in a larger module

    The second function has the same lookup as the
    first. The search uses the requested function's
    entry label to locate its own copy, and returns
    positions in the combined output. *)

Example two_follow_entries :
  inferred_at unchecked_pair 0 = Some ("pizlonatedFIP1066_first",27,[52;57]) /\
  inferred_at unchecked_pair 1 = Some ("pizlonatedFIP1066_second",215,[240;245]).
Proof. vm_compute. now split. Qed.

Example follow_word :
  let source := PizlonateProof.enc_umodule [follow_function "word" W (LdNarrow Uw)] in
  match compile_inferred 2 CMCombined source 0 with
  | Some selected => option_map load_width (infer_dereference 2 selected) = Some S32
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** ## Changing the instructions

    Removing the four instructions that spill and
    reload the pair gives a direct transfer into the
    second check. Changing only the reload to use
    another slot would instead substitute a different
    lower word for the one that the lookup produced. *)

Local Definition modified_plan edit :=
  match follow_build with
  | Some selected =>
      let changed := SelectedEntry (entry_function selected) (entry_spec selected)
        (edit (entry_code selected)) (edit (entry_file selected)) in
      infer_dereference 2 changed
  | None => None
  end.

Local Definition direct (code : list line) := firstn 44 code ++ skipn 48 code.

Example direct_transfer :
  modified_plan direct =
    Some (DereferencePlan 27 (TAtom "entry") "0" None S64 R10 1).
Proof. vm_compute. reflexivity. Qed.

Local Definition edited pc (l : line) code := firstn pc code ++ l :: skipn (S pc) code.

Example wrong_lower_home :
  modified_plan (edited 47 (ins "mov" "q" [mem (-32) "rbp";reg "rcx"])) = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_address_home :
  modified_plan (edited 46 (ins "mov" "q" [reg "r11";reg "rax"])) = None.
Proof. vm_compute. reflexivity. Qed.

Example wrong_null_test :
  modified_plan (edited 48 (ins "test" "q" [reg "rax";reg "rax"])) = None.
Proof. vm_compute. reflexivity. Qed.

Example mismatched_load_width :
  modified_plan (edited 57 (ins "mov" "l" [mem 0 "rax";reg "r10d"])) = None.
Proof. vm_compute. reflexivity. Qed.
