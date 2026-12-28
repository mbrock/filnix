(** The first check reads the lower word saved by the
    prologue. The second check reloads the same word.
    The certificate remembers that slot as well as the
    caller's thread and saved frame pointer. Both guards
    can reach the same failure handler even though their
    addresses in RAX can differ. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds
  Amd64EmitEnd Amd64Patch Amd64PatchBody Amd64PatchCode Amd64ByteFamily Amd64PatchEntry Amd64EmitLiteral Amd64PatchStore
  Amd64EmitPair Amd64PatchPath Amd64EmitBuffer Amd64OverlayCode Amd64OverlayTable Amd64EmitHalf
  Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64TwinLayout Amd64TwinBody Amd64TwinCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition thread_slot form : Z :=
  match form with InlineAddress => -24 | _ => -16 end.

Definition saved_slots form :=
  [(-8,Origin RBP 0); (thread_slot form,Origin RDI 0);
   (saved_lower form - 8,Origin RCX 0)]%Z.

Definition address_facts form (ax ten eleven : option origin) :=
  Facts (fun r =>
    match r with
    | RAX => ax
    | R10 => ten
    | R11 => eleven
    | RDX | RSP | RSI | RDI | R8 | R9 => None
    | RBP => Some (Origin RSP (-8))
    | _ => Some (Origin r 0)
    end)
    (saved_slots form).

Definition input_at (d : Z) := Some (Origin RDX d).

Definition before_first form :=
  let v := input_at 0 in
  match form with
  | Separate Derived => Knowledge (address_facts form v None v) []
  | _ => Knowledge (address_facts form v v None) []
  end.

Definition on_failure form := Knowledge (address_facts form None None None) [].

Definition twin_entry form := skipn 5 (twin_head form) ++ [twin_label] ++ first_setup form.
Definition prologue_rows form := local_rows (twin_bounds form) starts (twin_entry form).

Lemma enters_first form code table pc :
  segment (twin_bounds form) code patch_cx table pc starts
    (twin_entry form) (prologue_rows form) (Some (before_first form)).
Proof.
  apply reaches_segment. destruct form as [| |[]]; vm_compute; reflexivity.
Qed.

Definition twin_report form := firstn 10 (skipn 1 (twin_handler form)).
Definition failure_lines form := twin_report form ++ [report_call].
Definition failure_rows form :=
  closing_rows (twin_bounds form) (on_failure form) (twin_report form).

Lemma reports_either form code table pc :
  segment (twin_bounds form) code patch_cx table pc (on_failure form)
    (failure_lines form) (failure_rows form) None.
Proof.
  unfold failure_lines. apply closing_segment.
  destruct form as [| |[]]; vm_compute; reflexivity.
Qed.


(** ## What each success contributes

    Each check supplies a writable range at least as
    wide as the word it guards. We remember the full
    width of each range until the return. We forget
    the scratch address after each use. *)

Definition range_at_offset d n := Span RCX (Origin RDX d) n Write 1.

Definition first_pass form n := grant (before_first form) (range_at_offset 0 n).

Definition after_sum form d ax :=
  let v := input_at 0 in
  let u := input_at d in
  match form with
  | InlineAddress => address_facts form ax v None
  | InPlace => address_facts form ax u None
  | Separate Base => address_facts form ax v u
  | Separate Derived => address_facts form ax u v
  end.

Definition before_second form d n :=
  Knowledge (after_sum form d (input_at d)) [range_at_offset 0 n].

Definition both_ranges form d n m ax :=
  Knowledge (after_sum form d ax) [range_at_offset d m; range_at_offset 0 n].

Lemma first_to_handler form :
  weaker (before_first form) (on_failure form) = true.
Proof. now destruct form as [| |[]]. Qed.

Lemma second_to_handler form d n :
  weaker (before_second form d n) (on_failure form) = true.
Proof. now destruct form as [| |[]]. Qed.

Lemma forget_rax form d n m ax :
  weaker (both_ranges form d n m ax) (both_ranges form d n m None) = true.
Proof.
  apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Here. destruct form as [| |[]],r; try discriminate; exact Here.
  - now destruct form as [| |[]].
Qed.

Definition twin_return_rows form := closing_rows (twin_bounds form) patch_done patch_leave.

Lemma both_done form d n m : weaker (both_ranges form d n m None) patch_done = true.
Proof. now destruct form as [| |[]]. Qed.

Lemma twin_leave form code table pc :
  segment (twin_bounds form) code patch_cx table pc patch_done patch_exit
    (twin_return_rows form) None.
Proof.
  change patch_exit with (patch_leave ++ [ins0 "ret" []]).
  apply closing_segment. destruct form as [| |[]]; vm_compute; reflexivity.
Qed.
