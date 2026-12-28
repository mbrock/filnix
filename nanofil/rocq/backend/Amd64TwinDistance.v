(** The proof knows the offset between the two IR
    pointers. The audit needs to recover the same offset
    between the machine addresses. We follow the sum
    into RAX and recover the original lower word from
    the frame, keeping the first permission throughout. *)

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
  Amd64Overlay Amd64TwinWords Amd64TwinValid Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition addition form d :=
  match form with
  | InlineAddress => address_line HR10 d
  | InPlace => change_in_place d
  | Separate first => separate_sum first d
  end.

Definition addition_op form d :=
  match form with
  | InlineAddress => address_op HR10 d
  | InPlace => Ordinary (IBinary BAdd S64 (SImm d) R10)
  | Separate Base => Lea (mkAddress R10 d) R11
  | Separate Derived => Lea (mkAddress R11 d) R10
  end.

Lemma decode_addition form d :
  fits_signed S32 d = true ->
  audit_decode (addition form d) = Some (addition_op form d).
Proof.
  intro Fits. destruct form as [| |[]].
  - exact (decode_home HR10 _ Fits).
  - assert (Small : immediate_fits S64 d = true) by exact Fits.
    lazy -[immediate_fits]. now rewrite Small.
  - lazy -[fits_signed]. now rewrite Fits.
  - lazy -[fits_signed]. now rewrite Fits.
Qed.


Definition put_in_rax form :=
  match form with
  | InlineAddress => [reload_lower form]
  | _ => [select_address form Derived;reload_lower form]
  end.

Definition after_addition form d n :=
  propagate (addition_op form d) None (first_pass form n).

Definition setup_rows form d n :=
  Some (first_pass form n) ::
    local_rows (twin_bounds form) (after_addition form d n) (put_in_rax form).

Lemma addition_segment form d n code table pc :
  fits_signed S32 d = true ->
  segment (twin_bounds form) code patch_cx table pc (first_pass form n)
    [addition form d] [Some (first_pass form n)] (Some (after_addition form d n)).
Proof.
  intro Fits. apply segment_next.
  replace ([None] : list (option string)) with (successors (addition_op form d))
    by now destruct form as [| |[]].
  eapply explain_instruction; [exact (decode_addition _ _ Fits)|apply learned_extends|].
  now destruct form as [| |[]].
Qed.

Lemma reload_reaches form d n :
  reaches (twin_bounds form) (after_addition form d n) (put_in_rax form)
    (before_second form d n) = true.
Proof.
  unfold reaches. destruct form as [| |[]].
  all: lazy -[weaker]; apply knowledge_order.
  all: split; [split|apply incl_refl].
  all: try reflexivity.
  all: intros r o Here; destruct r; exact Here.
Qed.


Theorem setup_segment form d n code table pc :
  (-2147483648 <= d <= 2147483647)%Z ->
  segment (twin_bounds form) code patch_cx table pc (first_pass form n)
    (second_setup form d) (setup_rows form d n) (Some (before_second form d n)).
Proof.
  intro Range.
  assert (Fits : fits_signed S32 d = true).
  { rewrite fits_signed_iff. change (-2147483648 <= d < 2147483648)%Z. lia. }
  replace (second_setup form d) with (addition form d :: put_in_rax form)
    by now destruct form as [| |[]].
  eapply segment_cons; [exact (addition_segment _ _ _ _ _ _ Fits)|].
  apply reaches_segment, reload_reaches.
Qed.

Lemma second_justified form d side :
  justified_second d side ->
  justifies (before_second form d 8) RCX (Origin RDX d) (GuardTest side 8 Write 1) = true.
Proof.
  destruct side as [b|]; [|reflexivity].
  intro Known. eapply prior_justifies with (i := 0%Z) (rights := Write)
    (alignment := 1%Z) (old := 8%Z); [now left|].
  rewrite Z.sub_0_r. exact Known.
Qed.
