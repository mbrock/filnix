(** Three-address arithmetic can use AMD64 address
    calculations. The operands can hold any integers.
    An address calculation reads no memory, so the proof
    needs no access permission even when the result
    falls outside every object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64EmitIntegerLoad Amd64LoopGuard Amd64EmitArrival
  Amd64EmitSequence Amd64EmitFrame Amd64EmitHomes Amd64EmitHeader Amd64EmitFailure Amd64EmitInitialize Amd64ByteFamily Emit Amd64EmitOperand
  Abi Amd64AuditInterface Amd64EmitResult.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition alu_size (half : bool) := if half then S32 else S64.
Definition alu_target (half : bool) (full low : string) := if half then low else full.

Lemma target_spelling k full low dst half :
  result_register k full low dst ->
  register (alu_target half full low) = Some (alu_size half,dst).
Proof. intros [Full Low _]. destruct half; assumption. Qed.

Lemma allocated_spelling h half :
  register (hreg_at h half) = Some (alu_size half,home_register h).
Proof. destruct half; [apply low_spelling|apply home_spelling]. Qed.

Lemma count_register half :
  register (reg_name "c" half) = Some (alu_size half,RCX).
Proof. destruct half; reflexivity. Qed.

(** A narrow operation takes the low 32 bits of any
    literal. A wide one can use an immediate only if
    sign extension recovers the full value. Both paths
    give us a signed displacement. *)
Theorem selected_displacement half n d :
  integer_immediate half n = Some d -> fits_signed S32 d = true.
Proof.
  unfold integer_immediate. destruct half.
  - intro Immediate. injection Immediate as <-.
    apply fits_signed_iff. unfold two31, two32.
    pose proof (Z.mod_pos_bound (n + 2147483648) 4294967296 ltac:(lia)). cbn. lia.
  - cbv zeta. destruct ((_ <=? _) && (_ <=? _)) eqn:Fit; [|discriminate].
    intro Immediate. injection Immediate as <-. apply fits_signed_iff.
    rewrite andb_true_iff, !Z.leb_le in Fit. unfold two31 in Fit. cbn. lia.
Qed.

Lemma displacement_fits half d :
  fits_signed S32 d = true -> immediate_fits (alu_size half) d = true.
Proof.
  destruct half; [|trivial]. intro Signed. apply fits_signed_iff in Signed.
  change ((-2147483648 <=? d) && (d <? 4294967296) = true).
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. cbn in Signed. lia.
Qed.

(** ## The two address forms

    A constant addend becomes a signed displacement.
    A second source register becomes an index instead.
    The emitter cannot use the stack pointer as an
    index because no temporary has that home. *)

Lemma index_ok h : gpr_eqb (home_register h) RSP = false.
Proof. destruct h; reflexivity. Qed.

Lemma keeps_address a rc k half full low dst h d :
  result_register k full low dst -> fits_signed S32 d = true ->
  keeps_state a rc k
    [ins "lea" (class_suffix half) [mem d (hreg64 h);reg (alu_target half full low)]].
Proof.
  intros [Full Low Free] Fits.
  pose proof (home_spelling h) as Base. unfold spells in Base, Full.
  destruct half.
  - eapply keeps_register with (i := ILea32 (mkAddress (home_register h) d) dst).
    + lazy -[fits_signed register hreg64 home_register]. now rewrite Fits, Base, Low.
    + reflexivity.
    + reflexivity.
    + exact Free.
  - set (op := Lea (mkAddress (home_register h) d) dst).
    assert (Decode : audit_decode (ins "lea" "q" [mem d (hreg64 h);reg full]) = Some op).
    { unfold op. lazy -[fits_signed register hreg64 home_register]. now rewrite Fits, Base, Full. }
    intros code table. apply sequence_one; [exact I|]. intro pc. apply segment_next.
    eapply explain_less with (full := propagate op None k).
    + eapply (explain_instruction _ _ _ _ k k _ op); [exact Decode|apply learned_extends|reflexivity].
    + apply drop_register. exact Free.
Qed.

Lemma keeps_index a rc k half full low dst h g :
  result_register k full low dst ->
  keeps_state a rc k
    [ins "lea" (class_suffix half) [mem_index 0 (hreg64 h) (hreg64 g);
      reg (alu_target half full low)]].
Proof.
  intros [Full Low Free].
  pose proof (home_spelling h) as Base. pose proof (home_spelling g) as Index.
  unfold spells in Base, Index, Full.
  destruct half.
  - eapply keeps_register with (i := ILeaIndex32 (mkAddress (home_register h) 0) (home_register g) dst).
    + lazy -[register gpr_eqb hreg64 home_register]. now rewrite Base, Index, Low, index_ok.
    + reflexivity.
    + reflexivity.
    + exact Free.
  - set (op := IndexedLea (mkAddress (home_register h) 0) (home_register g) dst).
    assert (Decode : audit_decode (ins "lea" "q" [mem_index 0 (hreg64 h) (hreg64 g);reg full]) = Some op).
    { unfold op. lazy -[register gpr_eqb hreg64 home_register]. now rewrite Base, Index, Full, index_ok. }
    intros code table. apply sequence_one; [exact I|]. intro pc. apply segment_next.
    eapply explain_less with (full := propagate op None k).
    + eapply (explain_instruction _ _ _ _ k k _ op); [exact Decode|apply learned_extends|reflexivity].
    + exact (forget_scratch _ _ Free).
Qed.
