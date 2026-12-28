(** The first address calculation after a guard can learn
    a permission. We let the producer name the facts it
    will use at this instruction. The checker must be able
    to derive them from the incoming row and the actual
    code. It can discard the scratch address after the
    access.

    The next instruction can ask for different facts.
    In particular, a load can take the register that
    held the pointer if no later instruction needs it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64AllocatedHome Amd64EmitWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


Definition word_middle k src off :=
  propagate (address_op src off) None k.

Definition word_result k src off need home :=
  propagate (data_op need home) None (word_middle k src off).

Definition step_rows pre k src off := [Some pre;Some (word_middle k src off)].

Lemma middle_weaker full k src off :
  weaker full k = true ->
  weaker (word_middle full src off) (word_middle k src off) = true.
Proof.
  rewrite !knowledge_order. intros [[Regs Stack] Claims]. split; [split|exact Claims].
  - intros r o Known.
    cbn [word_middle propagate words update_words address_op update_registers
         remember_reg known_reg address_origin address_base address_displacement] in *.
    destruct (gpr_eqb r RAX); [|now apply Regs].
    unfold address_origin in *. cbn [address_base address_displacement] in *.
    destruct (known_reg (words k) (home_register src)) as [p|] eqn:Here; [|discriminate].
    now rewrite (Regs _ _ Here).
  - exact Stack.
Qed.

Lemma middle_authorized k src off need :
  covers_word k src off need ->
  authorized_rax (word_middle k src off) 8 need.
Proof.
  intros (o & Here & Span). exists o. split; [exact Here|exact Span].
Qed.

Lemma middle_explained a code cx pc pre k src off :
  fits_signed S32 off = true ->
  weaker (learn a code pc cx pre) k = true ->
  explains a code cx pc pre (address_line src off) (word_middle k src off) [None].
Proof.
  intros Fits Learned.
  eapply explain_less; [|exact (middle_weaker _ _ src off Learned)].
  eapply (explain_instruction _ _ _ _ _ _ _ _ _ (decode_home src off Fits)).
  - split; [reflexivity|apply incl_refl].
  - reflexivity.
Qed.

(** An access can draw on claims that only
    become available at this instruction, for
    example when a guard ends here. *)
Lemma learned_data a code cx pc pre k need home :
  extends_claims k (learn a code pc cx pre) ->
  authorized_rax k 8 need ->
  explains a code cx pc pre (data_line need home)
    (propagate (data_op need home) None k) [None].
Proof.
  intros Grant Authorized.
  assert (Permit : permission a k (data_op need home) = Some None).
  { eapply rax_permission; [| | |exact Authorized]; now destruct need, home. }
  replace [None] with (successors (data_op need home)) by now destruct need.
  eapply (explain_instruction _ _ _ _ _ _ _ _ _ (decode_data need home) Grant).
  unfold local_transfer. rewrite Permit. now destruct need.
Qed.

Lemma data_explained a code cx pc k need home :
  authorized_rax k 8 need ->
  explains a code cx pc k (data_line need home) (propagate (data_op need home) None k) [None].
Proof. intro Permit. apply learned_data; [apply learned_extends|exact Permit]. Qed.

(** ## The boundary after a move

    The result includes the scratch register and the
    destination of a load. If the next row needs neither,
    it can ask for the same facts again. *)

Theorem word_segment a code cx table pc pre k rc b i need p off value src home :
  nm_find p (rc_reg rc) = Some src ->
  nm_find value (rc_reg rc) = Some home ->
  fits_signed S32 off = true ->
  weaker (learn a code pc cx pre) k = true ->
  covers_word k src off need ->
  segment a code cx table pc pre
    (reinst_lines rc b (word_site i need p off value))
    (step_rows pre k src off) (Some (word_result k src off need home)).
Proof.
  intros Pointer Value Fits Learned Cover.
  rewrite (selected_word _ _ _ _ _ _ _ _ _ Pointer Value).
  apply segment_cons with (mid := word_middle k src off).
  - apply segment_next. now apply middle_explained.
  - apply segment_next, data_explained. now apply middle_authorized.
Qed.

Lemma result_stable k src off need home :
  stable_words k need home ->
  weaker (word_result k src off need home) k = true.
Proof.
  intros [Scratch Output]. apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Known.
    assert (Other : gpr_eqb r RAX = false).
    { destruct (gpr_eqb r RAX) eqn:E; [|reflexivity].
      apply gpr_eqb_eq in E. subst r. congruence. }
    cbn [word_result word_middle propagate words update_words].
    destruct need.
    + assert (Distinct : gpr_eqb r (home_register home) = false).
      { destruct (gpr_eqb r (home_register home)) eqn:E; [|reflexivity].
        apply gpr_eqb_eq in E. subst r. rewrite Output in Known by reflexivity. discriminate. }
      cbn [data_op address_op update_registers ordinary_registers tracked_result remember_reg known_reg].
      now rewrite Distinct, Other.
    + cbn [data_op address_op update_registers ordinary_registers tracked_result writes
           forget existsb remember_reg known_reg]. now rewrite Other.
  - cbn [word_result word_middle propagate words update_words].
    now rewrite !update_registers_slots.
Qed.

Definition explain_step rc pre k ei :=
  option_map (fun addr => step_rows pre k (fst addr) (snd addr)) (word_address rc ei).

Theorem supported_segment a code cx table pc pre k rc b ei :
  weaker (learn a code pc cx pre) k = true ->
  supported_word rc k ei ->
  exists rows, explain_step rc pre k ei = Some rows /\
    segment a code cx table pc pre (reinst_lines rc b ei) rows (Some k).
Proof.
  intros Learned [i need p off value src home Pointer Value Fits Cover Stable].
  exists (step_rows pre k src off). split.
  - unfold explain_step. destruct need; cbn [word_site word_access word_address]; now rewrite Pointer.
  - eapply segment_weaken; [|exact (result_stable _ src off _ _ Stable)].
    now apply word_segment.
Qed.
