(** The first instruction after a guard can be a store
    or a move of a large literal. The checker has to
    learn the same span in either case. We carry it
    across the extra move so that the following store
    can use it. *)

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
  Amd64AuditOperand Amd64EmitSpan Amd64EmitBounds Amd64ByteFamily Amd64ByteCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Definition authorized_rax k width need :=
  exists start c, known_reg (words k) RAX = Some start /\
    In c (claims k) /\ covers start width need 1 c = true.

Lemma rax_permission a k op width need :
  convention k op = true ->
  touches op = Operand (mkAddress RAX 0) width need ->
  alignment_of op = 1%Z ->
  authorized_rax k width need ->
  permission a k op = Some None.
Proof.
  intros Conv Touch Align (start & c & Address & Member & Span).
  assert (Accept : existsb (covers start width need 1) (claims k) = true).
  { apply existsb_exists. now exists c. }
  unfold permission. rewrite Conv, Touch. unfold check_operand, address_origin.
  cbn [address_base address_displacement]. rewrite offset_zero, Address, Align.
  destruct start. cbn [area_of allow_origin]. now rewrite Accept.
Qed.

Lemma span_interval k root src lo n al d width r need :
  known_reg (words k) RAX = Some (Origin src d) ->
  In (Span root (Origin src lo) n r al) (claims k) ->
  (lo <= d /\ d + width <= lo + n /\ 0 < width)%Z ->
  rights_allow r need = true ->
  authorized_rax k width need.
Proof.
  intros Address Member (Lo & Hi & Pos) Rights.
  exists (Origin src d), (Span root (Origin src lo) n r al).
  split; [exact Address|]. split; [assumption|].
  cbn [covers]. rewrite gpr_eqb_refl, !Z.mod_1_r, Rights.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. intuition lia.
Qed.

(** ## A store to the address in RAX

    An instruction that writes the payload changes no
    known register or frame slot. We can keep the facts
    that authorized it. *)

Lemma immediate_segment a code cx table pc pre k l z value :
  audit_decode l = Some (Immediate z value (mkAddress RAX 0)) ->
  extends_claims k (learn a code pc cx pre) ->
  authorized_rax k (operand_size z) Write ->
  segment a code cx table pc pre [l] [Some pre] (Some k).
Proof.
  intros Decode Grant Authorized.
  pose proof (rax_permission a k (Immediate z value (mkAddress RAX 0)) _ _ eq_refl
    eq_refl eq_refl Authorized) as Permit.
  apply segment_next. apply (explain_instruction _ _ _ _ _ _ _ _ _ Decode Grant).
  unfold local_transfer. rewrite Permit. now destruct k.
Qed.

Lemma register_store_segment a code cx table pc pre k l z r :
  audit_decode l = Some (Ordinary (IStore z r (mkAddress RAX 0))) ->
  extends_claims k (learn a code pc cx pre) ->
  authorized_rax k (operand_size z) Write ->
  segment a code cx table pc pre [l] [Some pre] (Some k).
Proof.
  intros Decode Grant Authorized.
  pose proof (rax_permission a k (Ordinary (IStore z r (mkAddress RAX 0))) _ _ eq_refl
    eq_refl eq_refl Authorized) as Permit.
  apply segment_next. apply (explain_instruction _ _ _ _ _ _ _ _ _ Decode Grant).
  unfold local_transfer. rewrite Permit. now destruct k as [[reg slots] cs].
Qed.

(** ## The wide form

    The extra move writes RDX. Its row can give up
    the old value of that register while retaining the
    origin of RAX and every claim about it. *)

Lemma literal_move a code cx table pc pre k l x :
  audit_decode l = Some (Ordinary (IMov S64 (SImm x) RDX)) ->
  extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) RDX = None ->
  segment a code cx table pc pre [l] [Some pre] (Some k).
Proof.
  intros Decode Grant Scratch.
  set (op := Ordinary (IMov S64 (SImm x) RDX)).
  apply segment_next. eapply explain_less with (full := propagate op None k).
  - apply (explain_instruction _ _ _ _ _ _ _ _ _ Decode Grant). reflexivity.
  - apply (scratch_weaker _ _ RDX Scratch). intros other Ne.
    cbn [op update_registers ordinary_registers tracked_result writes forget known_reg existsb].
    destruct (gpr_eqb other RDX) eqn:Eq; [now apply gpr_eqb_eq in Eq|reflexivity].
Qed.

Definition literal_rows (pre k : knowledge) form :=
  match form with ShortStore _ => [Some pre] | WideStore _ => [Some pre;Some k] end.

Theorem literal_segment a code cx table pc pre k form :
  fits_store form = true ->
  extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) RDX = None ->
  authorized_rax k 8 Write ->
  segment a code cx table pc pre (store_lines form) (literal_rows pre k form) (Some k).
Proof.
  intros Fits Grant Scratch Authorized.
  destruct (store_decode form Fits) as (name & suffix & args & Here & Decode).
  destruct form as [i|i]; injection Here as <- <- <-.
  - exact (immediate_segment _ _ _ _ _ _ _ _ _ _ Decode Grant Authorized).
  - eapply segment_cons with (mid := k).
    + exact (literal_move _ _ _ _ _ _ _ _ _ Decode Grant Scratch).
    + eapply (register_store_segment _ _ _ _ _ _ _ _ S64 RDX).
      * reflexivity.
      * apply learned_extends.
      * exact Authorized.
Qed.
