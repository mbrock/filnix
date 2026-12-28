(** Integer instructions often need no new facts in an
    AMD64 certificate. We prove that a calculation can
    keep the same facts at each line if its destinations
    are free and its memory operands read the [[frame]].
    The calculation can use the full set of registers
    the allocator gives it. *)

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
  Abi Amd64AuditInterface.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition keeps_state a rc k ls :=
  forall code table, sequence_ok a code (rc_cx rc) table k ls (stable_rows k ls) (Some k).

Definition untracked k r := known_reg (words k) r = None.

Lemma keeps_empty a rc k : keeps_state a rc k [].
Proof. intros code table. apply sequence_nil. Qed.

Lemma keeps_both a rc k xs ys :
  keeps_state a rc k xs -> keeps_state a rc k ys -> keeps_state a rc k (xs ++ ys).
Proof.
  intros First Second code table. rewrite stable_append.
  eapply sequence_join; [apply First|apply Second].
Qed.

(** ## Registers outside the calculation

    We need to know about every register that an
    instruction can change. In particular, the audit
    can discover a new address in a register that held
    no known value. That change is harmless if the next
    line requires no fact about that register. *)

Lemma tracked_destination i facts r v :
  tracked_result i facts = Some (r,v) -> In r (writes i).
Proof.
  destruct i as [z src d|z addr d| | | | |op z src d| | | | | | | | | | | |];
    try discriminate.
  - destruct z, src; try discriminate. intro E. injection E as <- _. now left.
  - destruct z; try discriminate. intro E. injection E as <- _. now left.
  - destruct op, z, src; try discriminate; intro E; injection E as <- _; now left.
Qed.

Lemma unmodified_origin i facts r :
  ~ In r (writes i) ->
  known_reg (ordinary_registers i facts) r = known_reg facts r.
Proof.
  intro Other. unfold ordinary_registers.
  destruct (tracked_result _ _) as [[dst value]|] eqn:Track.
  - apply remember_other. intros ->. apply Other. exact (tracked_destination _ _ _ _ Track).
  - cbn [forget known_reg]. destruct (existsb _ _) eqn:Found; [|reflexivity].
    apply existsb_exists in Found as (q & Hit & Same).
    apply gpr_eqb_eq in Same. subst q. contradiction.
Qed.

Lemma free_writes k i :
  Forall (untracked k) (writes i) -> weaker (propagate (Ordinary i) None k) k = true.
Proof.
  intro Free. apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Known. cbn [propagate words update_words update_registers].
    rewrite unmodified_origin; [assumption|]. intro Hit.
    rewrite Forall_forall in Free. specialize (Free _ Hit). unfold untracked in Free. congruence.
  - cbn [propagate words update_words]. rewrite update_registers_slots. trivial.
Qed.

Theorem keeps_instruction a rc k l i :
  audit_decode l = Some (Ordinary i) -> permission a k (Ordinary i) = Some None ->
  Forall (untracked k) (writes i) ->
  keeps_state a rc k [l].
Proof.
  intros Decode Permit Free code table. apply sequence_one.
  - destruct l; try discriminate; exact I.
  - intro pc. apply segment_next. eapply explain_less.
    2: exact (free_writes _ _ Free).
    eapply (explain_instruction _ _ _ _ _ _ _ _ _ Decode);
      [apply learned_extends|unfold local_transfer; now rewrite Permit].
Qed.


Lemma keeps_register a rc k l i dst :
  audit_decode l = Some (Ordinary i) -> touches (Ordinary i) = Registers ->
  writes i = [dst] -> untracked k dst ->
  keeps_state a rc k [l].
Proof.
  intros Decode NoMemory Writes Free. apply (keeps_instruction _ _ _ _ _ Decode).
  - unfold permission. rewrite NoMemory. reflexivity.
  - rewrite Writes. constructor; [exact Free|constructor].
Qed.

Lemma keeps_flags a rc k l i :
  audit_decode l = Some (Ordinary i) -> touches (Ordinary i) = Registers ->
  writes i = [] -> keeps_state a rc k [l].
Proof.
  intros Decode NoMemory Writes. apply (keeps_instruction _ _ _ _ _ Decode).
  - unfold permission. rewrite NoMemory. reflexivity.
  - rewrite Writes. constructor.
Qed.

Lemma permits_slot a k op d z :
  base_known k -> fits_stack a d ->
  check_operand a k op (mkAddress RBP (-d)) (operand_size z) Read = Some None.
Proof.
  intros Base [Positive [Bound Width]].
  unfold check_operand. rewrite (stack_address _ _ Base).
  change (allow_frame a (stack_position d) (operand_size z) Read = Some None).
  unfold allow_frame, stack_position.
  assert (Range : 0 < operand_size z <= 8).
  { destruct z; cbv [operand_size size_bytes Z.of_nat]; lia. }
  assert (Lo : (-stack_depth a <=? -8 + -d) = true) by (apply Z.leb_le; lia).
  assert (Hi : (-8 + -d + operand_size z <=? 8) = true) by (apply Z.leb_le; lia).
  assert (Pos : (0 <? operand_size z) = true) by (apply Z.ltb_lt; lia).
  now rewrite Lo, Hi, Pos.
Qed.

Lemma keeps_read a rc k l d z op dst :
  audit_decode l = Some (Ordinary (IReadOp z op (mkAddress RBP (-d)) dst)) ->
  base_known k -> fits_stack a d -> untracked k dst ->
  keeps_state a rc k [l].
Proof.
  intros Decode Base Slot Free. apply (keeps_instruction _ _ _ _ _ Decode).
  - exact (permits_slot _ _ (Ordinary _) _ z Base Slot).
  - constructor; [exact Free|constructor].
Qed.

(** ## Inputs and outputs

    The emitter reserves three registers for its own
    use. It can read a source through one of these
    or copy it to a destination that the allocator
    provides. The same proof covers a missing copy
    when both values occupy the same register. *)

Record work_space a rc k : Prop := {
  active_slots : exists n, active_frame a rc n;
  frame_pointer : base_known k;
  free_a : untracked k RAX;
  free_c : untracked k RCX;
  free_d : untracked k RDX
}.

Record result_register k full low dst : Prop := {
  full_spelling : spells full dst;
  narrow_spelling : register low = Some (S32,dst);
  available_result : untracked k dst
}.

Lemma temporary_result a rc k :
  work_space a rc k -> result_register k "rax" "eax" RAX.
Proof. intro Work. constructor; [reflexivity|reflexivity|exact (free_a _ _ _ Work)]. Qed.

Lemma allocated_result rc k x h :
  free_target rc x k -> nm_find x (rc_reg rc) = Some h ->
  result_register k (hreg64 h) (hreg32 h) (home_register h).
Proof.
  unfold free_target. intros Free Reg. rewrite Reg in Free.
  constructor; [apply home_spelling|apply low_spelling|exact Free].
Qed.

Lemma keeps_source a rc k v kind tag dst :
  work_space a rc k -> has_operand rc v -> kind = W \/ kind = L ->
  spells_pair tag dst -> untracked k dst ->
  keeps_state a rc k (rload rc v kind tag).
Proof.
  intros [[n Active] Base _ _ _] Home Class Pair Free code table.
  apply single_stable. exact (scalar_source _ _ _ _ _ _ _ _ _ _ Active Home Class Base Free Pair).
Qed.

Lemma keeps_move a rc k v half full low dst :
  work_space a rc k -> has_operand rc v -> result_register k full low dst ->
  keeps_state a rc k (rload_into rc v half full low).
Proof.
  intros [[n Active] Base _ _ _] Home [Full Low Free] code table.
  exact (scalar_move _ _ _ _ _ _ _ _ _ _ _ Active Home Base Free Full Low).
Qed.

Lemma keeps_spill a rc k x :
  work_space a rc k -> free_target rc x k -> nm_find x (rc_reg rc) = None ->
  keeps_state a rc k (slot_store (rc_cx rc) "rax" (KTmp x)).
Proof.
  intros [[n Active] Base _ _ _] Free NoneReg code table.
  pose proof (save_integer a code table rc n k x "rax" RAX Active Base Free eq_refl eq_refl) as Saved.
  cbn [rstore_key] in Saved. rewrite NoneReg in Saved. now apply single_stable.
Qed.
