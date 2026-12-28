(** We prove the compiler's stack operations once for
    every register and every encodable frame offset.
    Each rule describes the facts a neighboring
    instruction can rely on, including the origin of
    a saved word when the checker knows it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Reading the emitted operands

    A frame offset counts bytes down from the frame
    pointer. The audit measures all stack positions
    from the incoming stack pointer. The two origins
    differ by the pushed frame pointer. *)

Definition stack_position d := -8 + -d.
Definition stack_slot d (o : origin) := (stack_position d,o).
Definition base_known k := known_reg (words k) RBP = Some (Origin RSP (-8)).
Definition fits_stack a d := 0 <= d /\ d + 8 <= stack_depth a /\ fits_signed S32 (-d) = true.
Definition frame_depth a rc := stack_depth a = cx_size (rc_cx rc) + 8 + 16.

Lemma frame_range a rc n d :
  frame_depth a rc -> frame_ready rc n -> short_frame rc ->
  0 <= d <= cx_base (rc_cx rc) -> fits_stack a d.
Proof.
  intros Depth Ready Short Range. pose proof (base_bounds _ _ Ready).
  unfold frame_depth in Depth. unfold short_frame in Short.
  split; [lia|]. split; [lia|]. apply fits_signed_iff.
  change (-2147483648 <= -d < 2147483648). lia.
Qed.

Lemma word_range a rc n d :
  frame_depth a rc -> frame_ready rc n -> short_frame rc ->
  frame_word (rc_cx rc) d -> fits_stack a d.
Proof.
  intros Depth Ready Short [Range _].
  eapply frame_range; [exact Depth|exact Ready|exact Short|lia].
Qed.

Definition spells name r := register name = Some (S64,r).

Lemma home_spelling h : spells (hreg64 h) (home_register h).
Proof. destruct h; reflexivity. Qed.

Lemma decode_stack_store d name src :
  fits_signed S32 (-d) = true -> spells name src ->
  audit_decode (ins "mov" "q" [reg name; mem (-d) "rbp"]) =
    Some (Ordinary (IStore S64 src (mkAddress RBP (-d)))).
Proof.
  intros Size Name. unfold spells in Name. lazy -[fits_signed register Z.opp].
  rewrite Size, Name. reflexivity.
Qed.

Lemma decode_stack_load d name dst :
  fits_signed S32 (-d) = true -> spells name dst ->
  audit_decode (ins "mov" "q" [mem (-d) "rbp"; reg name]) =
    Some (Ordinary (ILoad S64 (mkAddress RBP (-d)) dst)).
Proof.
  intros Size Name. unfold spells in Name. lazy -[fits_signed register Z.opp].
  rewrite Size, Name. reflexivity.
Qed.

Lemma decode_full_move s d src dst :
  spells s src -> spells d dst ->
  audit_decode (ins "mov" "q" [reg s; reg d]) =
    Some (Ordinary (IMov S64 (SReg src) dst)).
Proof.
  unfold spells. intros Source Dest. lazy -[register].
  now rewrite Source, Dest.
Qed.


(** ## The checker's word origins

    A move or load replaces one register. A store can
    invalidate a previous word even if it writes only a
    few bytes. The emitter uses disjoint aligned words
    for the slots that the certificate keeps. *)

Definition track_register k r value :=
  Knowledge (remember_reg (words k) r value) (claims k).

Definition track_slot k d value :=
  Knowledge (store_slot (words k) (stack_position d) 8 value) (claims k).

Definition saved_word k d o :=
  Knowledge (Facts (known_reg (words k)) (stack_slot d o :: slots (words k))) (claims k).

Definition clear_word k d :=
  forall x, In x (slots (words k)) -> separate_word (stack_position d) 8 x = true.

Lemma stack_address k d :
  base_known k ->
  address_origin (words k) (mkAddress RBP (-d)) = Some (Origin RSP (stack_position d)).
Proof.
  intro Base. unfold base_known in Base.
  unfold address_origin. cbn [address_base address_displacement]. now rewrite Base.
Qed.

Lemma stack_permission a k d op need :
  base_known k -> fits_stack a d ->
  check_operand a k op (mkAddress RBP (-d)) 8 need =
    Some (match need with Read => None | Write => Some (stack_position d) end).
Proof.
  intros Base [Positive [Bound _]].
  unfold check_operand. rewrite (stack_address _ _ Base).
  cbn [allow_origin area_of address_base gpr_eqb].
  unfold allow_frame, stack_position. destruct need;
    repeat match goal with
    | |- context[?x <=? ?y] => assert ((x <=? y) = true) as -> by (apply Z.leb_le; lia)
    end; reflexivity.
Qed.

Lemma track_own k r v : known_reg (words (track_register k r v)) r = v.
Proof. cbn [track_register words remember_reg known_reg]. now rewrite gpr_eqb_refl. Qed.

Lemma track_other k r v q :
  q <> r ->
  known_reg (words (track_register k r v)) q = known_reg (words k) q.
Proof. apply remember_other. Qed.

Lemma drop_register k r v :
  known_reg (words k) r = None -> weaker (track_register k r v) k = true.
Proof.
  intro Unknown. apply knowledge_order. split; [split|apply incl_refl].
  - intros q o Have. rewrite track_other; [assumption|]. intros ->. congruence.
  - intros d o. trivial.
Qed.

Lemma record_word k d o :
  clear_word k d -> track_slot k d (Some o) = saved_word k d o.
Proof.
  intro Clear. unfold clear_word in Clear.
  assert (Keep : filter (separate_word (stack_position d) 8) (slots (words k)) = slots (words k)).
  { apply forallb_filter_id. now apply forallb_forall. }
  unfold track_slot, store_slot, saved_word. now rewrite Keep.
Qed.

Lemma forget_word k d value :
  clear_word k d -> weaker (track_slot k d value) k = true.
Proof.
  intro Clear. apply knowledge_order. split; [split|apply incl_refl].
  - intros. assumption.
  - intros pos o Here.
    assert (Kept : In (pos,o) (filter (separate_word (stack_position d) 8) (slots (words k)))).
    { apply filter_In. split; [exact Here|now apply Clear]. }
    destruct value; [right|]; exact Kept.
Qed.

Lemma aligned_apart d e o :
  d mod 8 = 0 -> e mod 8 = 0 -> d <> e ->
  separate_word (stack_position d) 8 (stack_slot e o) = true.
Proof.
  intros D E Different. unfold separate_word, stack_slot, stack_position. cbn [fst].
  rewrite orb_true_iff, !Z.leb_le.
  pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod e 8 ltac:(lia)). lia.
Qed.


(** ## The instructions and their rows

    Each operation takes one row. We record an origin
    when a later instruction needs it. For a scratch
    register or a spill holding ordinary data, the
    certificate can drop the output immediately. *)

Section StackSteps.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge))
  (pc : nat) (k : knowledge).

Lemma full_move s d src dst :
  spells s src -> spells d dst ->
  segment a code cx table pc k [ins "mov" "q" [reg s; reg d]] [Some k]
    (Some (track_register k dst (known_reg (words k) src))).
Proof.
  intros From To. apply segment_next.
  exact (explain_instruction a code cx pc k k _ _ _ (decode_full_move _ _ _ _ From To)
    (learned_extends _ _ _ _ _) eq_refl).
Qed.

Lemma stack_read d name dst :
  base_known k -> fits_stack a d -> spells name dst ->
  segment a code cx table pc k [ins "mov" "q" [mem (-d) "rbp";reg name]] [Some k]
    (Some (track_register k dst (known_slot (words k) (stack_position d)))).
Proof.
  intros Base Fits Reg. apply segment_next.
  set (op := Ordinary (ILoad S64 (mkAddress RBP (-d)) dst)).
  eapply (explain_instruction a code cx pc k k _ op);
    [exact (decode_stack_load _ _ _ (proj2 (proj2 Fits)) Reg)|apply learned_extends|].
  assert (Permit : permission a k op = Some None) by exact (stack_permission _ _ _ op Read Base Fits).
  unfold local_transfer. rewrite Permit.
  change (Some (track_register k dst (load_origin (words k) (mkAddress RBP (-d)))) =
    Some (track_register k dst (known_slot (words k) (stack_position d)))).
  unfold load_origin. now rewrite (stack_address _ _ Base).
Qed.

Lemma stack_write d name src :
  base_known k -> fits_stack a d -> spells name src ->
  segment a code cx table pc k [ins "mov" "q" [reg name;mem (-d) "rbp"]] [Some k]
    (Some (track_slot k d (known_reg (words k) src))).
Proof.
  intros Base Fits Reg. apply segment_next.
  set (op := Ordinary (IStore S64 src (mkAddress RBP (-d)))).
  eapply (explain_instruction a code cx pc k k _ op);
    [exact (decode_stack_store _ _ _ (proj2 (proj2 Fits)) Reg)|apply learned_extends|].
  assert (Permit : permission a k op = Some (Some (stack_position d)))
    by exact (stack_permission _ _ _ op Write Base Fits).
  unfold local_transfer. now rewrite Permit.
Qed.

Lemma saved_write d name src o :
  base_known k -> fits_stack a d -> spells name src ->
  known_reg (words k) src = Some o -> clear_word k d ->
  segment a code cx table pc k [ins "mov" "q" [reg name;mem (-d) "rbp"]] [Some k]
    (Some (saved_word k d o)).
Proof.
  intros Base Fits Reg Value Clear.
  pose proof (stack_write _ _ _ Base Fits Reg) as Step.
  now rewrite Value, record_word in Step.
Qed.

Lemma scratch_read d name dst :
  base_known k -> fits_stack a d -> spells name dst ->
  known_reg (words k) dst = None ->
  segment a code cx table pc k [ins "mov" "q" [mem (-d) "rbp";reg name]] [Some k] (Some k).
Proof.
  intros Base Fits Reg Unknown.
  eapply segment_weaken; [exact (stack_read _ _ _ Base Fits Reg)|now apply drop_register].
Qed.

Lemma scratch_write d name src :
  base_known k -> fits_stack a d -> spells name src -> clear_word k d ->
  segment a code cx table pc k [ins "mov" "q" [reg name;mem (-d) "rbp"]] [Some k] (Some k).
Proof.
  intros Base Fits Reg Clear.
  eapply segment_weaken; [exact (stack_write _ _ _ Base Fits Reg)|now apply forget_word].
Qed.

End StackSteps.


(** ## Looking up a saved value

    The rows we build keep at most one word at a position.
    This lets the proof use membership without depending
    on the order in which the checker records the slots. *)

Definition distinct_slots slots := NoDup (map (@fst Z origin) slots).

Lemma next_fresh d o slots :
  (forall x, In x slots -> separate_word (stack_position d) 8 x = true) ->
  distinct_slots slots ->
  distinct_slots (stack_slot d o :: slots).
Proof.
  intros Clear Unique. constructor; [|exact Unique].
  intro Hit. apply in_map_iff in Hit as ([pos old] & Eq & Here).
  specialize (Clear _ Here). unfold separate_word in Clear. unfold stack_slot in Eq.
  cbn [fst] in Clear, Eq. rewrite orb_true_iff, !Z.leb_le in Clear. lia.
Qed.

Lemma slot_lookup a d o :
  distinct_slots (slots a) -> In (d,o) (slots a) -> known_slot a d = Some o.
Proof.
  unfold distinct_slots, known_slot. generalize (slots a).
  induction l as [|[pos v] l IH]; [contradiction|].
  intros Unique Hit. inversion Unique as [|? ? Fresh Rest]; subst.
  cbn [find fst]. destruct Hit as [Pair|Later].
  - injection Pair as -> ->. now rewrite Z.eqb_refl.
  - destruct (pos =? d) eqn:Eq; [|exact (IH Rest Later)].
    apply Z.eqb_eq in Eq. subst pos. exfalso. apply Fresh.
    apply in_map_iff. exists (d,o). now split.
Qed.
