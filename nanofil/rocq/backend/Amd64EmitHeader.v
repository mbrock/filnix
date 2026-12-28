(** We prove that the emitter can link a new frame
    through the thread pointer. The prologue and the
    failure handler use different registers for this
    job. Both update the same header words and leave
    the rest of the stack intact. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Addresses in scratch registers

    The origin of a program label need not describe
    a data object. We use its value only for the
    origin field of the frame. The other address
    names the frame itself. *)

Lemma decode_origin symbol name r :
  spells name r ->
  audit_decode (ins "lea" "q" [rip symbol;reg name]) = Some (Rip symbol r).
Proof.
  unfold spells. intro Reg. lazy -[register]. now rewrite Reg.
Qed.

Lemma decode_frame_address base name r :
  fits_signed S32 (-base) = true -> spells name r ->
  audit_decode (ins "lea" "q" [mem (-base) "rbp";reg name]) =
    Some (Lea (mkAddress RBP (-base)) r).
Proof.
  unfold spells. intros Size Reg. lazy -[fits_signed register Z.opp].
  now rewrite Size, Reg.
Qed.

Lemma forget_scratch k r :
  known_reg (words k) r = None ->
  weaker (Knowledge (forget (words k) [r]) (claims k)) k = true.
Proof.
  intro Unknown. apply knowledge_order. split; [split|apply incl_refl].
  - intros q o Known. cbn [words forget known_reg existsb].
    destruct (gpr_eqb q r) eqn:Same; [|exact Known].
    apply gpr_eqb_eq in Same. subst q. congruence.
  - intros d o Hit. exact Hit.
Qed.

Section Scratch.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge))
  (pc : nat) (k : knowledge).

Lemma scratch_origin symbol name r :
  spells name r -> known_reg (words k) r = None ->
  segment a code cx table pc k [ins "lea" "q" [rip symbol;reg name]] [Some k] (Some k).
Proof.
  intros Reg Empty. apply segment_next.
  eapply explain_less.
  - exact (explain_instruction a code cx pc k k _ _ _ (decode_origin _ _ _ Reg)
      (learned_extends _ _ _ _ _) eq_refl).
  - exact (forget_scratch _ _ Empty).
Qed.

Lemma scratch_frame base name r :
  fits_signed S32 (-base) = true -> spells name r -> known_reg (words k) r = None ->
  segment a code cx table pc k [ins "lea" "q" [mem (-base) "rbp";reg name]]
    [Some k] (Some k).
Proof.
  intros Size Reg Empty. apply segment_next.
  eapply explain_less.
  - exact (explain_instruction a code cx pc k k _ _ _ (decode_frame_address _ _ _ Size Reg)
      (learned_extends _ _ _ _ _) eq_refl).
  - apply drop_register. exact Empty.
Qed.

End Scratch.


(** ## The thread's current frame

    Reading the parent and updating the top frame
    both use the same eight bytes. The base register
    must still contain the thread supplied by the
    caller, even after a reload from the stack. *)

Definition holds_thread k regname r :=
  spells regname r /\ (r = RDI \/ r = RSI) /\
  known_reg (words k) r = Some (Origin RDI 0).

Lemma thread_permission a k op regname r need :
  holds_thread k regname r ->
  check_operand a k op (mkAddress r thread_top_frame) 8 need = Some None.
Proof.
  intros [_ [Which Thread]]. unfold check_operand, address_origin.
  cbn [address_base address_displacement]. rewrite Thread.
  destruct Which as [-> | ->]; destruct need; reflexivity.
Qed.

Lemma decode_parent regname r name dst :
  spells regname r -> spells name dst ->
  audit_decode (ins "mov" "q" [mem thread_top_frame regname;reg name]) =
    Some (Ordinary (ILoad S64 (mkAddress r thread_top_frame) dst)).
Proof.
  unfold spells. intros Base Reg. lazy -[register]. now rewrite Base, Reg.
Qed.

Lemma decode_top regname r name src :
  spells regname r -> spells name src ->
  audit_decode (ins "mov" "q" [reg name;mem thread_top_frame regname]) =
    Some (Ordinary (IStore S64 src (mkAddress r thread_top_frame))).
Proof.
  unfold spells. intros Base Reg. lazy -[register]. now rewrite Base, Reg.
Qed.

Section Thread.
Context (a : call_bounds) (code : list line) (cx : ctx) (table : list (option knowledge))
  (pc : nat) (k : knowledge).

Lemma thread_parent regname r name dst :
  holds_thread k regname r -> spells name dst -> known_reg (words k) dst = None ->
  segment a code cx table pc k [ins "mov" "q" [mem thread_top_frame regname;reg name]]
    [Some k] (Some k).
Proof.
  intros Thread Reg Empty. apply segment_next.
  set (op := Ordinary (ILoad S64 (mkAddress r thread_top_frame) dst)).
  eapply explain_less.
  - eapply (explain_instruction a code cx pc k k _ op);
      [exact (decode_parent _ _ _ _ (proj1 Thread) Reg)|apply learned_extends|].
    assert (Permit : permission a k op = Some None)
      by exact (thread_permission _ _ op _ _ Read Thread).
    unfold local_transfer. rewrite Permit. reflexivity.
  - apply drop_register. exact Empty.
Qed.

Lemma thread_update regname r name src :
  holds_thread k regname r -> spells name src ->
  segment a code cx table pc k [ins "mov" "q" [reg name;mem thread_top_frame regname]]
    [Some k] (Some k).
Proof.
  intros Thread Reg. apply segment_next.
  set (op := Ordinary (IStore S64 src (mkAddress r thread_top_frame))).
  eapply explain_less.
  - eapply (explain_instruction a code cx pc k k _ op);
      [exact (decode_top _ _ _ _ (proj1 Thread) Reg)|apply learned_extends|].
    assert (Permit : permission a k op = Some None)
      by exact (thread_permission _ _ op _ _ Write Thread).
    unfold local_transfer. rewrite Permit. reflexivity.
  - apply knowledge_order. split; [split|apply incl_refl].
    + intros q o Eq. exact Eq.
    + intros d o Hit. exact Hit.
Qed.

End Thread.


(** ## Writing the header

    The header stores a parent pointer and a source
    location. A poll updates just the source location.
    Both paths leave the saved registers and the
    incoming arguments available. *)

Definition header_available rc k :=
  base_known k /\ (forall delta, delta = 0 \/ delta = 8 ->
    clear_word k (header_offset rc delta)).

Lemma initial_header rc n k :
  frame_ready rc n -> base_known k -> slots (words k) = frame_slots rc ->
  header_available rc k.
Proof.
  intros Ready Base Slots. split; [exact Base|]. intros delta Which.
  unfold clear_word. rewrite Slots. exact (header_clear _ _ _ Ready Which).
Qed.

Definition header_origin cx name :=
  [ins "lea" "q" [rip (origin_label (cx_name cx) "c"); reg name];
   ins "mov" "q" [reg name;mem (eight - cx_base cx) "rbp"]].

Lemma write_origin a code table rc n k name r :
  active_frame a rc n -> header_available rc k ->
  spells name r -> known_reg (words k) r = None ->
  sequence_ok a code (rc_cx rc) table k (header_origin (rc_cx rc) name)
    [Some k;Some k] (Some k).
Proof.
  intros Active [Base Clear] Reg Empty. unfold header_origin.
  eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
  - intro pc. exact (scratch_origin _ _ _ _ _ _ _ _ _ Reg Empty).
  - apply sequence_one; [exact I|]. intro pc.
    replace (eight - cx_base (rc_cx rc)) with (- header_offset rc 8)
      by (unfold eight, header_offset; lia).
    exact (scratch_write _ _ _ _ _ _ _ _ _ Base (header_range _ _ _ _ Active (or_intror eq_refl))
      Reg (Clear _ (or_intror eq_refl))).
Qed.

Definition header_lines cx thread scratch :=
  [ins "mov" "q" [mem thread_top_frame thread;reg scratch];
   ins "mov" "q" [reg scratch;mem (- cx_base cx) "rbp"]] ++
  header_origin cx scratch ++
  [ins "lea" "q" [mem (- cx_base cx) "rbp";reg scratch];
   ins "mov" "q" [reg scratch;mem thread_top_frame thread]].

Lemma base_range a rc n :
  active_frame a rc n -> fits_stack a (cx_base (rc_cx rc)).
Proof.
  intro Active. pose proof (header_range _ _ _ 0 Active (or_introl eq_refl)) as Fits.
  unfold header_offset in Fits. now rewrite Z.sub_0_r in Fits.
Qed.

Theorem link_header a code table rc n k thread r name temp :
  active_frame a rc n -> header_available rc k -> holds_thread k thread r ->
  spells name temp -> known_reg (words k) temp = None ->
  sequence_ok a code (rc_cx rc) table k (header_lines (rc_cx rc) thread name)
    (repeat (Some k) 6) (Some k).
Proof.
  intros Active Header Thread Reg Empty.
  pose proof (base_range _ _ _ Active) as Fits.
  unfold header_lines. cbn [app repeat].
  eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
  - intro pc. exact (thread_parent _ _ _ _ _ _ _ _ _ _ Thread Reg Empty).
  - eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
    + intro pc. refine (scratch_write _ _ _ _ _ _ _ _ _ (proj1 Header) Fits Reg _).
      pose proof (proj2 Header 0 (or_introl eq_refl)) as Clear.
      unfold header_offset in Clear. now rewrite Z.sub_0_r in Clear.
    + refine (sequence_join _ _ _ _ _ _ _ _ _ _ _
        (write_origin _ _ _ _ _ _ _ _ Active Header Reg Empty) _).
      eapply (sequence_cons _ _ _ _ _ _ k); [exact I| |].
      * intro pc. exact (scratch_frame _ _ _ _ _ _ _ _ _ (proj2 (proj2 Fits)) Reg Empty).
      * apply sequence_one; [exact I|]. intro pc.
        exact (thread_update _ _ _ _ _ _ _ _ _ _ Thread Reg).
Qed.
