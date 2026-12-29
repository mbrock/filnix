(** A [[flight]] with no donor writes zero into its [[lower]] slot.
    The processor clears RCX before the store, leaving the address
    in RAX intact even when the result needs a spill slot. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectLet SelectCompare SelectALU SelectSpill SelectStack SelectCarry SelectDivide
  SelectDriver SelectOffset SelectLoadForm SelectLoad SelectFlightInputs.
From Backend Require Amd64EmitFusion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma zero_trace {rt code} (a : addresses rt code) c lo l pm rc s st u d dest (literal : bool) :
  within c s -> body pm rc s st u -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest -> slot_ok rc s u dest ->
  trace a c lo l ((if literal then [ins "mov" "q" [imm 0;reg "rcx"]] else [ins "xor" "l" [reg "ecx";reg "ecx"]])
    ++ slot_store (rc_cx rc) "rcx" (KLower (KTmp d))) u
    (fun v => exists mid, changes st mid (HSlot dest) /\ mid (HSlot dest) = CCap CNone /\
      body pm rc s mid v /\ carried s u v dest /\ contents s v dest = 0).
Proof.
  intros Bounds Body Dst Dest. unfold slot_store,with_slot. rewrite Dst.
  eapply trace_app with (mid:=fun t => bytes t = bytes u /\ mapped t = mapped u /\ get_reg S64 RCX t = 0 /\
    forall r, r <> RCX -> get_reg S64 r t = get_reg S64 r u).
  - destruct literal.
    { eapply trace_move; [exact (immediate a c lo l u "mov" "q" "rcx" false 0 RCX (or_introl eq_refl) eq_refl)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros r Ne. exact (get_set_reg_other S64 S64 RCX r 0 u Ne). }
    eapply trace_ordinary with (insts:=[IBinary BXor S32 (SReg RCX) RCX]); [repeat constructor|].
    intros out Run. destruct (runs_cons_inv _ _ _ _ Run) as (h & [(v & Step & End)|(fault & Bad & _) ]); [|discriminate].
    destruct (final_step Toggle true (SReg RCX) RCX u h) as [eff Eq].
    cbn [instruction_for width answer source_value] in Eq. rewrite Z.lxor_nilpotent in Eq.
    rewrite Eq in Step. injection Step as <-. eexists. split; [exact (runs_nil_inv _ _ End)|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros r Ne. exact (get_set_reg_other S64 S32 RCX r 0 u Ne).
  - intros t (Bytes & Map & Zero & Reg).
    assert (Rep : body pm rc s st t).
    { eapply preserve_body; [|exact Body]. split; [exact Bytes|]. split; [exact Map|].
      intros r [->|[->|[hr ->]]] _; apply Reg; try discriminate. destruct hr; discriminate. }
    pose proof (save_slot a c lo l s Bounds rc t dest "rcx" RCX eq_refl (slot_still rc s u t dest Map Dest)
      (proj1 (body_frame _ _ _ _ _ Rep))) as Store. rewrite Zero in Store.
    eapply trace_move; [exact Store|]. destruct (replace_cell st (HSlot dest) (CCap CNone)) as (mid & Other & New).
    exists mid. split; [exact Other|]. split; [exact New|]. split.
    + eapply spill; [exact Rep|exact Other| |exact (slot_range _ _ _ _ Dest)|
        exact (slot_align _ _ _ _ Dest)|exact (slot_clear _ _ _ _ Dest)]. now rewrite New.
    + split; [constructor|].
      * exact Map.
      * intros p Outside. cbn [set_bytes bytes]. rewrite Bytes. exact (private_slot _ _ _ _ 0 Dest (body_frame _ _ _ _ _ Body) p Outside).
      * exact Reg.
      * intros off Ne Al. rewrite (spill_other s t dest _ off Ne Al (slot_align _ _ _ _ Dest)). unfold contents. now rewrite Bytes.
      * unfold contents. cbn [set_bytes bytes]. now rewrite read_write_at_same.
Qed.

Definition donor_ok item lw := match lw with
  | LowerOf (Tmp n) => kept item n && temp item n P &&
      match slot (rc_cx (context item)) (KLower (KTmp n)) with Some _ => true | None => false end
  | LowerNone | LowerOf (Const _) => true
  | _ => false end.

(** A copied [[lower]] comes from a live operand. A zero word needs
    no such operand, even if the destination reuses an old slot. *)
Lemma lower_trace {rt code} (a : addresses rt code) c lo l item s st u ge d dest t x y lw :
  let rc := context item in let pm := allocated_placement (fn item) (lowered item) rc in
  let i := Flight d (adjust_op t) (adjust_args t x y) lw in
  within c s -> body pm rc s st u -> frame_slots pm rc s u -> operand_reads pm st i ->
  donor_ok item lw = true -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest -> slot_ok rc s u dest ->
  exists cap bits, flight_cap ge (view pm st) lw = Some cap /\
    ((cap = CNone /\ bits = 0) \/ exists n from val, In (n,P) (pm_temps pm) /\ In n (Validate.inst_uses i) /\
      read_temp pm st n P = Some val /\ pm_lower pm n = HSlot from /\ st (HSlot from) = CCap cap /\
      bits = contents s u from) /\
    forall w, body pm rc s st w -> bytes w = bytes u -> mapped w = mapped u ->
    trace a c lo l (carry_lines rc lw d) w (fun v => exists mid, changes st mid (HSlot dest) /\
      mid (HSlot dest) = CCap cap /\ body pm rc s mid v /\ carried s w v dest /\ contents s v dest = bits).
Proof.
  intros rc pm i Bounds Rep Free Reads Ok Dst Dest. destruct lw as [|[n|z|g]]; try discriminate.
  - exists CNone,0. split; [reflexivity|]. split; [left;auto|]. intros w Body _ Map.
    exact (zero_trace a c lo l pm rc s st w d dest false Bounds Body Dst (slot_still _ _ _ _ _ Map Dest)).
  - cbn [donor_ok] in Ok. fold rc in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[Kn N] Slot].
    destruct (slot _ _) as [from|] eqn:Src; [|discriminate].
    assert (Use : In n (Validate.inst_uses i)).
    { apply Amd64EmitFusion.value_names. apply in_or_app. right. now left. }
    pose proof (temp_member _ _ _ N) as InN. destruct (Reads n P Use InN) as (val & _ & Read & _).
    destruct (donor item s u st i Rep Free Reads ge n from Kn N Src Use) as (cap & Cap & Source & From & Cell & Root).
    exists cap,(contents s u from). split; [exact Cap|]. split; [right; exists n,from,val; auto 8|].
    intros w Body Bytes Map. assert (Eq : contents s w from = contents s u from) by (unfold contents; now rewrite Bytes).
    rewrite <- Eq in Root |- *.
    destruct (carry_trace a c lo l pm rc s st w n d from dest cap Bounds Body Src Dst
      (slot_still _ _ _ _ _ Map From) (slot_still _ _ _ _ _ Map Dest) Cell Root) as (mid & v & Run & Post).
    rewrite <- (app_nil_r (carry_lines _ _ _)). eapply trace_app; [exact Run|]. intros v' <-. now exists mid.
  - exists CNone,0. split; [reflexivity|]. split; [left;auto|]. intros w Body _ Map.
    exact (zero_trace a c lo l pm rc s st w d dest true Bounds Body Dst (slot_still _ _ _ _ _ Map Dest)).
Qed.
