(** We prove that the epilogue restores the caller's
    registers. Some registers were never assigned a
    save slot. Others recover their original values
    from the slots that the prologue filled. Both
    cases meet the same return convention. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Reloading saved registers

    The stores and the reloads use the same list of
    offsets. Each reload adds the original value of
    one register to the row for the next instruction. *)

Fixpoint restoring_frame rc (done : list hreg) :=
  match done with
  | [] => frame_state rc
  | h :: rest => track_register (restoring_frame rc rest)
      (home_register h) (Some (Origin (home_register h) 0))
  end.

Fixpoint restore_rows rc done (waiting : list (hreg * Z)) :=
  match waiting with
  | [] => []
  | (h,_) :: tail => Some (restoring_frame rc done) :: restore_rows rc (h :: done) tail
  end.

Lemma restoring_slots rc done :
  slots (words (restoring_frame rc done)) = frame_slots rc.
Proof. induction done; [reflexivity|exact IHdone]. Qed.

Lemma restoring_base rc done : base_known (restoring_frame rc done).
Proof.
  unfold base_known. induction done as [|h done IH]; [reflexivity|].
  cbn [restoring_frame]. rewrite track_other; [exact IH|destruct h; discriminate].
Qed.

Lemma restore_one a code table rc n done h d pc :
  active_frame a rc n -> In (h,d) (rc_saves rc) ->
  let k := restoring_frame rc done in
  segment a code (rc_cx rc) table pc k [save_restore_line (h,d)] [Some k]
    (Some (restoring_frame rc (h :: done))).
Proof.
  intros Active Member k. pose proof (active_ready _ _ _ Active) as Ready.
  pose proof (active_range _ _ _ _ Active (proj1 (save_bounds _ _ Ready _ _ Member))) as Fits.
  pose proof (stack_read a code (rc_cx rc) table pc k d _ _
    (restoring_base _ _) Fits (home_spelling h)) as Step.
  assert (OriginAt : known_slot (words k) (stack_position d) = Some (Origin (home_register h) 0)).
  { unfold k.
    unfold known_slot. rewrite restoring_slots. exact (lookup_save _ _ _ _ Ready Member). }
  now rewrite OriginAt in Step.
Qed.

Lemma restored_home rc done h :
  hreg_callee_saved h = true ->
  (saved_register rc h -> In h done) ->
  known_reg (words (restoring_frame rc done)) (home_register h) = Some (Origin (home_register h) 0).
Proof.
  intro Callee. induction done as [|r done IH]; intro Supplied.
  - exact (borrowed_home _ _ Callee Supplied).
  - cbn [restoring_frame].
    destruct (gpr_eqb (home_register h) (home_register r)) eqn:Same.
    + apply gpr_eqb_eq in Same. rewrite Same. apply track_own.
    + rewrite track_other.
      * apply IH. intro Saved. destruct (Supplied Saved) as [->|Here]; [|exact Here].
        now rewrite gpr_eqb_refl in Same.
      * intro Eq. now rewrite Eq, gpr_eqb_refl in Same.
Qed.

Definition before_leave rc :=
  Knowledge (Facts (fun r => match r with
    | RBP => Some (Origin RSP (-8))
    | RBX | R12 | R13 | R14 | R15 => Some (Origin r 0)
    | _ => None
    end) (frame_slots rc)) [].

Lemma registers_ready rc done :
  incl (map fst (rc_saves rc)) done ->
  weaker (restoring_frame rc done) (before_leave rc) = true.
Proof.
  intro Complete. apply knowledge_order. split; [split|intros c; contradiction].
  - assert (Ready : forall h, hreg_callee_saved h = true ->
       known_reg (words (restoring_frame rc done)) (home_register h) =
         Some (Origin (home_register h) 0)).
    { intros h H. apply restored_home; [exact H|apply Complete]. }
    intros r o Eq. destruct r; try discriminate; injection Eq as <-.
    + exact (Ready HRbx eq_refl).
    + exact (restoring_base _ _).
    + exact (Ready HR12 eq_refl).
    + exact (Ready HR13 eq_refl).
    + exact (Ready HR14 eq_refl).
    + exact (Ready HR15 eq_refl).
  - intros d o Hit. rewrite restoring_slots. exact Hit.
Qed.


Theorem restore_registers a code table rc n done waiting :
  active_frame a rc n -> incl waiting (rc_saves rc) ->
  incl (map fst (rc_saves rc)) (done ++ map fst waiting) ->
  sequence_ok a code (rc_cx rc) table (restoring_frame rc done)
    (callee_save_restores waiting) (restore_rows rc done waiting)
    (Some (before_leave rc)).
Proof.
  intro Active. revert done. induction waiting as [|[h d] waiting IH]; intros done Included All.
  - cbn [map] in All. rewrite app_nil_r in All.
    eapply sequence_weaken; [apply sequence_nil|now apply registers_ready].
  - cbn [callee_save_restores map restore_rows].
    eapply (sequence_cons _ _ _ _ _ _ (restoring_frame rc (h :: done))); [exact I| |].
    + intro pc. exact (restore_one _ _ _ _ _ _ _ _ _ Active (Included _ (or_introl eq_refl))).
    + apply IH.
      * intros x Here. apply Included. now right.
      * intros x Member. specialize (All _ Member). apply in_app_or in All as [Earlier|[<-|Later]].
        -- apply in_or_app. left. now right.
        -- now left.
        -- apply in_or_app. now right.
Qed.

(** ## Leaving the frame

    The leave instruction reads the original frame
    pointer from the saved word at offset zero. The
    stack pointer is then back at the return address.
    This makes the return check independent of the
    size and contents of the old frame. *)

Definition before_return :=
  Knowledge (Facts (fun r => match r with
    | RSP | RBP | RBX | R12 | R13 | R14 | R15 => Some (Origin r 0)
    | _ => None
    end) []) [].

Lemma caller_frame rc n :
  frame_ready rc n -> saved_frame (before_leave rc) = Some (Origin RBP 0).
Proof.
  intro Ready.
  change (known_slot (words (before_leave rc)) (stack_position 0) = Some (Origin RBP 0)).
  apply slot_lookup; [exact (frame_slots_unique _ _ Ready)|right; now left].
Qed.

Lemma leave_permission a rc :
  8 <= stack_depth a -> permission a (before_leave rc) Leave = Some None.
Proof.
  intro Depth. change (allow_frame a (-8) 8 Read = Some None).
  unfold allow_frame. assert (Bound : (-stack_depth a <=? -8) = true) by (apply Z.leb_le; lia).
  now rewrite Bound.
Qed.

Lemma frame_leave a code table rc n pc :
  active_frame a rc n ->
  segment a code (rc_cx rc) table pc (before_leave rc) [ins0 "leave" []]
    [Some (before_leave rc)] (Some before_return).
Proof.
  intro Active. pose proof (proj1 (reserve_stack _ _ _ Active)) as Depth.
  eapply segment_next, explain_less.
  - eapply (explain_instruction _ _ _ _ _ _ _ Leave); [reflexivity|apply learned_extends|].
    unfold local_transfer. rewrite (leave_permission _ _ Depth). reflexivity.
  - cbn [option_map recover_frame]. rewrite (caller_frame _ _ (active_ready _ _ _ Active)).
    apply knowledge_order. split; [split|intros c; contradiction].
    + intros r o Eq. destruct r; try discriminate; exact Eq.
    + intros d o. contradiction.
Qed.

Lemma checked_return a code cx table pc :
  8 <= stack_depth a ->
  segment a code cx table pc before_return [ins0 "ret" []] [Some before_return] None.
Proof.
  intro Depth. assert (Permit : permission a before_return Return = Some None).
  { change (allow_frame a 0 8 Read = Some None). unfold allow_frame.
    assert (Bound : (-stack_depth a <=? 0) = true) by (apply Z.leb_le; lia).
    now rewrite Bound. }
  eapply segment_stop. eapply (explain_instruction _ _ _ _ _ _ _ Return);
    [reflexivity|apply learned_extends|].
  unfold local_transfer. rewrite Permit. reflexivity.
Qed.

Definition leave_rows rc := restore_rows rc [] (rc_saves rc) ++
  [Some (before_leave rc);Some before_return].

Theorem return_sequence a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc) (rleave_ret rc) (leave_rows rc) None.
Proof.
  intro Active. unfold rleave_ret, leave_rows.
  eapply sequence_join.
  - exact (restore_registers _ _ _ _ _ [] _ Active (incl_refl _) (incl_refl _)).
  - unfold leave_ret. eapply (sequence_cons _ _ _ _ _ _ before_return); [exact I| |].
    + intro pc. exact (frame_leave _ _ _ _ _ _ Active).
    + apply sequence_one; [exact I|]. intro pc. apply checked_return. exact (proj1 (reserve_stack _ _ _ Active)).
Qed.
