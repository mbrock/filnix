(** We prove that the emitted exit sequences pass
    the native checker. Normal and exceptional exits
    restore the thread's top frame when the prologue
    linked a frame. Both return with the caller's
    registers intact. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Reloading the thread pointer

    The slot for the thread contains the original
    argument in RDI. The exit code can reload the
    same word into RSI. A poll uses RDI itself. *)

Definition with_thread k r := track_register k r (Some (Origin RDI 0)).

Lemma reload_thread a code table rc n k name r :
  active_frame a rc n -> base_known k -> spells name r ->
  known_slot (words k) (stack_position (thread_offset rc)) = Some (Origin RDI 0) ->
  sequence_ok a code (rc_cx rc) table k (slot_load (rc_cx rc) KThread name)
    [Some k] (Some (with_thread k r)).
Proof.
  intros Active Base Reg Slot. unfold slot_load, with_slot.
  rewrite (thread_at _ _ (active_ready _ _ _ Active)).
  apply sequence_one; [exact I|]. intro pc.
  pose proof (stack_read a code (rc_cx rc) table pc k _ _ _ Base (thread_range _ _ _ Active) Reg)
    as Step. now rewrite Slot in Step.
Qed.

Definition exit_thread rc := with_thread (frame_state rc) RSI.

Lemma exit_reload a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc)
    (slot_load (rc_cx rc) KThread "rsi") [Some (frame_state rc)] (Some (exit_thread rc)).
Proof.
  intro Active. exact (reload_thread _ _ _ _ _ (frame_state rc) "rsi" RSI Active eq_refl eq_refl
    (lookup_thread _ _ (active_ready _ _ _ Active))).
Qed.

Lemma exit_knows_thread rc : holds_thread (exit_thread rc) "rsi" RSI.
Proof. split; [reflexivity|]. split; [now right|reflexivity]. Qed.

Lemma exit_drops_thread rc : weaker (exit_thread rc) (frame_state rc) = true.
Proof. apply drop_register. reflexivity. Qed.


(** ## Unlinking the frame

    The parent pointer is a word in the frame header.
    The code reads that word and stores it in the
    thread's top frame field. The checked addresses
    are independent of the value of the parent. *)

Definition unlink_rows rc :=
  if rc_framed rc then [Some (frame_state rc);Some (exit_thread rc);Some (exit_thread rc)]
  else [].

Lemma unlink_frame a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc) (rframe_pop rc) (unlink_rows rc)
    (Some (frame_state rc)).
Proof.
  intro Active. unfold rframe_pop, unlink_rows. destruct (rc_framed rc); [|apply sequence_nil].
  unfold frame_pop.
  refine (sequence_join _ _ _ _ _ _ _ _ _ [Some (exit_thread rc);Some (exit_thread rc)] _
    (exit_reload _ _ _ _ _ Active) _).
  eapply sequence_weaken; [|apply exit_drops_thread].
  eapply (sequence_cons _ _ _ _ _ _ (exit_thread rc)); [exact I| |].
  - intro pc. exact (scratch_read a code (rc_cx rc) table pc (exit_thread rc) _ "rdi" RDI
      eq_refl (base_range _ _ _ Active) eq_refl eq_refl).
  - apply sequence_one; [exact I|]. intro pc.
    exact (thread_update _ _ _ _ _ _ _ _ "rdi" RDI (exit_knows_thread _) eq_refl).
Qed.


(** ## Returning a status

    Returning a result in registers uses the low byte
    of RAX for the exception flag. The safety proof
    needs only the fact that writing that flag leaves
    the other registers and saved words untouched. *)

Lemma set_exception a code cx table pc k :
  known_reg (words k) RAX = None ->
  segment a code cx table pc k [ins "mov" "b" [imm 1;reg "al"]] [Some k] (Some k).
Proof.
  intro Empty. apply segment_next.
  eapply explain_less; [|exact (forget_scratch _ _ Empty)].
  apply explain_local. reflexivity.
Qed.

Definition exit_rows rc := unlink_rows rc ++ Some (frame_state rc) :: leave_rows rc.

Theorem successful_exit a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc)
    (rframe_pop rc ++ rsuccess rc Plan.Registers) (exit_rows rc) None.
Proof.
  intro Active. unfold exit_rows.
  eapply sequence_join; [exact (unlink_frame _ _ _ _ _ Active)|].
  cbn [rsuccess]. eapply (sequence_cons _ _ _ _ _ _ (frame_state rc)); [exact I| |].
  - intro pc. apply clear_eax. reflexivity.
  - exact (return_sequence _ _ _ _ _ Active).
Qed.

Theorem exceptional_exit a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table (frame_state rc)
    (rexc_exit_lines rc Plan.Registers) (exit_rows rc) None.
Proof.
  intro Active. unfold rexc_exit_lines, exit_rows.
  eapply sequence_join; [exact (unlink_frame _ _ _ _ _ Active)|].
  cbn [app]. eapply (sequence_cons _ _ _ _ _ _ (frame_state rc)); [exact I| |].
  - intro pc. apply set_exception. reflexivity.
  - exact (return_sequence _ _ _ _ _ Active).
Qed.
