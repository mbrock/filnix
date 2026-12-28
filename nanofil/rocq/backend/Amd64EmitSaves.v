(** We prove that the emitted saves protect the
    caller's register values and the thread pointer.
    The register allocator chooses which callee-saved
    registers the function needs. The proof follows
    its list in the order the emitter uses. *)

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
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Adding the next save

    The save slots do not overlap one another. Each
    store leaves the incoming registers intact, so
    the instruction can still read the original word. *)

Fixpoint save_rows rc done waiting :=
  match waiting with
  | [] => []
  | hd :: tail => Some (saving_frame rc done) :: save_rows rc (done ++ [hd]) tail
  end.

Lemma next_save_clear rc n done h d rest :
  frame_ready rc n -> rc_saves rc = done ++ (h,d) :: rest ->
  frame_word (rc_cx rc) d /\ clear_word (saving_frame rc done) d.
Proof.
  intros Ready All.
  assert (Member : In (h,d) (rc_saves rc)).
  { rewrite All. apply in_or_app. right. now left. }
  destruct (save_bounds _ _ Ready _ _ Member) as [Bounds _].
  split; [exact Bounds|].
  refine (save_is_clear _ _ _ Ready Bounds done _ _).
  - rewrite All. apply incl_appl, incl_refl.
  - intros r Hit. pose proof (save_unique _ _ Ready) as Unique.
    rewrite All, map_app in Unique. cbn [map snd] in Unique.
    apply NoDup_remove_2 in Unique. apply Unique. apply in_or_app. left.
    apply in_map_iff. exists (r,d). now split.
Qed.

Lemma add_saved rc done h d :
  weaker (saved_word (saving_frame rc done) d (Origin (home_register h) 0))
    (saving_frame rc (done ++ [(h,d)])) = true.
Proof.
  apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Eq. exact Eq.
  - intros off o At. cbn [saving_frame saved_word words slots] in *. unfold callee_slots in At |- *.
    rewrite map_app in At. destruct At as [Frame|Hit]; [right; now left|].
    apply in_app_or in Hit as [Earlier|[Last|[]]]; [right; now right|now left].
Qed.

Theorem saving_registers a code table rc n done waiting :
  active_frame a rc n -> rc_saves rc = done ++ waiting ->
  sequence_ok a code (rc_cx rc) table (saving_frame rc done)
    (callee_save_stores waiting) (save_rows rc done waiting)
    (Some (saving_frame rc (rc_saves rc))).
Proof.
  intro Active. revert done. induction waiting as [|[h d] rest IH]; intros done All.
  - rewrite app_nil_r in All. subst done. apply sequence_nil.
  - destruct (next_save_clear _ _ _ _ _ _ (active_ready _ _ _ Active) All)
      as [Bounds Clear].
    cbn [callee_save_stores map save_rows].
    eapply (sequence_cons _ _ _ _ _ _ (saving_frame rc (done ++ [(h,d)]))); [exact I| |].
    + intro pc. eapply segment_weaken; [|apply add_saved].
      apply (saved_write _ _ _ _ _ _ _ _ (home_register h)).
      * reflexivity.
      * exact (active_range _ _ _ _ Active Bounds).
      * apply home_spelling.
      * destruct h; reflexivity.
      * exact Clear.
    + apply IH. now rewrite <- app_assoc.
Qed.


(** ## Saving the thread

    The final store uses the slot assigned to the
    thread pointer. It establishes all the words that
    the exit code and the failure handlers rely on.
    The arguments still occupy their incoming registers. *)

Definition incoming_frame rc :=
  Knowledge (Facts (entry_register rc) (frame_slots rc)) [].

Lemma incoming_base rc : base_known (incoming_frame rc).
Proof. reflexivity. Qed.

Lemma incoming_supplies rc :
  weaker (incoming_frame rc) (frame_state rc) = true.
Proof.
  apply knowledge_order. split; [split|apply incl_refl].
  - intros r o Eq. change (entry_register rc r = Some o).
    change (frame_register rc r = Some o) in Eq.
    destruct r; cbn [frame_register as_home entry_register] in *; try discriminate; try exact Eq.
    all: match goal with
    | Eq : (if ?b then _ else _) = _ |- _ => destruct b; [exact Eq|discriminate]
    end.
  - intros d o Hit. exact Hit.
Qed.

Lemma store_thread a code table rc n :
  active_frame a rc n ->
  let k := saving_frame rc (rc_saves rc) in
  sequence_ok a code (rc_cx rc) table k (slot_store (rc_cx rc) "rdi" KThread)
    [Some k] (Some (incoming_frame rc)).
Proof.
  intros Active k. pose proof (active_ready _ _ _ Active) as Ready.
  unfold slot_store, with_slot. rewrite (thread_at _ _ Ready).
  apply sequence_one; [exact I|]. intro pc.
  exact (saved_write a code (rc_cx rc) table pc k _ "rdi" RDI (Origin RDI 0)
     eq_refl (thread_range _ _ _ Active) eq_refl eq_refl (thread_is_clear _ _ Ready)).
Qed.

Definition reservation_lines rc :=
  setup_lines rc ++ callee_save_stores (rc_saves rc) ++ slot_store (rc_cx rc) "rdi" KThread.

Definition reservation_rows rc :=
  setup_rows rc ++ save_rows rc [] (rc_saves rc) ++ [Some (saving_frame rc (rc_saves rc))].

Theorem reserve_frame a code table rc n :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table starts (reservation_lines rc) (reservation_rows rc)
    (Some (incoming_frame rc)).
Proof.
  intro Active. unfold reservation_lines, reservation_rows.
  eapply sequence_join; [exact (setup_frame _ _ _ _ _ Active)|].
  eapply sequence_join.
  - exact (saving_registers _ _ _ _ _ [] _ Active eq_refl).
  - exact (store_thread _ _ _ _ _ Active).
Qed.
