(** The adapter links its private frames below the public entry point.
    The collector still uses the public stack limit when it scans the
    auxiliary arrays. We keep these two stack boundaries separate. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64AuditCompiler Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectFile SelectStack SelectCall SelectDriver SelectInv SelectResult
  SelectRetained SelectProjection SelectRuntime SelectLiveness OpenIR OpenLocated OpenReplay SelectImportRoots
  SelectImportResult SelectImportExit SelectImportFrame SelectThunkExit SelectFree SelectFreeStep SelectFreeHeap SelectFreeResume.
From Backend Require SelectPointerDemand SelectLibraryLocals SelectMap SelectMapKeep SelectMapLocal SelectAuxRow SelectAuxKeep.
Import ListNotations.
Local Open Scope Z_scope.
Lemma helper_callers_by w c outer s u v K K' m m' name : tls u = tls (call_machine c) ->
  stack u <= stack s + 8 -> top_link u u = top_link s s ->
  callers_linked w outer s u -> frame_storage w c name u v -> metadata_kept w u v ->
  hole_at w name u = None ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    K' b /\ exists next, object_region b (m_regions m') = Some next) ->
  stack u <= stack (call_machine c)+8 -> let h := top_link u u in
  SelectMap.slot_words w K m u h (word_at u (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K m u h (word_at u (h+8)) ->
  callers_linked w outer s v /\ SelectMap.slot_words w K' m' v h (word_at v (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K' m' v h (word_at v (h+8)).
Proof.
  intros TLS Step Head Old Storage Meta Hole More Low head [Words Rows]. unfold callers_linked in *.
  rewrite <- Head in Old |- *. fold head in Old |- *.
  unfold frame_storage in Storage. rewrite <- TLS in Storage. destruct Storage as [Storage Arrays].
  rewrite SelectAuxRow.mapped_rows in Rows |- *.
  assert (Word : forall p o, frame_chain u head (word_at u (head+8)) p o ->
    word_at v p = word_at u p /\ word_at v (p+8) = word_at u (p+8)).
  { intros p o Path. pose proof (proj1 (Old _ _ Path)) as Above.
    destruct (Storage _ _ _ Path ltac:(lia)) as [[A _] [B _]]. split; [exact A|].
    rewrite Hole in B. assert (Miss : None <> Some (head+8)) by (intro Bad; discriminate Bad).
    exact (proj1 (B (or_intror Miss))). }
  assert (Lift : forall p o, frame_chain v head (word_at v (head+8)) p o ->
    frame_chain u head (word_at u (head+8)) p o).
  { intros p o C. induction C as [NZ|p o C IH NZ].
    - pose proof (current u head (word_at u (head+8)) NZ) as First.
      rewrite (proj2 (Word _ _ First)). exact First.
    - rewrite (proj1 (Word _ _ IH)) in NZ. pose proof (parent _ _ _ _ _ IH NZ) as Next.
      rewrite (proj1 (Word _ _ IH)), (proj2 (Word _ _ Next)). exact Next. }
  split; [|split]; intros p o Path; pose proof (Lift _ _ Path) as Prior;
    destruct (Old _ _ Prior) as (Above & Away & Listed & Node);
    destruct (SelectMapKeep.counts_kept _ _ _ _ Meta Listed) as (Eq & _ & Counts).
  - split; [exact Above|]. split; [exact Away|]. split; [now rewrite Eq|now rewrite (proj1 (Word _ _ Prior))].
  - intros i I. unfold ordinary in I. rewrite Eq,(proj1 (Counts 16 ltac:(auto))),
      (proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))) in I.
    rewrite (proj1 (proj2 (proj2 (Storage _ _ _ Prior ltac:(lia))) Listed i I)).
    eapply SelectMapKeep.classified_more; [exact Meta|exact More|exact (Words _ _ Prior i I)].
  - destruct (Rows _ _ Prior) as [Bound Slots]. unfold SelectAuxRow.array_row,aux_index.
    rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
    split; [exact Bound|]. intros i I. pose proof (Slots i I) as Slot.
    destruct (SelectAuxRow.same_array _ _ _ _ _ _ _ _ _ Meta (proj1 (Counts 16 ltac:(auto))) Slot) as (Good & Safe & Items).
    { intros q Q. apply (Arrays _ _ Prior ltac:(lia) Listed).
      - exists i. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [exact Low|exact (proj1 Slot)]|exact Q].
      - rewrite TLS. exact (proj1 (proj1 (proj2 Slot) q Q)). }
    split; [exact Good|]. split; [exact Safe|]. cbn zeta. intros NZ j J.
    eapply SelectMapKeep.classified_more; [intros; now split|exact More|exact (Items NZ j J)].
Qed.
