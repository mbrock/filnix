(** The thunk saves the caller's registers below its return address.
    The library can write below the thunk and in the freed object's
    header. Neither write can reach the saved registers or the caller's
    [[root]] slots. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64AuditCompiler Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectFile SelectStack SelectCall SelectDriver SelectInv SelectResult
  SelectRetained SelectProjection SelectRuntime SelectLiveness OpenIR OpenLocated OpenReplay SelectImportRoots
  SelectImportResult SelectImportExit SelectImportFrame SelectThunkExit SelectFree SelectFreeStep SelectFreeHeap SelectFreeResume.
From Backend Require SelectPointerDemand SelectLibraryLocals SelectMap SelectMapKeep SelectMapLocal SelectAuxRow SelectAuxKeep.
Import ListNotations.
Local Open Scope Z_scope.

Lemma no_hole w u : hole_at w implementation u = None.
Proof. vm_compute. reflexivity. Qed.

(** An adapter links its private frames below the public entry point.
    The collector still uses the public stack limit when it scans the
    auxiliary arrays. We keep these two stack boundaries separate. *)
Lemma helper_callers_by w c outer s u v (K K' : tracked) m m' name : tls u = tls (call_machine c) ->
  stack u <= stack s + 8 -> top_link u u = top_link s s ->
  callers_linked w outer s u -> frame_storage w c name u v -> metadata_kept w u v ->
  hole_at w name u = None ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    K' b /\ exists next, object_region b (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) ->
  stack u <= stack (call_machine c)+8 -> let h := top_link u u in
  SelectMap.slot_words w K m u h (word_at u (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K m u h (word_at u (h+8)) ->
  callers_linked w outer s v /\ SelectMap.slot_words w K' m' v h (word_at v (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K' m' v h (word_at v (h+8)).
Proof.
  intros TLS Step Head Old Storage Meta Hole More Handles Low head [Words Rows]. unfold callers_linked in *.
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
    eapply SelectMapKeep.classified_more; [exact Meta|exact More|exact Handles|exact (Words _ _ Prior i I)].
  - destruct (Rows _ _ Prior) as [Bound Slots]. unfold SelectAuxRow.array_row,aux_index.
    rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),(proj1 (Counts 40 ltac:(auto))).
    split; [exact Bound|]. intros i I. pose proof (Slots i I) as Slot.
    destruct (SelectAuxRow.same_array _ _ _ _ _ _ _ _ _ Meta (proj1 (Counts 16 ltac:(auto))) Slot) as (Good & Safe & Items).
    { intros q Q. apply (Arrays _ _ Prior ltac:(lia) Listed).
      - exists i. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [exact Low|exact (proj1 Slot)]|exact Q].
      - rewrite TLS. exact (proj1 (proj1 (proj2 Slot) q Q)). }
    split; [exact Good|]. split; [exact Safe|]. cbn zeta. intros NZ j J.
    eapply SelectMapKeep.classified_more; [intros; now split|exact More|exact Handles|exact (Items NZ j J)].
Qed.

(** An indirect call records the frame chain after pushing its return
    address. The helper receives the state before that push, so its
    stack can start one word higher than the recorded stack. *)
Lemma helper_callers w c s u v (K K' : tracked) m m' name : tls u = tls (call_machine c) ->
  stack u <= stack s + 8 -> top_link u u = top_link s s ->
  callers_linked w (call_machine c) s u -> frame_storage w c name u v -> metadata_kept w u v ->
  hole_at w name u = None ->
  (forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    K' b /\ exists next, object_region b (m_regions m') = Some next) ->
  (forall k i, handles K k i -> handles K' k i) ->
  stack u <= stack (call_machine c)+8 -> let h := top_link u u in
  SelectMap.slot_words w K m u h (word_at u (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K m u h (word_at u (h+8)) ->
  callers_linked w (call_machine c) s v /\ SelectMap.slot_words w K' m' v h (word_at v (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K' m' v h (word_at v (h+8)).
Proof. exact (helper_callers_by w c (call_machine c) s u v K K' m m' name). Qed.

(** Free keeps a region for each object. The argument promotion
    helper uses the same proof when it adds a new region. *)
Lemma free_callers w c s u v K m m' ptr : tls u = tls (call_machine c) ->
  stack u <= stack s + 8 -> top_link u u = top_link s s ->
  callers_linked w (call_machine c) s u -> frame_storage w c implementation u v -> metadata_kept w u v ->
  free_res (WPtr ptr) m = Some (ok,m') ->
  stack u <= stack (call_machine c)+8 -> let h := top_link u u in
  SelectMap.slot_words w K m u h (word_at u (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K m u h (word_at u (h+8)) ->
  callers_linked w (call_machine c) s v /\ SelectMap.slot_words w K m' v h (word_at v (h+8)) /\ SelectMap.mapped_aux w (call_machine c) K m' v h (word_at v (h+8)).
Proof.
  intros TLS Step Head Old Storage Meta Free.
  refine (helper_callers w c s u v K K m m' _ TLS Step Head Old Storage Meta (no_hole w u) _ (fun _ _ X => X)).
  intros b obj Keep Found. split; [exact Keep|].
  destruct (region_after _ _ _ _ _ Free Found) as [Same|(_ & _ & Changed)]; eauto.
Qed.

Theorem free_exit {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge c l site src p u v entry parent before
    pl rc ls K ro arrays pc :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let links := frame_link rc parent :: ls in
  program_ok md ge -> SelectRuntime.ready w md c -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> local_objects f = [] -> call_at l site -> site_result site = CVoid -> invocation md ge l site src p ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 = get_reg S64 RBP entry - depth rc ->
  thunk_saves entry u -> tls u = tls base -> top_link base u = top_link entry entry ->
  chain md base (waiting_calls l site) entry u links -> callers_linked w base u u -> backed c u ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro -> Forall2 (waiting w md K (lc_mem l) ro u) (waiting_calls l site) links -> retained_on w md c l u K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) u ->
  lock_state w (bytes u) (tls base) = released -> offered w c K (lc_mem l) ro arrays u p ->
  returns w c K (lc_mem l) ro arrays u p v ->
  saved_words entry v /\ back_at (allow_locals:=allow_locals) (result:=result) w md os a ge c parent rc (SelectImportLane.General (Plain None)) 0 pc l site (unwind entry v).
Proof.
  intros base f links Program Ready Reach Replay Control Objects At Void Site Plan Ctx Framed NZ State Map Suspended SP Saves
    TLS Head Chain Linked Back Frames All Heap [Pages Words] Lock Offer (m & Free & [Conv Top] & Clear & Map' & Writes & Loan & Held & Hist & Kept).
  pose proof Offer as (Range & _ & Thread & Limit & _ & _ & _ & Home & _ & Image & _).
  pose proof Loan as (_ & Private & _ & _ & Meta & Storage & Bound & _).
  pose proof Suspended as (Tail & _ & Order & Above & Bounds & Thread' & Link & BP & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Parent).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart.
  pose proof Saves as (_ & Low & _). fold base in Range,High,Apart,Parent,Thread,Limit.
  assert (Same : forall x, stack entry - 24 <= x < stack base + 8 -> bytes v x = bytes u x /\ mapped v x = mapped u x).
  { intros x X. split; [|now rewrite Map']. apply Private.
    - apply lent_stack. fold base. lia.
    - fold base. lia.
    - unfold private_byte. rewrite no_hole. let name := eval vm_compute in implementation in change implementation with name.
      change (stack u + 0 <= x /\ True /\ True). split; [lia|auto]. }
  pose proof (registers_kept _ _ _ _ Conv) as Regs.
  split; [apply (saved_after _ _ _ Saves (Regs RBP ltac:(clear; simpl; intuition discriminate))); intros; apply Same; lia|].
  set (t := unwind entry v). destruct (unwind_saved entry u v Saves ltac:(intros r InR; apply Regs; clear -InR; destruct r; simpl in *; intuition discriminate))
    as (Frame & Saved & Stack). fold t in Frame,Saved,Stack.
  assert (Mapped : backed c t) by (change (backed c v); unfold backed; now rewrite Map').
  assert (Bytes : forall x, stack entry + 8 <= x < stack base + 8 -> bytes t x = bytes entry x).
  { intros x X. change (bytes v x = bytes entry x). rewrite (proj1 (Same x ltac:(lia))). exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X). }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  destruct (body_frame _ _ _ _ _ Body) as (Base & Floor & _).
  assert (Done : stack t = get_reg S64 RBP t - depth rc).
  { rewrite Stack,Frame,SP. apply wrap_small. rewrite BP,Base. unfold at_slot in Floor. rewrite <- Floor. apply get_reg_range. }
  assert (ThreadHead : top_link base u = top_link u u) by (unfold top_link; now rewrite TLS).
  rewrite ThreadHead in Words.
  destruct (free_callers w c u u v K _ _ _ TLS ltac:(lia) eq_refl Linked Storage Meta Free ltac:(fold base; lia) Words) as [Still Scan].
  assert (Slots : SelectMap.mapped_slots w base K m t).
  { refine (SelectMapLocal.same_words w K m base v t eq_refl eq_refl _). split.
    - unfold SelectMap.outer_mapped. now rewrite Map'.
    - unfold SelectRuntime.top in Top. rewrite Thread in Top. change (top_link base v = top_link base u) in Top.
      now rewrite Top,ThreadHead. }
  assert (New : callers_linked w base u t).
  { eapply keep_links; [exact Ready|exact Still|intros; now split|intros; reflexivity]. }
  assert (Top' : top_link entry t = top_link entry entry).
  { unfold top_link in Head |- *. unfold SelectRuntime.top in Top. rewrite Thread in Top.
    rewrite Thread',Parent in Head |- *. exact (eq_trans Top Head). }
  pose proof (restored_frame w md os a c l parent before ls pl rc entry u t State Map Mapped Plan Ctx Framed NZ Suspended
    ltac:(intros; apply Bytes; unfold base in *; lia) Frame Top' Saved Done New (eq_trans TLS (eq_sym Parent))
    ltac:(unfold top_link in Head,Link |- *; rewrite Thread',Parent in Head; rewrite Parent in Link |- *; congruence)
    ltac:(unfold limit at 1 in Limit; rewrite TLS in Limit; exact (eq_trans Bound Limit))) as Restored.
  assert (Older : chain md base (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
  destruct Frames as (Prev & Waiting & Images).
  assert (Size : waiting_all w md K m ro t (lc_callers l) ls).
  { refine (SelectPointerDemand.waiting_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ Older (SelectLibraryLocals.free_rows _ _ _ _ _ Free) _ (fun _ _ _ H => H) _).
    - intros lw cap Root. exact (lower_after _ _ _ _ _ t t _ _ p Free ltac:(intros; now split) Root).
    - refine (waiting_change _ _ _ _ _ _ _ _ _ _ _ _ Prev Waiting eq_refl (same_rows _ _) _ _).
      + intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Heap x X) as [A C], (Images x X) as [E G], (Meta x X) as [J L].
        exact (conj (eq_trans J (eq_trans A (eq_sym E))) (eq_trans L (eq_trans C (eq_sym G)))).
      + intros x X. fold base in X. rewrite Bytes by lia. apply Above. pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds). lia. }
  assert (Prefix : helper_prefix c u).
  { pose proof (chain_links _ _ _ _ _ _ Chain) as [Eq [_ Rest]]. unfold helper_prefix. fold base. rewrite Head,Eq.
    pose proof (Bounds (frame_link rc parent + 8) (or_intror (or_intror (conj Framed eq_refl)))).
    split; [lia|]. split; [exact NZ|]. split; [lia|now exists ls]. }
  set (next := resume_at l site m (refresh (lf_store (lc_frame l)) t)).
  destruct (retained_after w md c l next K ro arrays u v p Ready Heap Prefix Free Loan Held Hist Kept) as [After Unlocked].
  destruct (bounds_after _ _ _ _ _ _ _ _ _ Home Image Free (proj1 Replay) (proj1 (proj2 Replay))) as [Fit Empty].
  refine (resume_free w md os a ge c l site src p m t entry parent pl rc ls K ro arrays pc Program Ready Reach Replay Control
    Objects At Void Site Free Fit Empty Plan Ctx Framed Restored Mapped Older Size _
    (retained_change _ _ _ _ _ t _ _ _ Ready After eq_refl ltac:(intros; now split)) Slots (eq_trans Unlocked Lock) Clear).
  intros x cap Slot. destruct (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot) as [X Root].
  change (home_lower w K m ro t (word_at v x) cap). replace (word_at v x) with (word_at u x).
  - exact (lower_after _ _ _ _ _ u t _ _ p Free Meta Root).
  - symmetry. apply read_at_agree. intros i I. apply Same. cbn in I. lia.
Qed.
