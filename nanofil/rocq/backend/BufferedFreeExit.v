(** The thunk saves the caller's registers below its return address.
    The library can write below the thunk and in the freed object's
    header. Neither write can reach the saved registers or the caller's
    [[root]] slots. *)
From Backend Require BufferedAccess BufferedHistory BufferedBase BufferedFrame BufferedPins FixedSender BufferedRecovery
  SelectPointerDemand SelectLibraryLocals SelectMap SelectMapLocal PacketTransfer History SelectPollStep
  BufferedFreeResume.
From Backend Require Import SelectFootprint.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64AuditCompiler Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectFile SelectStack SelectCall SelectDriver SelectInv SelectResult
  SelectRetained SelectProjection SelectRuntime SelectLiveness OpenIR OpenLocated OpenReplay SelectImportRoots
  SelectImportResult SelectImportExit SelectImportFrame SelectThunkExit SelectFree SelectFreeStep SelectFreeHeap SelectFreeResume.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectFragment SelectFreeExit.

Definition resumed {result : FileCall.exit_contract} {after : lconfig -> Prop} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site t parent rc pc :=
  let lf := lc_frame l in exists m, let next := resume_at l site m (refresh (lf_store lf) t) in
  lstep ge (layout_of md) l next /\ History.paid w (lc_mem l) m /\
  (balance w true c lf (lc_callers l) (lc_mem l) -> balance w true c lf (lc_callers l) m) /\
  after next /\ frame_ready next /\
  fragment result a root ge (layout_of md) (BufferedRecovery.resumed w md os a c root t parent next)
    (rfast_result rc Registers (SelectCall.channel None)) pc next t.

Theorem free_exit {result : FileCall.exit_contract} {after : lconfig -> Prop} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site src p u v entry parent before
    pl rc ls K ro arrays pc :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let links := frame_link rc parent :: ls in
  program_ok md ge -> BufferedAccess.setup w md c root -> BufferedHistory.history md ge l after ->
  frame_ready l -> local_objects f = [] -> call_at l site -> site_result site = CVoid -> invocation md ge l site src p ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> active_frame w md os a root parent l before -> FixedSender.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 = get_reg S64 RBP entry - depth rc ->
  thunk_saves entry u -> tls u = tls base -> top_link base u = top_link entry entry ->
  chain md (call_machine root) (waiting_calls l site) entry u links -> callers_linked w (call_machine root) u u -> FixedSender.backed c u ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ metadata_kept w base before) ->
  Forall2 (waiting w md K (lc_mem l) ro u) (waiting_calls l site) links -> retained_on w md c l u K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) u ->
  lock_state w (bytes u) (tls base) = released -> offered w (PacketTransfer.physical c) K (lc_mem l) ro arrays u p ->
  returns w (PacketTransfer.physical c) K (lc_mem l) ro arrays u p v ->
  saved_words entry v /\ (forall x, BufferedFrame.window c root x -> bytes v x = bytes u x) /\
  resumed (result:=result) (after:=after) w md os a ge c root l site (unwind entry v) parent rc pc.
Proof.
  intros base f links Program Ready History Control Objects At Void Site Plan Ctx Framed NZ State Map Suspended SP Saves
    TLS Head Chain Linked Back Frames All Heap [Pages Words] Lock Offer (m & Free & [Conv Top] & Clear & Map' & Writes & Loan & Held & Hist & Kept).
  pose proof Offer as (Range & _ & Thread & Limit & _ & _ & _ & Home & _ & Image & _).
  pose proof Loan as (_ & Private & _ & _ & Meta & Storage & Bound & _).
  pose proof Suspended as (Tail & _ & Order & Above & Bounds & Thread' & Link & BP & _).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (High & _ & Parent).
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Apart & _).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Less.
  pose proof (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & T & Lim & Head0 & _).
  pose proof (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as Preserve.
  cbn [PacketTransfer.physical call_machine] in Range,Thread,Limit.
  fold base in Less,T,Lim,Head0.
  pose proof Saves as (_ & Low & _). fold base in Range,High,Apart,Parent,Thread,Limit.
  assert (Same : forall x, stack entry - 24 <= x < stack base + 8 -> bytes v x = bytes u x /\ mapped v x = mapped u x).
  { intros x X. split; [|now rewrite Map']. apply Private.
    - apply lent_stack. change (call_machine (PacketTransfer.physical c)) with base. lia.
    - change (call_machine (PacketTransfer.physical c)) with base. lia.
    - unfold private_byte. rewrite no_hole. let name := eval vm_compute in implementation in change implementation with name.
      change (stack u + 0 <= x /\ True /\ True). split; [lia|auto]. }
  pose proof (registers_kept _ _ _ _ Conv) as Regs.
  split; [apply (saved_after _ _ _ Saves (Regs RBP ltac:(clear; simpl; intuition discriminate))); intros; apply Same; lia|].
  split; [intros x X; unfold BufferedFrame.window in X; fold base in X; apply Same; lia|].
  set (t := unwind entry v). destruct (unwind_saved entry u v Saves ltac:(intros r InR; apply Regs; clear -InR; destruct r; simpl in *; intuition discriminate))
    as (Frame & Saved & Stack). fold t in Frame,Saved,Stack.
  assert (Mapped : FixedSender.backed c t) by (change (FixedSender.backed c v); unfold FixedSender.backed; now rewrite Map').
  assert (Bytes : forall x, stack entry + 8 <= x < stack (call_machine root) + 8 -> bytes t x = bytes entry x).
  { intros x X. change (bytes v x = bytes entry x). rewrite (proj1 (Same x ltac:(lia))). exact (suspended_stack _ _ _ _ _ _ _ _ Chain x X). }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  destruct (body_frame _ _ _ _ _ Body) as (Base & Floor & _).
  assert (Done : stack t = get_reg S64 RBP t - depth rc).
  { rewrite Stack,Frame,SP. apply wrap_small. rewrite BP,Base. unfold at_slot in Floor. rewrite <- Floor. apply get_reg_range. }
  assert (ThreadHead : top_link base u = top_link u u) by (unfold top_link; now rewrite TLS).
  rewrite ThreadHead in Words.
  assert (More : forall b obj, K b -> object_region b (m_regions (lc_mem l)) = Some obj ->
    K b /\ exists next, object_region b (m_regions m) = Some next).
  { intros b obj Keep Found. split; [exact Keep|].
    destruct (region_after _ _ _ _ _ Free Found) as [SameRow|(_ & _ & Changed)]; eauto. }
  destruct (SelectFreeExit.helper_callers_by w c (call_machine root) u u v K K (lc_mem l) m implementation TLS ltac:(lia) eq_refl Linked Storage Meta (no_hole _ _) More (fun _ _ H => H) ltac:(fold base; lia) Words) as [Still Scan].
  assert (Slots : SelectMap.mapped_slots w base K m t).
  { refine (SelectMapLocal.same_words w K m base v t eq_refl eq_refl _). split.
    - unfold SelectMap.outer_mapped. now rewrite Map'.
    - unfold SelectRuntime.top in Top. rewrite Thread in Top. change (top_link base v = top_link base u) in Top.
      now rewrite Top,ThreadHead. }
  assert (New : callers_linked w (call_machine root) u t) by exact (SelectPollStep.same_links _ _ _ v t eq_refl Still).
  assert (Top' : top_link entry t = top_link entry entry).
  { unfold top_link in Head |- *. unfold SelectRuntime.top in Top. rewrite Thread in Top.
    rewrite Thread',Parent,T in Head |- *. exact (eq_trans Top Head). }
  pose proof (restored_frame w md os a root l parent before ls pl rc entry u t State (BufferedPins.backing_access _ _ _ _ Ready _ Map) (BufferedPins.backing_access _ _ _ _ Ready _ Mapped) Plan Ctx Framed NZ Suspended
    ltac:(intros; apply Bytes; lia) Frame Top' Saved Done New ltac:(congruence)
    ltac:(unfold top_link in Head,Link |- *; rewrite Thread',Parent,T in Head; rewrite Parent,T in Link |- *; congruence)
    ltac:(rewrite T,Lim; unfold limit at 1 in Limit; rewrite TLS in Limit; exact (eq_trans Bound Limit))) as Restored.
  assert (Older : chain md (call_machine root) (lc_callers l) parent t ls) by (eapply chain_above; [exact Tail|intros; apply Bytes; lia]).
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
    assert (TopEq : top_link (call_machine root) (call_machine root) = top_link base base)
      by (unfold top_link; rewrite T; exact Head0).
    rewrite TopEq in Rest.
    pose proof (Bounds (frame_link rc parent + 8) (or_intror (or_intror (conj Framed eq_refl)))).
    split; [lia|]. split; [exact NZ|]. split; [lia|now exists ls]. }
  set (next := resume_at l site m (refresh (lf_store (lc_frame l)) t)).
  destruct (SelectFreeHeap.retained_after_by w md c (PacketTransfer.physical c) l next K ro arrays u v p Preserve eq_refl Heap Prefix Free Loan Held Hist Kept) as [After Unlocked].
  pose proof (BufferedHistory.regions _ _ _ _ History) as Replay.
  destruct (bounds_after _ _ _ _ _ _ _ _ _ Home Image Free (proj1 Replay) (proj2 Replay)) as [Fit Empty].
  exists m. refine (BufferedFreeResume.resume_free w md os a ge c root l site src p m t entry parent pl rc ls K ro arrays pc Program Ready History Control
    Objects At Void Site Free Fit Empty Plan Ctx Framed Restored Mapped Older Size _
    (retained_change_by _ _ _ _ _ t _ _ _ Preserve After eq_refl ltac:(intros; now split)) Slots (eq_trans Unlocked Lock) Clear).
  intros x cap Slot. destruct (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot) as [X Root].
  change (home_lower w K m ro t (word_at v x) cap). replace (word_at v x) with (word_at u x).
  - exact (lower_after _ _ _ _ _ u t _ _ p Free Meta Root).
  - symmetry. apply read_at_agree. intros i I. apply Same. cbn in I. lia.
Qed.
