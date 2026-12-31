(** The processor writes the new [[lower]] into the current frame.
    Older frames keep their slots, even if the collector must now
    retain an extra header for the pointer it just read. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation LocatedNeed SelectRep SelectFragment
  SelectTerms SelectFile SelectRuntime SelectRetained SelectDriver SelectCompare SelectInv SelectPointerDemand.
From Backend Require Import SelectMap SelectMapKeep Gimso SelectAuxCut SelectMoves.
From Backend Require Import SelectStack.
Import ListNotations.
Local Open Scope Z_scope.

(** A getter can overwrite scratch registers before the two moves.
    We use the store after the call for the machine frame and the
    store before the call for the pointers the IR still needs. *)
Theorem pair_frame_by w md os {rt} (a : addresses rt (output_lines os)) c inner entry f st current out locals cs b ins rest j m fuel
    u v (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) ro arr off lw cap pl rc :
  let pm := lo_place (layout_of md) f in
  let first := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j m fuel in
  validated md -> In (IFunc f) md -> origin_links w rt -> mapped_slots w (call_machine c) K m u ->
  preservation w md c -> stack (call_machine inner) <= stack (call_machine c) ->
  tls (call_machine inner) = tls (call_machine c) ->
  top_link (call_machine c) (call_machine inner) = top_link (call_machine c) (call_machine c) ->
  within c entry -> (tls entry + 24 <= limit entry - stack_slack \/ stack entry + 8 <= tls entry) ->
  active_frame w md os a inner entry (cursor f current locals cs b ins j m fuel) u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  demands w md K m ro u (lc_frame first) (get_reg S64 RBP u) [] -> suspended_demands w md c first u K ro ->
  lock_state w (bytes u) (tls (call_machine c)) = released ->
  SelectRep.active md entry next v -> mapped v = mapped u -> local_bytes entry u v ->
  (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
  (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
  retained_on w md c first u more ro arr -> home_lower w more m ro u lw cap ->
  lower_update rc entry u v st out off lw cap -> result_words md f pl rc entry u v ->
  (forall n e, In (n,P) (function_temps f) -> LocatedNeed.needed f (Exec b rest j) n -> pm_lower pm n = HSlot e -> e <> off ->
    LocatedNeed.needed f (Exec b ins j) n /\ exists p, read_temp pm st n P = Some (WPtr p)) ->
  active_frame w md os a inner entry next v /\ retained_on w md c next v more ro arr /\
  demands w md more m ro v (lc_frame next) (get_reg S64 RBP v) [] /\ suspended_demands w md c next v more ro /\
  mapped_slots w (call_machine c) more m v /\
  lock_state w (bytes v) (tls (call_machine c)) = released.
Proof.
  intros pm first next Valid Fn Origins Scanned Preserve Low TLS Head Bound Apart State Plan Ctx Roots Parents Free Active Map Local Grow Handles OldLive Heap Root Update Saved Prior.
  pose proof (outer_change _ _ _ _ Bound Map Local) as Private.
  assert (Susp : forall l t K, suspended_demands w md c l t K ro <-> suspended_demands w md inner l t K ro).
  { intros. unfold suspended_demands. cbv zeta. unfold top_link in *. now rewrite TLS,Head. }
  assert (Meta : metadata_kept w u v).
  { exact (SelectRetained.private_metadata_by _ _ _ _ _ Preserve Private). }
  assert (After : active_frame w md os a inner entry next v).
  { eapply keep_frame_metadata; [exact Meta|exact Apart|exact State|exact Active|reflexivity|exact Map|reflexivity|exact Local]. }
  split; [exact After|].
  split.
  - destruct (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Private). constructor; assumption.
  - split.
    + destruct (here _ _ _ _ _ _ _ _ State) as (pl1 & rc1 & P1 & C1 & Body1).
      destruct Active as (pl2 & rc2 & P2 & C2 & Body2).
      cbn [first next cursor lc_frame lf_fn] in P1,C1,P2,C2. rewrite Plan in P1,P2. injection P1 as <-. injection P2 as <-.
      rewrite Ctx in C1,C2. injection C1 as <-. injection C2 as <-.
      exact (pointer_demands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Roots Grow Handles Meta Root
        (body_frame _ _ _ _ _ Body1) Body2 Update Prior).
    + split.
      * apply Susp in Parents. apply Susp. destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Callers).
        pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Callers Parents) as All.
        eapply waiting_intro; [eapply higher_chain; [exact Chain|intros; apply Local; lia]|exact Active|].
        eapply waiting_change; [exact Chain|eapply waiting_move; [exact Chain|apply same_rows|intros lw0 cap0 H; eapply home_change; [exact H|reflexivity|intros h Hh; exact (conj (Grow h Hh) eq_refl)|exact Handles|auto|intros; now split]|intros h e Row; exact (OldLive h _ Row eq_refl)|exact All]|reflexivity|apply same_rows|exact Meta|].
        intros. apply Local. lia.
      * split; [|exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Private)) Free)].
        destruct (here _ _ _ _ _ _ _ _ State) as (pl1 & rc1 & P1 & C1 & Body1).
        cbn [cursor lc_frame lf_fn] in P1,C1. rewrite Plan in P1. injection P1 as <-. rewrite Ctx in C1. injection C1 as <-.
        refine (local_map_by w md os a c inner entry next u v u pl rc more Low TLS
          (links _ _ _ _ _ _ _ _ State) Preserve Origins Valid Fn Plan Ctx After
          (body_frame _ _ _ _ _ Body1) eq_refl Local Map (metadata_at _ _ _ _ _ _ _ _ Heap) Meta _ _ _).
        -- destruct Saved as [Empty|[Heads Words]].
           ++ intros F o Loaded Young. pose proof Loaded as (_ & _ & List & _).
              eapply SelectAuxRow.update_row; [exact Meta|exact List|exact Young|].
              intros i I. destruct (SelectAuxPrivate.array_name _ _ _ _ _ entry _ _ _ Valid Fn Plan Ctx
                ltac:(intros _ x n H; now rewrite Empty in H) F Loaded I) as (x & n & obj & root & H & _).
              now rewrite Empty in H.
           ++ eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Meta|exact Map|exact Heads|
                exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|].
              unfold layout_of in Words. cbn [allocated_layout lo_place] in Words. unfold function_placement in Words.
              rewrite Plan,Ctx in Words. intros d Good FreeSlot _. exact (Words _ (slot_align _ _ _ _ Good) FreeSlot).
        -- intros e _ Al Away Old. destruct Update as (Word & _ & Same & _).
           eapply classified_more with (K:=more) (m:=m); [exact Meta| |auto|].
           ++ intros x obj Keep At. split; [exact Keep|now exists obj].
           ++ destruct (Z.eq_dec e off) as [->|Ne].
              ** rewrite Word. exact (classify_home _ _ _ _ _ _ _ Root).
              ** rewrite (Same e Ne Al (fun n => Away (KTmp n) (or_intror (ex_intro _ n eq_refl)))). exact Old.
        -- eapply SelectAuxCut.grow; [exact Scanned| |exact Handles].
           intros x obj Keep At. split; [now apply Grow|now exists obj].
Qed.

(** A fixed call needs no adjustment to the stack pointer or frame link. *)
Theorem pair_frame w md os {rt} (a : addresses rt (output_lines os)) c entry f st current out locals cs b ins rest j m fuel
    u v (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) ro arr off lw cap pl rc :
  let pm := lo_place (layout_of md) f in
  let first := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j m fuel in
  validated md -> In (IFunc f) md -> origin_links w rt -> mapped_slots w (call_machine c) K m u ->
  SelectRuntime.ready w md c -> active_frame w md os a c entry (cursor f current locals cs b ins j m fuel) u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  demands w md K m ro u (lc_frame first) (get_reg S64 RBP u) [] -> suspended_demands w md c first u K ro ->
  lock_state w (bytes u) (tls (call_machine c)) = released ->
  SelectRep.active md entry next v -> mapped v = mapped u -> local_bytes entry u v ->
  (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
  (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
  retained_on w md c first u more ro arr -> home_lower w more m ro u lw cap ->
  lower_update rc entry u v st out off lw cap -> result_words md f pl rc entry u v ->
  (forall n e, In (n,P) (function_temps f) -> LocatedNeed.needed f (Exec b rest j) n -> pm_lower pm n = HSlot e -> e <> off ->
    LocatedNeed.needed f (Exec b ins j) n /\ exists p, read_temp pm st n P = Some (WPtr p)) ->
  active_frame w md os a c entry next v /\ retained_on w md c next v more ro arr /\
  demands w md more m ro v (lc_frame next) (get_reg S64 RBP v) [] /\ suspended_demands w md c next v more ro /\
  mapped_slots w (call_machine c) more m v /\
  lock_state w (bytes v) (tls (call_machine c)) = released.
Proof.
  intros pm first next Valid Fn Origins Scanned Ready State.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  exact (pair_frame_by w md os a c c entry f st current out locals cs b ins rest j m fuel u v K more ro arr off lw cap pl rc
    Valid Fn Origins Scanned (fixed_preservation _ _ _ Ready) (Z.le_refl _) eq_refl eq_refl
    (bounds_at _ _ _ _ _ _ _ _ State) (limit_apart _ _ _ _ _ _ _ Ready Chain) State).
Qed.

(** When a register holds the address, the processor writes only the
    lower bound to memory. Every other aligned slot keeps its word. *)
Corollary pointer_frame w md os {rt} (a : addresses rt (output_lines os)) c entry f st current out locals cs b ins rest j m fuel
    u v (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) ro arr off lw cap pl rc :
  let pm := lo_place (layout_of md) f in
  let first := cursor f st locals cs b ins j m fuel in let next := cursor f out locals cs b rest j m fuel in
  validated md -> In (IFunc f) md -> origin_links w rt -> mapped_slots w (call_machine c) K m u ->
  SelectRuntime.ready w md c -> active_frame w md os a c entry (cursor f current locals cs b ins j m fuel) u ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  demands w md K m ro u (lc_frame first) (get_reg S64 RBP u) [] -> suspended_demands w md c first u K ro ->
  lock_state w (bytes u) (tls (call_machine c)) = released ->
  SelectRep.active md entry next v -> mapped v = mapped u -> local_bytes entry u v ->
  (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
  (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
  retained_on w md c first u more ro arr -> home_lower w more m ro u lw cap ->
  result_words md f pl rc entry u v -> off mod 8 = 0 -> wrap S64 lw = lw -> bytes v = write_at S64 (bytes u) (at_slot entry off) lw ->
  out (HSlot off) = CCap cap -> (forall e, e <> off -> out (HSlot e) = st (HSlot e)) ->
  (forall n e, In (n,P) (function_temps f) -> LocatedNeed.needed f (Exec b rest j) n -> pm_lower pm n = HSlot e -> e <> off ->
    LocatedNeed.needed f (Exec b ins j) n /\ exists p, read_temp pm st n P = Some (WPtr p)) ->
  active_frame w md os a c entry next v /\ retained_on w md c next v more ro arr /\
  demands w md more m ro v (lc_frame next) (get_reg S64 RBP v) [] /\ suspended_demands w md c next v more ro /\
  mapped_slots w (call_machine c) more m v /\
  lock_state w (bytes v) (tls (call_machine c)) = released.
Proof.
  intros pm first next Valid Fn Origins Scanned Ready State Plan Ctx Roots Parents Free Active Map Local Grow Handles OldLive Heap Root Saved Align Range Bytes Cell Same.
  apply (pair_frame w md os a c entry f st current out locals cs b ins rest j m fuel u v K more ro arr off lw cap pl rc
    Valid Fn Origins Scanned Ready State Plan Ctx Roots Parents Free Active Map Local Grow Handles OldLive Heap Root); [|exact Saved].
  split; [unfold contents; now rewrite Bytes,read_write_at_same,Range|]. split; [exact Cell|].
  split.
  { intros e Ne Al _. unfold contents. rewrite Bytes. exact (spill_other entry u off lw e Ne Al Align). }
  intros e k Ne Al Read. rewrite Same in Read by assumption. split; [exact Read|].
  unfold contents. rewrite Bytes. exact (spill_other entry u off lw e Ne Al Align).
Qed.
