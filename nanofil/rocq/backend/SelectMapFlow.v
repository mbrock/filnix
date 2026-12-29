(** A dead temporary can leave a pointer in a slot that the collector
    still scans. If a private instruction changes that slot, we trace
    the new word to an input pointer or show that it is zero. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Located LocatedAllocation LocatedNeed
  Plan Layout Regs Amd64Survives Amd64StaticUsesLines Gimso SelectRep SelectDriver SelectFragment SelectRetained
  SelectRuntime SelectMap SelectMapKeep SelectMapPayload SelectMapBounds SelectMapOrigin.
From Backend Require SelectRoots.
Import ListNotations.
Local Open Scope Z_scope.

Definition writes_lower lo s l u last v :=
  let pm := lo_place lo (lf_fn (lc_frame l)) in
  forall d, d mod 8 = 0 ->
    (forall n k, In (n,k) (pm_temps pm) -> pm_home pm n <> HSlot d) ->
    contents s v d = contents s u d \/
    exists n cap, pm_lower pm n = HSlot d /\ last (HSlot d) = CCap cap.

Theorem private_word_kept w md K ro s l u last v results d :
  let lo := layout_of md in let pm := lo_place lo (lf_fn (lc_frame l)) in
  slot_flow lo s l u last v results -> writes_lower lo s l u last v -> metadata_kept w u v ->
  demands w md K (lc_mem l) ro u (lc_frame l) (stack s-8) [] ->
  d mod 8 = 0 -> (forall n k, In (n,k) (pm_temps pm) -> pm_home pm n <> HSlot d) ->
  classified w K (lc_mem l) u (contents s u d) -> classified w K (lc_mem l) v (contents s v d).
Proof.
  intros lo pm Flow Writes Meta Live Al Away Old.
  eapply classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |].
  { intros x obj Keep At. split; [exact Keep|now exists obj]. }
  destruct (Writes _ Al Away) as [Same|(n & cap & Slot & Cell)]; [now rewrite Same|].
  destruct (Flow n d cap Slot Al Cell) as [[_ Same]|[(src & ptr & off & Decl & Need & Input & _ & From & Copy)|[_ Zero]]].
  - now rewrite Same.
  - rewrite Copy. unfold lo,layout_of in Decl. rewrite allocated_inventory in Decl.
    exact (classify_home _ _ _ _ _ _ _ (Live _ _ Decl Need ltac:(simpl; tauto) Input off From)).
  - now left.
Qed.

(** The collector counts up from the frame link. A spill counts down
    from the base pointer. We convert the slot index to a spill offset
    and show that no payload can reach it. *)
Theorem private_row w md K ro s l u last v results pl rc o :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let h := frame_link rc s in
  let row := fun t => forall i, ordinary t (word_at t o) i ->
    classified w K (lc_mem l) t (word_at t (h+16+8*i)) in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  loaded w u o (entry_plan f pl) -> metadata_kept w u v ->
  slot_flow (layout_of md) s l u last v results -> writes_lower (layout_of md) s l u last v ->
  demands w md K (lc_mem l) ro u (lc_frame l) (stack s-8) [] -> row u -> row v.
Proof.
  intros f sy h row Valid Fn Plan Ctx (_ & _ & List & _ & Total & Sites & Locals) Meta Flow Writes Live Old i I.
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  unfold ordinary in I. rewrite Eq,(proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),
    (proj1 (Counts 40 ltac:(auto))) in I. specialize (Old _ I).
  rewrite Total,Sites,Locals in I. change (0 <= i < SelectRoots.count (entry_plan f pl)) in I.
  set (d := cx_base (rc_cx rc) - 16 - 8*i).
  replace (h+16+8*i) with (at_slot s d) in Old |- * by (unfold h,frame_link,at_slot,d; lia).
  eapply private_word_kept; [exact Flow|exact Writes|exact Meta|exact Live| | |exact Old].
  - pose proof (proj2 (row_bounds _ _ _ _ Valid Fn Plan Ctx)) as Align.
    unfold d. replace (cx_base (rc_cx rc)-16-8*i) with (cx_base (rc_cx rc)+(-2-i)*8) by ring.
    now rewrite Z.mod_add by lia.
  - intros n k _ Home. change (pm_home (function_placement sy f) n = HSlot d) in Home.
    unfold function_placement in Home. rewrite Plan,Ctx in Home.
    pose proof (payload_before _ _ _ _ _ _ Valid Fn Plan Ctx Home) as Bound.
    destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & Roots & Len & _).
    rewrite Roots,!Zlength_correct,length_app in Bound. rewrite <- Len,Zlength_correct in I. unfold d in Bound. lia.
Qed.
