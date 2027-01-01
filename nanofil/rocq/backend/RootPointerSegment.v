(** A pointer load checks the source address before it reads either
    word. If the [[check]] succeeds, the processor reads the [[lower]]
    from the shadow array and saves it in the destination's root slot.
    A failed check sends control to the reporter instead. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64Guarded Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectWindows SelectAccessSetup
  SelectAccessRun SelectAccessPath SelectAccessSource SelectLet SelectCompare SelectFootprint SelectInv
  SelectPointerRead SelectPointerResult SelectPointerDemand SelectShadowKeep SelectSpill.
From Backend Require Amd64NativeReuseSetup PacketTransfer ProviderLoan.
From Backend Require Import SelectRouting.
From Backend Require Import RootAccessPath RootAccessRun.
Import ListNotations.
Local Open Scope Z_scope.

Theorem pointer_segment_with source (proof : supplies source) {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep w c entry
    st locals cs b leading gap locs trailing rest j m fuel u p v off delta amount cap pc
    ptr q d dest index K ro arrays side prior public :
  c = PacketTransfer.physical public ->
  let f := fn x in let pl := lowered x in let rc := context x in let lo := layout_of md in
  let pm := lo_place lo f in let cut := cuts os md in
  let raw := Let d P (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) [Tmp q] in
  let check := original_guard q ptr side 8 Read 8 prior in
  let ins := prefix_code p ptr delta gap (check :: locs ++ raw :: trailing ++ rest) in
  let first := cursor f st locals cs b (leading ++ ins) j m fuel in
  let l := cursor f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let reads := flat_map (pointer_load_effect (rc_cx rc) b index) [AuxRead;LowerResolve;AddressRead] in
  let tail := reads ++ rflight_store rc d in let lines := checked_lines rc p delta side 8 Read 8 tail in
  let base := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok rc = true ->
  In (mkKind 8 false 8) (access_check_kinds (pl_blocks pl)) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry u d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  In (d,P) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = P) ->
  pm_home pm d <> HSlot dest -> pm_lower pm d = HSlot dest ->
  prepared_insts leading = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trailing = [] ->
  folded pm p ptr delta -> In (q,A) (pm_temps pm) -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  pm_home pm q = HGhost q false ->
  address_run a c lo first u rc p delta (raw_address (SelectAccessStep.index_base delta v) amount) ->
  raw_address v 0 = v -> offset_value ge (view pm st) delta amount ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry m u off S64 Read ->
  lookup p (view pm st) = Some (WPtr (mkPtr v cap)) ->
  st (pm_lower pm p) = CCap cap -> lower_on K m ro u base cap -> linked_lower rt ro base cap ->
  retained_on w md public l u K ro arrays -> within c entry -> slot_ok rc entry u dest -> active md entry l u ->
  report_ready w md c rc entry u K m ro off cap ->
  source md ge l side prior -> placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + length lines)%nat -> cut j = false) ->
  (forall out v (more : tracked) arr lw k, let next := cursor f out locals cs b rest j m fuel in
    local_path ge lo [d] first next -> active md entry next v -> mapped v = mapped u -> local_bytes entry u v ->
    (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
    (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
    retained_on w md public l u more ro arr -> SelectRuntime.home_lower w more m ro u lw k ->
    lower_update rc entry u v st out dest lw k -> untouched_words pm entry u v ->
    run (cut (pc + length lines)%nat) next (pc + length lines)%nat v) -> run false first pc u.
Proof.
  intros Eq f pl rc lo pm cut raw check ins first l run reads tail lines base Built Labels X Frame Kind Plan Ctx
    Home Wide Dest Member Unique Sep RootSlot Lead Gap Skip Trail Fold Q U Ghost Move Fits Offset Slot Access
    Input Lower Root Link H Bounds Good Rep Report Earlier Here Inside Exit.
  assert (Start : lreachable ge lo first l) by now apply skip_locations.
  assert (Physical : retained_on w md c l u K ro arrays) by (rewrite Eq; now apply ProviderLoan.retained).
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  pose proof (access_path_by source proof ge md f st locals cs b gap locs (raw :: trailing ++ rest) j m fuel p ptr delta amount q v cap
    side 8 Read 8 prior K ro arrays u base Earlier (retained_heap _ _ _ _ _ _ _ _ H) Root
    Offset Gap Skip Fold Input Lower Fits ltac:(lia) Q U Ghost Inventory) as [Half Path].
  refine (checked_segment_by Failure os md x a mode ge lo rep w c entry first l u K ro arrays p (SelectAccessStep.index_base delta v) off delta amount cap side 8 Read 8 pc tail
    Built Labels X Frame Kind Report Physical Root Link Move
    Slot Access Start Half _ Here Inside _ _).
  - unfold supported_check. intuition lia.
  - intros why Fail. exact (Path _ Fail).
  - intros i s Pass Placed End Bytes Map Addr Base Keep _ Continue. rewrite Continue by discriminate.
    destruct (Path ok Pass) as (last & Reach & Only & Value).
    assert (Use : In p (next_uses (lf_at (lc_frame l)))).
    { exact (checked_use pm p ptr delta gap q side 8 Read 8 prior _ b j Fold). }
    assert (Len : length tail = 19%nat).
    { unfold tail,rflight_store,rstore_key,slot_store,with_slot. rewrite Dest. unfold output_home in Home.
      destruct (nm_find d _); [reflexivity|]. destruct Home as (e & Place & _). now rewrite Place. }
    rewrite Len in End. change (i + 19 = pc + length lines)%nat in End.
    assert (Range : (pc < i)%nat).
    { assert (L : (19 < length lines)%nat).
      { unfold lines,checked_lines. rewrite !length_app,Len.
        assert (N : guard_lines (rc_cx rc) side 8 Read 8 <> []) by (destruct side as [[]|]; discriminate).
        destruct (guard_lines (rc_cx rc) side 8 Read 8); [contradiction|cbn [length]; lia]. } lia. }
    destruct (Amd64NativeReuseSetup.placed_split _ _ reads (rflight_store rc d) Placed) as [ReadAt WriteAt].
    destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ (retained_heap _ _ _ _ _ _ _ _ H) Root ltac:(lia) Pass)
      as (id & obj & EqId & _ & _ & _ & _ & Identity).
    change (get_reg S64 RCX s = base) in Base. rewrite EqId in Root,Base.
    refine (pointer_read_segment_by a mode ge lo cut rep c l i s u (rc_cx rc) b index w md K ro arrays id cap p v
      (raw_address (SelectAccessStep.index_base delta v) amount) Labels ReadAt _ Physical Root Identity Bytes Map Addr Base Use Input Pass _).
    + change (forall h, (i < h < i + 17)%nat -> cut h = false). intros. apply Inside. lia.
    + intros t lw Same Data Word Lowered Source.
      destruct (retain_read _ _ _ _ _ _ _ _ _ _ _ _ H Root Identity Pass Lowered Source) as (more & arr & Grow & Handles & Prior & State & New).
      change (run (cut (i+17)%nat) l (i+17)%nat t). rewrite Inside by lia.
      refine (pointer_result_segment_by md a mode ge cut rep c entry f pl rc st last locals cs b ins trailing rest j m fuel
        u t (raw_address (SelectAccessStep.index_base delta v) amount) 0 (raw_address (SelectAccessStep.index_base delta v) amount) cap q d dest (i+17)%nat load_effects (or_introl eq_refl) Plan Ctx Home Wide Dest Member Unique Sep RootSlot
        Bounds Good Rep _ _ _ Data _ Pass Trail Reach Only Value WriteAt _ _).
      * now rewrite (proj1 (proj2 Same)).
      * now rewrite (proj1 Same).
      * intro Body. eapply preserve_body; [exact Same|now apply Keep].
      * unfold raw_address. rewrite Z.add_0_r,Z.mod_mod by lia. reflexivity.
      * apply Inside. lia.
      * intros out machine next More Active M Local Update Words.
        replace (S (S (i+17))) with (pc+length lines)%nat by lia. rewrite Word in Update.
        refine (Exit out machine more arr lw _ _ Active M Local Grow Handles Prior State New Update Words).
        eapply rt_trans; [|exact More]. now apply local_locations.
Qed.

Definition pointer_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result)
    os md x {rt} (a : addresses rt (output_lines os)) :=
  pointer_segment_with reuse_at ordinary_guard (OutsideStep:=OutsideStep) Failure os md x a.
