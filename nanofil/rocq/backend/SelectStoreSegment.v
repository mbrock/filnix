(** Before changing an object, the processor checks that the pointer
    permits the write. Only then does it copy bytes from a register
    or a constant. We show that it writes exactly the bytes the IR specifies
    and leaves the object untouched if the check fails. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRuntime SelectStack SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectReturn
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectStoreLine
  SelectStoreResult SelectLet SelectCompare SelectFootprint SelectInv SelectAccessStep
  Amd64NativeHeap SelectStoreRetained SelectAccessSource SelectHalf.
Import ListNotations.
Local Open Scope Z_scope.

Theorem store_segment {functions : FileCall.table} os md x {rt} (a : addresses rt (output_lines os)) hs ge rep w c
    st locals cs b leading gap locs trailing rest j m fuel u p src off delta amount cap n al pc
    ptr q d width k z s links K ro arrays side prior :
  let f := fn x in let pl := lowered x in let rc := context x in let lo := layout_of md in
  let pm := lo_place lo f in let cut := cuts os md in
  let raw := RawStore width 0 d (Tmp q) in
  let check := original_guard q ptr side n Write al prior in
  let ins := prefix_code p ptr delta gap (check :: locs ++ raw :: trailing ++ rest) in
  let first := cursor f st locals cs b (leading ++ ins) j m fuel in
  let l := cursor f st locals cs b ins j m fuel in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  let tail := rraw_store rc width d in let lines := checked_lines rc p delta side n Write al tail in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> rc_framed rc = true -> In (mkKind n true al) (access_check_kinds (pl_blocks pl)) ->
  integer_store_size width = Some z -> Semantics.width_value_class width = Some k -> store_operand pm rc k d ->
  prepared_insts leading = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trailing = [] ->
  folded pm p ptr delta -> In (q,A) (pm_temps pm) -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  pm_home pm q = HGhost q false -> supported_check n al -> operand_size z <= n ->
  nm_find p (rc_reg rc) = Some src -> offset_at rc u delta amount -> offset_value ge (view pm st) delta amount ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c s m u off S64 Read ->
  lookup p (view pm st) = Some (WPtr (mkPtr (get_reg S64 (home_register src) u) cap)) ->
  st (pm_lower pm p) = CCap cap -> lower_on K m ro u lw cap -> linked_lower rt ro lw cap ->
  FileCall.ready md c -> reuse_at w md ge c l side prior -> retained_on w md c l u K ro arrays ->
  chain md (call_machine c) cs s u links -> body pm rc s st u -> exit_area rc s u ->
  (forall next, lreachable ge lo l next -> located_operands lo next) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + length lines)%nat -> cut j = false) ->
  (forall last t addr val obj, let next := cursor f last locals cs b rest j (store_bytes m addr (operand_size z) val) fuel in
    local_path ge lo [] l next -> chain md (call_machine c) cs s t links -> body pm rc s last t ->
    mapped t = mapped u -> (forall y, bytes t y = write_at z (bytes u) addr val y) ->
    K lw -> object_region lw (m_regions m) = Some obj -> r_life obj = Live ->
    lw <= addr -> addr + operand_size z <= r_end obj ->
    run (cut (pc + length lines)%nat) next (pc + length lines)%nat t) -> run false first pc u.
Proof.
  intros f pl rc lo pm cut raw check ins first l run tail lines lw Built Labels X Frame Kind Width Class Operand
    Lead Gap Skip Trail Fold Q U Ghost N Size Src Index Offset Slot Access Input Lower Rooted Link Ready Earlier H
    Chain Body Area Typed Here Inside Exit.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  assert (Start : lreachable ge lo first l) by now apply skip_locations.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  set (v := get_reg S64 (home_register src) u).
  assert (Fits : raw_address v 0 = v) by (unfold raw_address; rewrite Z.add_0_r; apply Z.mod_small, get_reg_range).
  pose proof (access_path ge md f st locals cs b gap locs (raw :: trailing ++ rest) j m fuel p ptr delta amount q v cap
    side n Write al prior w c K ro arrays u lw Earlier (retained_heap _ _ _ _ _ _ _ _ H) Rooted
    Offset Gap Skip Fold Input Lower Fits (proj1 (proj1 N)) Q U Ghost Inventory) as [Half Path].
  assert (Nonempty : tail <> []).
  { unfold tail. destruct d as [d|num|]; [| |contradiction].
    - destruct Operand as (r & Reg & _). destruct (store_decode rc d width z r Width Reg) as (line & -> & _). discriminate.
    - destruct width; try discriminate; cbn [rraw_store EmitInst.width_value_class EmitOps.width_suffix]; try discriminate.
      destruct (integer_immediate false num); [discriminate|]. intro E. apply app_eq_nil in E as [_ E]. discriminate. }
  refine (checked_segment os md x a hs ge lo rep w c s first l u K ro arrays p src off delta amount cap side n Write al pc tail
    Built Labels X Frame Kind Ready (frame_stack _ _ _ _ (proj1 (proj1 Access)) (body_frame _ _ _ _ _ Body) Area)
    H Rooted Link Src Index Slot Access Start _ N Nonempty Here Inside _ _).
  - destruct side; [split; [now right|exact Half]|exact I].
  - intros why Fail. exact (Path _ Fail).
  - intros i t Pass Placed End Bytes Map Addr _ Keep _.
    destruct (Path ok Pass) as (last & Reach & Only & Value).
    assert (Use : In p (next_uses (lf_at (lc_frame l)))).
    { unfold l,ins,check. cbn [cursor lf_at lc_frame]. now apply (checked_use pm). }
    unfold v in Value. rewrite <- Addr in Value,Pass.
    pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
    pose proof (written_live K m ro arrays u lw cap (get_reg S64 RAX t) z Heap Rooted) as Range.
    refine (store_payload md a hs ge cut rep c f rc st last locals cs b ins trailing rest j m fuel u t
      K ro arrays lw cap p v n al q _ 0 d width k z i s links Width Class Operand Chain Body Frame Area
      Bytes Map (Keep pm s last) Heap Rooted Use Input Size Pass Trail Reach Only Value _ (Typed _ (local_run _ _ _ _ _ Reach)) Placed Nonempty _ _ _).
    + unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range.
    + intros at' Between. apply Inside. change (i < at' < i + length tail)%nat in Between.
      change (i + length tail = pc + length lines)%nat in End.
      unfold lines,checked_lines in End |- *. rewrite !length_app in End |- *. lia.
    + intros Allowed y Reserved. destruct (Range Allowed) as (obj & Kb & Found & Alive & Lo & Hi).
      specialize (Apart y (protect_reserved _ _ _ _ _ _ _ Reserved) _ _ Kb Found). unfold operand_size. lia.
    + intros val out next More Saved State Mapping WriteOK Allowed. fold tail. rewrite End.
      destruct (Range Allowed) as (obj & Kb & Found & Alive & Lo & Hi).
      apply (Exit last out (get_reg S64 RAX t) val obj); assumption.
Qed.
