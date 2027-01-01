(** Before changing an object, the processor checks that the pointer
    permits the write. Only then does it copy bytes from a register,
    slot or constant. We show that it writes exactly the bytes the IR specifies
    and leaves the object untouched if the check fails. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRuntime SelectStack SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectReturn
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectStoreLine SelectLiteral
  SelectStoreResult SelectLet SelectCompare SelectFootprint SelectInv SelectAccessStep
  Amd64NativeHeap SelectStoreRetained SelectAccessSource SelectHalf.
From Backend Require Import SelectRouting RootAccessPath RootAccessRun RootStoreResult.
Import ListNotations.
Local Open Scope Z_scope.

Theorem store_segment_with source (proof : supplies source) {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep w c
    st locals cs b leading gap locs trailing rest j m fuel u p donor v src donorAddr off delta amount cap n al pc
    ptr q d width k z s links K ro arrays side prior outer :
  let f := fn x in let pl := lowered x in let rc := context x in let lo := layout_of md in
  let pm := lo_place lo f in let cut := cuts os md in
  let raw := RawStore width 0 d (Tmp q) in
  let check := original_guard q ptr side n Write al prior in
  let ins := prefix_code_from p donor ptr delta gap (check :: locs ++ raw :: trailing ++ rest) in
  let first := cursor f st locals cs b (leading ++ ins) j m fuel in
  let l := cursor f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let tail := rraw_store rc width d in let lines := checked_lines_from rc p donor delta side n Write al tail in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok rc = true -> In (mkKind n true al) (access_check_kinds (pl_blocks pl)) ->
  scalar_store_size width = Some z -> Semantics.width_value_class width = Some k -> store_operand pm rc c s u k d ->
  prepared_insts leading = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trailing = [] ->
  folded pm p ptr delta -> In (q,A) (pm_temps pm) -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  pm_home pm q = HGhost q false -> supported_check n al -> operand_size z <= n ->
  address_run a c lo first u rc p delta (raw_address (SelectAccessStep.index_base delta v) amount) ->
  raw_address v 0 = v -> offset_value ge (view pm st) delta amount ->
  slot (rc_cx rc) (KLower (KTmp donor)) = Some off -> slot_access rc c s m u off S64 Read ->
  lookup p (view pm st) = Some (WPtr (mkPtr v src)) -> (delta = None -> donor = p) ->
  lookup donor (view pm st) = Some (WPtr (mkPtr donorAddr cap)) ->
  st (pm_lower pm donor) = CCap cap -> lower_on K m ro u lw cap -> linked_lower rt ro lw cap ->
  report_ready w md c rc s u K m ro off cap -> source md ge l side prior -> retained_on w md c l u K ro arrays ->
  (forall y, reserved outer y -> reserved (call_machine c) y) ->
  chain md outer cs s u links -> body pm rc s st u -> exit_area rc s u ->
  (forall next, lreachable ge lo l next -> located_operands lo next) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + length lines)%nat -> cut j = false) ->
  (forall last t addr val id obj, let next := cursor f last locals cs b rest j (store_bytes m addr (operand_size z) val) fuel in
    local_path ge lo [] l next -> chain md outer cs s t links -> body pm rc s last t ->
    mapped t = mapped u -> (forall y, bytes t y = write_at z (bytes u) addr val y) ->
    lw = Values.addr id -> K id -> object_region id (m_regions m) = Some obj -> r_life obj = Live ->
    lw <= addr -> addr + operand_size z <= r_end obj ->
    run (cut (pc + length lines)%nat) next (pc + length lines)%nat t) -> run false first pc u.
Proof.
  intros f pl rc lo pm cut raw check ins first l run tail lines lw Built Labels X Frame Kind Width Class Operand
    Lead Gap Skip Trail Fold Q U Ghost N Size Move Fits Offset Slot Access Input Direct Donor Lower Rooted Link Ready Earlier H
    Sub Chain Body Area Typed Here Inside Exit.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  assert (Start : lreachable ge lo first l) by now apply skip_locations.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  pose proof (access_path_from source proof ge md f st locals cs b gap locs (raw :: trailing ++ rest) j m fuel p donor ptr delta amount q v src donorAddr cap
    side n Write al prior K ro arrays u lw Earlier (retained_heap _ _ _ _ _ _ _ _ H) Rooted
    Offset Gap Skip Fold Input Direct Donor Lower Fits (proj1 (proj1 N)) Q U Ghost Inventory) as [Half Path].
  pose proof (store_nonempty rc width z d Width) as Nonempty.
  refine (checked_segment_from Failure os md x a mode ge lo rep w c s first l u K ro arrays p donor (SelectAccessStep.index_base delta v) off delta amount cap side n Write al pc tail
    Built Labels X Frame Kind Ready
    H Rooted Link Move Slot Access Start Half N Here Inside _ _).
  - intros why Fail. exact (Path _ Fail).
  - intros i t Pass Placed End Bytes Map Addr _ Keep _ Continue. rewrite (Continue Nonempty).
    destruct (Path ok Pass) as (last & Reach & Only & Value).
    assert (Use : In donor (next_uses (lf_at (lc_frame l)))).
    { unfold l,ins,check. cbn [cursor lf_at lc_frame]. now apply (donor_use pm). }
    rewrite <- Addr in Value,Pass.
    pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
    pose proof (written_live K m ro arrays u lw cap (get_reg S64 RAX t) z Heap Rooted) as Range.
    refine (store_payload_by md a mode ge cut rep c f rc st last locals cs b ins trailing rest j m fuel u t
      K ro arrays lw cap donor donorAddr n al q _ 0 d width k z i s links outer Width Class Operand Chain Body Frame Area
      Bytes Map (Keep pm s last) Heap Rooted Use Donor Size Pass Trail Reach Only Value _ (Typed _ (local_run _ _ _ _ _ Reach)) Placed Nonempty _ _ _).
    + unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range.
    + intros at' Between. apply Inside. change (i < at' < i + length tail)%nat in Between.
      change (i + length tail = pc + length lines)%nat in End.
      unfold lines,checked_lines_from in End |- *. rewrite !length_app in End |- *. lia.
    + intros Allowed y Reserved. destruct (Range Allowed) as (id & obj & EqId & Kb & Found & Alive & Lo & Hi).
      specialize (Apart y (protect_reserved _ _ _ _ _ _ _ (Sub y Reserved)) _ _ Kb Found). unfold operand_size. lia.
    + intros val out next More Saved State Mapping WriteOK Allowed. fold tail. rewrite End.
      destruct (Range Allowed) as (id & obj & EqId & Kb & Found & Alive & Lo & Hi).
      apply (Exit last out (get_reg S64 RAX t) val id obj); assumption.
Qed.

Definition store_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result)
    os md x {rt} (a : addresses rt (output_lines os)) :=
  store_segment_with reuse_at ordinary_guard (OutsideStep:=OutsideStep) Failure os md x a.
