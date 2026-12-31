(** A failed [[check]] reports the fault before the comparison runs.
    A failed comparison instead returns normally and leaves every byte
    of the object unchanged. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRuntime SelectStack SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectReturn
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectStoreLine SelectLiteral
  Amd64CmpXchg SelectCasResult SelectCasValue SelectLet SelectCompare SelectFootprint SelectInv SelectAccessStep
  Amd64NativeHeap SelectStoreRetained SelectAccessSource SelectHalf.
From Backend Require Import SelectRouting RootAccessPath RootAccessRun RootCasResult.
Import ListNotations.
Local Open Scope Z_scope.

Theorem cas_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep w c
    st locals cs b leading locs trailing rest j m fuel u p v off cap n al pc
    q d half kind e new z s links K ro arrays side prior outer :
  let f := fn x in let pl := lowered x in let rc := context x in let lo := layout_of md in
  let pm := lo_place lo f in let cut := cuts os md in
  let k := int_class half in let raw := Let d k (RawCas kind 0) [Tmp q;e;new] in
  let check := original_guard q p side n Write al prior in
  let ins := check :: locs ++ raw :: trailing ++ rest in
  let first := cursor f st locals cs b (leading ++ ins) j m fuel in
  let l := cursor f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let tail := rraw_cas rc kind k d e new in let lines := checked_lines rc p None side n Write al tail in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok rc = true -> In (mkKind n true al) (access_check_kinds (pl_blocks pl)) ->
  integer_cas kind k = Some z -> integer_destination pm rc c s m u d -> temp_is_w rc d = half ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  store_operand pm rc c s u k e -> store_operand pm rc c s u k new ->
  prepared_insts leading = [] -> prepared_insts locs = [] -> prepared_insts trailing = [] ->
  In (q,A) (pm_temps pm) -> (forall t, In (q,t) (pm_temps pm) -> t = A) ->
  pm_home pm q = HGhost q false -> supported_check n al -> operand_size z = n -> n = al ->
  address_run a c lo first u rc p None (raw_address v 0) -> raw_address v 0 = v ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c s m u off S64 Read ->
  lookup p (view pm st) = Some (WPtr (mkPtr v cap)) ->
  st (pm_lower pm p) = CCap cap -> lower_on K m ro u lw cap -> linked_lower rt ro lw cap ->
  report_ready w md c rc s u K m ro off cap -> reuse_at md ge l side prior -> retained_on w md c l u K ro arrays ->
  (forall y, reserved outer y -> reserved (call_machine c) y) ->
  chain md outer cs s u links -> body pm rc s st u -> exit_area rc s u ->
  (forall next, lreachable ge lo l next -> located_operands lo next) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + length lines)%nat -> cut j = false) ->
  (forall last priorStore mid t addr (hit : bool) val id obj, let next := cursor f last locals cs b rest j
    (if hit then store_bytes m addr (operand_size z) val else m) fuel in
    local_path ge lo [] l next -> chain md outer cs s mid links -> body pm rc s priorStore mid ->
    mapped mid = mapped u -> (if hit then forall y, bytes mid y = write_at z (bytes u) addr val y else bytes mid = bytes u) ->
    body pm rc s last t -> mapped t = mapped mid -> local_bytes s mid t ->
    (forall off, off mod 8 = 0 -> pm_home pm d <> HSlot off -> contents s t off = contents s mid off) ->
    lw = Values.addr id -> K id -> object_region id (m_regions m) = Some obj -> r_life obj = Live ->
    lw <= addr -> addr + operand_size z <= r_end obj ->
    run (cut (pc + length lines)%nat) next (pc + length lines)%nat t) -> run false first pc u.
Proof.
  intros f pl rc lo pm cut k raw check ins first l run tail lines lw Built Labels X Frame Kind Width Reg Dest Member Unique E New
    Lead Skip Trail Q U Ghost N Size Align Move Fits Slot Access Input Lower Rooted Link Ready Earlier H
    Sub Chain Body Area Typed Here Inside Exit.
  pose proof (protected_at _ _ _ _ _ _ _ _ H) as Apart.
  assert (Start : lreachable ge lo first l) by now apply skip_locations.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  pose proof (access_path ge md f st locals cs b [] locs (raw :: trailing ++ rest) j m fuel p p None 0 q v cap
    side n Write al prior K ro arrays u lw Earlier (retained_heap _ _ _ _ _ _ _ _ H) Rooted
    eq_refl eq_refl Skip eq_refl Input Lower Fits (proj1 (proj1 N)) Q U Ghost Inventory) as [Half Path].
  assert (Nonempty : tail <> []) by (unfold tail; rewrite (cas_code _ _ _ _ _ _ _ Width); discriminate).
  refine (checked_segment_by Failure os md x a mode ge lo rep w c s first l u K ro arrays p v off None 0 cap side n Write al pc tail
    Built Labels X Frame Kind Ready
    H Rooted Link Move Slot Access Start Half N Here Inside _ _).
  - intros why Fail. exact (Path _ Fail).
  - intros i t Pass Placed End Bytes Map Addr _ Keep _ Continue. rewrite (Continue Nonempty).
    destruct (Path ok Pass) as (last & Reach & Only & Value).
    assert (Use : In p (next_uses (lf_at (lc_frame l)))).
    { exact (checked_use pm p p None [] q side n Write al prior (locs ++ raw :: trailing ++ rest) b j eq_refl). }
    cbn [index_base] in Value,Pass. rewrite <- Addr in Value,Pass.
    pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
    pose proof (written_live K m ro arrays u lw cap (get_reg S64 RAX t) z Heap Rooted) as Range.
    rewrite <- Align,<- Size in Pass.
    pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write (Z.le_refl _) eq_refl Pass) as Allowed.
    destruct (Range Allowed) as (id & obj & EqId & Kb & Found & Alive & Lo & Hi).
    refine (cas_payload_by md a mode ge cut rep c f rc st last locals cs b ins trailing rest j m fuel u t
      K ro arrays lw cap p v q d half kind e new z i s links outer Width Reg Dest Member Unique E New Chain Body Frame Area
      Bytes Map (Keep pm s last) Heap Rooted Use Input Pass Trail Reach Only Value (Typed _ (local_run _ _ _ _ _ Reach)) Placed Nonempty _ _ _).
    + intros at' Between. apply Inside. change (i < at' < i + length tail)%nat in Between.
      change (i + length tail = pc + length lines)%nat in End.
      unfold lines,checked_lines in End |- *. rewrite !length_app in End |- *. lia.
    + intros y Reserved.
      specialize (Apart y (protect_reserved _ _ _ _ _ _ _ (Sub y Reserved)) _ _ Kb Found). unfold operand_size. lia.
    + intros out mid t' hit val next More Saved State Mapping WriteOK Final Map' Local KeepSlots. fold k tail. rewrite End.
      apply (Exit out last mid t' (get_reg S64 RAX t) hit val id obj); assumption.
Qed.
