(** A program can read an integer at the pointer's address or add an
    offset first. In either case the processor checks the resulting
    address before it reads the integer. If the [[check]] fails, it
    reports the error instead. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectLoadLine
  SelectLoadResult SelectLet SelectCompare SelectFootprint SelectInv SelectAccessSource SelectHalf.
Import ListNotations.
Local Open Scope Z_scope.

Theorem load_segment {functions : FileCall.table} os md x {rt} (a : addresses rt (output_lines os)) hs ge rep w c entry
    st locals cs b leading gap locs trailing rest j m fuel u p src off delta amount cap n rights al pc
    ptr q d t k z r K ro arrays side prior :
  let f := fn x in let pl := lowered x in let rc := context x in let lo := layout_of md in
  let pm := lo_place lo f in let cut := cuts os md in
  let raw := Let d k (RawLoad t 0) [Tmp q] in
  let check := original_guard q ptr side n rights al prior in
  let ins := prefix_code p ptr delta gap (check :: locs ++ raw :: trailing ++ rest) in
  let first := cursor f st locals cs b (leading ++ ins) j m fuel in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  let tail := rraw_load rc t k d in let lines := checked_lines rc p delta side n rights al tail in
  (match side with None => True | Some bd => tests_free bd rights end) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> rc_framed rc = true ->
  In (mkKind n (rights_write rights) al) (access_check_kinds (pl_blocks pl)) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  integer_load t k = Some z -> nm_find d (rc_reg rc) = Some r ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HReg r -> (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  prepared_insts leading = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trailing = [] ->
  folded pm p ptr delta -> In (q,A) (pm_temps pm) -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  pm_home pm q = HGhost q false -> supported_check n al -> operand_size z <= n ->
  nm_find p (rc_reg rc) = Some src -> offset_at rc u delta amount -> offset_value ge (view pm st) delta amount ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry m u off S64 Read ->
  lookup p (view pm st) = Some (WPtr (mkPtr (get_reg S64 (home_register src) u) cap)) ->
  st (pm_lower pm p) = CCap cap -> lower_on K m ro u (SelectRuntime.word_at u (get_reg S64 RBP u-off)) cap ->
  linked_lower rt ro (SelectRuntime.word_at u (get_reg S64 RBP u-off)) cap ->
  reuse_at w md ge c (cursor f st locals cs b ins j m fuel) side prior ->
  retained_on w md c (cursor f st locals cs b ins j m fuel) u K ro arrays -> active md entry first u ->
  FileCall.ready md c -> limit (call_machine c) <= stack u <= stack (call_machine c) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j < pc + length lines)%nat -> cut j = false) ->
  (forall next v, lreachable ge lo first next -> after_let f locals cs b rest j m fuel None next ->
    active md entry next v -> private_effect entry first u next v ->
    (exists mid, local_path ge lo [] first mid /\ active md entry mid u /\ lc_mem mid = m /\ private_step ge lo entry mid u next v) ->
    run (cut (pc + length lines)%nat) next (pc + length lines)%nat v) -> run false first pc u.
Proof.
  intros f pl rc lo pm cut raw check ins first run tail lines Test Built Labels X Frame Kind Plan Ctx Width Reg
    Member Unique Home Saved Lead Gap Skip Trail Fold Q U Ghost N Size Src Index Offset Slot Access Input Lower Root Link
    Earlier H Rep Ready Range Here Inside Exit.
  set (l := cursor f st locals cs b ins j m fuel).
  assert (Start : lreachable ge lo first l) by now apply skip_locations.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  set (v := get_reg S64 (home_register src) u).
  assert (Fits : raw_address v 0 = v) by (unfold raw_address; rewrite Z.add_0_r; apply Z.mod_small, get_reg_range).
  pose proof (access_path ge md f st locals cs b gap locs (raw :: trailing ++ rest) j m fuel p ptr delta amount q v cap
    side n rights al prior w c K ro arrays u _ Earlier (retained_heap _ _ _ _ _ _ _ _ H) Root
    Offset Gap Skip Fold Input Lower Fits (proj1 (proj1 N)) Q U Ghost Inventory) as [Half Path].
  destruct (load_decode rc d t k z r Width Reg) as (line & op & Lines & _). fold tail in Lines.
  refine (checked_segment os md x a hs ge lo rep w c entry first l u K ro arrays p src off delta amount cap side n rights al pc tail
    Built Labels X Frame Kind Ready Range H Root Link
    Src Index Slot Access Start _ N _ Here Inside _ _).
  - destruct side; [now split|exact I].
  - now rewrite Lines.
  - intros why Fail. exact (Path _ Fail).
  - intros i t' Pass Placed End Bytes Map Addr _ Keep _.
    destruct (Path ok Pass) as (last & Reach & Only & Value).
    assert (Use : In p (next_uses (lf_at (lc_frame l)))).
    { unfold l,ins,check. cbn [cursor lf_at lc_frame]. now apply (checked_use pm). }
    assert (One : length tail = 1%nat) by now rewrite Lines.
    rewrite One, Nat.add_1_r in End.
    unfold v in Value. rewrite <- Addr in Value,Pass.
    refine (payload_segment md a hs ge cut rep c entry f pl rc st last locals cs b ins trailing rest j m fuel u t'
      K ro arrays _ cap p v n rights al q _ 0 d t k z r i Plan Ctx Width Reg Member Unique Home Saved _ Bytes Map
      (fun s => Keep pm s last) (retained_heap _ _ _ _ _ _ _ _ H) Root Use Input Size Pass Trail (local_run _ _ _ _ _ Reach) Only Value _ Placed _).
    + eapply ghost_rep; [|exact Rep]. split; [intros h a' Cell _; now exists h|now split].
    + unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range.
    + intros next out More After State Effect Result. rewrite End. apply Exit; [|exact After|exact State|exact Effect|].
      * eapply rt_trans; eassumption.
      * exists (cursor f last locals cs b (raw :: trailing ++ rest) j m fuel). split; [|split; [|split; [reflexivity|exact Result]]].
        -- eapply rt_trans; [|exact Reach]. now apply local_locations.
        -- eapply ghost_rep; eassumption.
Qed.
