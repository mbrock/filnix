(** A pointer load can replace the very register and root slot that
    held its input. We read both words before either move and bind
    the result only after the processor has written both homes. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation SelectRep SelectFile
  SelectFragment SelectMoves SelectLet SelectCompare SelectPointerWrite Amd64StaticUsesLines
  SelectAccessStep SelectDriver SelectWindows Gimso.
Import ListNotations.
Local Open Scope Z_scope.

Theorem pointer_result_segment {functions : FileCall.table} md {rt code} (a : addresses rt code) hs ge cut rep c entry f pl rc st last
    locals cs b ins locs rest j m fuel u t x cap q d r off pc :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := Let d P (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) [Tmp q] in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let lw := get_reg S64 RCX t in let addr := get_reg S64 RAX t in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  nm_find d (rc_reg rc) = Some r -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d = HReg r -> pm_lower pm d = HSlot off ->
  (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  within c entry -> slot_ok rc entry u off -> active md entry l u ->
  mapped t = mapped u -> bytes t = bytes u -> (body pm rc entry last u -> body pm rc entry last t) ->
  addr = load_bytes m x 8 -> encodes (CCap (aux_at m x)) lw ->
  raw_address x 0 = x -> access_res m x cap 8 Read 8 = Some ok -> prepared_insts locs = [] ->
  local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr x cap)) ->
  placed_at code pc (rflight_store rc d) -> cut (S pc) = false ->
  (forall out v, let next := cursor f out locals cs b rest j m fuel in
    local_path ge lo [d] l next -> active md entry next v -> mapped v = mapped u ->
    bytes v = write_at S64 (bytes u) (at_slot entry off) lw -> local_bytes entry u v ->
    out (HSlot off) = CCap (aux_at m x) -> (forall e, e <> off -> out (HSlot e) = st (HSlot e)) ->
    run (cut (S (S pc))) next (S (S pc)) v) -> run false l pc t.
Proof.
  intros lo pm l op before lw addr run Plan Ctx Reg Wide Slot Member Unique Home Lower Saved Bounds Good
    Rep Map Bytes Keep Value Bits Exact Pass Skip Path Ghost Input Here Open Exit.
  destruct Rep as (pl' & rc' & Plan' & Ctx' & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some rc') in Ctx'. rewrite Ctx in Ctx'. injection Ctx' as <-.
  pose proof (Keep (ghost_body _ _ _ _ _ _ Ghost Body)) as Current.
  assert (Still : slot_ok rc entry t off).
  { destruct Good. constructor; try assumption. unfold accessible. now rewrite Map. }
  refine (pointer_moves a hs ge lo cut rep c l pc t rc entry d r off Reg Wide Slot Bounds Still
    (proj1 (body_frame _ _ _ _ _ Current)) Here Open _).
  destruct (replace_cell last (HReg r) (CWord (WInt addr))) as (mid & Address & Word).
  destruct (replace_cell mid (HSlot off) (CCap (aux_at m x))) as (out & Root & Cell).
  set (next := cursor f out locals cs b rest j m fuel).
  assert (Reach : local_path ge lo [d] l next).
  { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Path)|]. refine (pointer_bind md ge f last mid out locals cs b locs rest j m fuel d q x cap
      Skip Member Unique _ _ _ Input Exact Pass).
    - now rewrite <- Home in Address.
    - now rewrite <- Lower in Root.
    - fold lo pm. unfold read_temp. rewrite Home,Lower,Cell,Root,Word,Value by discriminate. reflexivity. }
  exists next. split; [exact (local_run _ _ _ _ _ Reach)|]. apply Exit; [exact Reach| |exact Map| | |exact Cell|].
  - exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
    refine (spill pm rc entry mid _ out off lw (register_write pm rc entry last t mid r addr Current Address _ Saved)
      Root _ (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
    + rewrite Word. apply wrap_small, get_reg_range.
    + rewrite Cell,wrap_small by apply get_reg_range. exact Bits.
  - cbn [bytes set_bytes set_reg]. now rewrite Bytes.
  - cbn [bytes set_bytes set_reg]. unfold local_bytes. cbn [bytes set_bytes set_reg]. rewrite Bytes.
    exact (private_slot _ _ _ _ lw Good (body_frame _ _ _ _ _ Body)).
  - intros e Ne. rewrite Root,Address by congruence. apply (proj2 (proj2 Ghost)).
Qed.
