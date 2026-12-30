(** A pointer load can replace the very register and root slot that
    held its input. We read both words before either move and bind
    the result only after the processor has written both homes. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation SelectRep SelectFile
  SelectFragment SelectMoves SelectLet SelectCompare SelectPointerWrite Amd64StaticUsesLines
  SelectAccessStep SelectDriver SelectWindows Gimso SelectPointerDemand.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

Theorem pointer_result_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c entry f pl rc st last
    locals cs b ins locs rest j m fuel u t base delta x cap q d off pc es :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let op := Let d P (RawLoadPointer delta es) [Tmp q] in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let lw := get_reg S64 RCX t in let addr := get_reg S64 RAX t in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  (es = load_effects \/ es = local_load_effects) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  output_home pm rc entry u d -> temp_is_w rc d = false -> slot (rc_cx rc) (KLower (KTmp d)) = Some off ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d <> HSlot off -> pm_lower pm d = HSlot off ->
  within c entry -> slot_ok rc entry u off -> active md entry l u ->
  mapped t = mapped u -> bytes t = bytes u -> (body pm rc entry last u -> body pm rc entry last t) ->
  addr = load_bytes m x 8 ->
  raw_address base delta = x -> access_res m x cap 8 Read 8 = Some ok -> prepared_insts locs = [] ->
  local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr base cap)) ->
  placed_at code pc (rflight_store rc d) -> cut (S pc) = false ->
  (forall out v, let next := cursor f out locals cs b rest j m fuel in
    local_path ge lo [d] l next -> active md entry next v -> mapped v = mapped u ->
    local_bytes entry u v -> lower_update rc entry u v st out off lw (aux_at m x) -> untouched_words pm entry u v ->
    run (cut (S (S pc))) next (S (S pc)) v) -> run false l pc t.
Proof.
  intros lo pm l op before lw addr run Effects Plan Ctx Home Wide Slot Member Unique Sep Lower Bounds Good
    Rep Map Bytes Keep Value Exact Pass Skip Path Ghost Input Here Open Exit.
  destruct Rep as (pl' & rc' & Plan' & Ctx' & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some rc') in Ctx'. rewrite Ctx in Ctx'. injection Ctx' as <-.
  pose proof (Keep (ghost_body _ _ _ _ _ _ Ghost Body)) as Current.
  assert (Still : slot_ok rc entry t off).
  { destruct Good. constructor; try assumption. unfold accessible. now rewrite Map. }
  assert (Out : output_home pm rc entry t d).
  { unfold output_home in *. destruct (nm_find d _); [exact Home|]. destruct Home as (e & Slt & At & Valid).
    exists e. split; [exact Slt|]. split; [exact At|destruct Valid; constructor; try assumption; unfold accessible; now rewrite Map]. }
  destruct (replace_cell last (pm_home pm d) (CWord (WInt addr))) as (mid & Address & Word).
  destruct (replace_cell mid (HSlot off) (CCap (aux_at m x))) as (out & Root & Cell).
  set (next := cursor f out locals cs b rest j m fuel).
  assert (Reach : local_path ge lo [d] l next).
  { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Path)|]. refine (pointer_bind md ge f last mid out locals cs b locs rest j m fuel d q base delta x cap
      es Effects Skip Member Unique _ _ _ Input Exact Pass).
    - exact Address.
    - now rewrite <- Lower in Root.
    - fold lo pm. unfold read_temp. rewrite Lower,Cell,Root,Word,Value by assumption. reflexivity. }
  refine (save_pair_by a mode ge lo cut rep c l pc t pm rc entry last mid out d off _ Member Lower Out Wide Slot Bounds Still Current
    Address Word Root Cell Here Open _).
  intros v Final M Local (Written & Cap & Away & Same) Words. exists next. split; [exact (local_run _ _ _ _ _ Reach)|].
  apply Exit; [exact Reach|exists pl,rc; auto|congruence| | |].
  - intros p Outside. rewrite <- Bytes. apply Local. unfold top_link in *. now rewrite Bytes.
  - split; [exact Written|]. split; [exact Cap|]. split.
    { intros e Ne Al Free. specialize (Away e Ne Al Free). unfold contents in *. now rewrite Bytes in Away. }
    intros e k Ne Al Read.
    destruct (Same e k Ne Al Read) as [Old Eq]. rewrite (proj2 (proj2 Ghost)) in Old.
    split; [exact Old|]. unfold contents in *. now rewrite Bytes in Eq.
  - unfold untouched_words,contents in Words. now rewrite Bytes in Words.
Qed.
