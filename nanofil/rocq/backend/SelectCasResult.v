(** The [[check]] gives the processor permission to read and replace
    the same bytes. We compare the old value with the expected value
    at the operand width, then follow the same branch in both machines. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64AuditEffect Amd64AllocatedHome Amd64CmpXchg Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso SelectFootprint SelectFragment SelectCompare SelectLet SelectReturn
  SelectAccessStep SelectStoreLine SelectDriver Amd64StaticUsesLines SelectSpill SelectLiteral SelectScalar
  SelectCasTrace SelectCasFrame SelectCasValue SelectMoves EmitInst.
From Backend Require Import SelectRouting.
From Backend Require SelectInv SelectAccessSetup.
Import ListNotations.
Local Open Scope Z_scope.

Theorem cas_payload_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c f rc st last locals cs b ins
    locs rest j m fuel u v K ro arrays lw cap p raw q d half kind e n z pc s links :
  let lo := layout_of md in let pm := lo_place lo f in let k := int_class half in
  let l := cursor f st locals cs b ins j m fuel in
  let op := Let d k (RawCas kind 0) [Tmp q;e;n] in
  let before := cursor f last locals cs b (op :: locs ++ rest) j m fuel in
  let x := get_reg S64 RAX v in let size := operand_size z in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let lines := rraw_cas rc kind k d e n in let endpc := (pc + length lines)%nat in
  integer_cas kind k = Some z -> integer_destination pm rc c s m u d -> temp_is_w rc d = half ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  store_operand pm rc c s u k e -> store_operand pm rc c s u k n ->
  chain md (call_machine c) cs s u links -> body pm rc s st u -> SelectPanic.link_ok rc = true -> exit_area rc s u ->
  bytes v = bytes u -> mapped v = mapped u -> (body pm rc s last u -> body pm rc s last v) ->
  heap_on K m ro arrays u -> lower_on K m ro u lw cap -> In p (next_uses (lf_at (lc_frame l))) ->
  lookup p (view pm st) = Some (WPtr (mkPtr raw cap)) ->
  access_res m x cap size Write size = Some ok -> prepared_insts locs = [] ->
  SelectLiveness.local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr x cap)) ->
  located_operands lo before -> placed_at code pc lines -> lines <> [] -> (forall i, (pc < i < endpc)%nat -> cut i = false) ->
  (forall y, reserved (call_machine c) y -> y < x \/ x + size <= y) ->
  (forall out mid t (hit : bool) nv, let next := cursor f out locals cs b rest j (if hit then store_bytes m x size nv else m) fuel in
    SelectLiveness.local_path ge lo [] l next -> chain md (call_machine c) cs s mid links -> body pm rc s last mid ->
    mapped mid = mapped u -> (if hit then forall y, bytes mid y = write_at z (bytes u) x nv y else bytes mid = bytes u) ->
    body pm rc s out t -> mapped t = mapped mid -> local_bytes s mid t ->
    (forall off, off mod 8 = 0 -> pm_home pm d <> HSlot off -> contents s t off = contents s mid off) ->
    run (cut endpc) next endpc t) -> run false l pc v.
Proof.
  intros lo pm k l op before x size run lines endpc Size Reg Half Member Unique E N Chain Body Frame Area
    Bytes Map Keep Heap Root Use Input Pass Skip Path Ghost Pointer Typed Here Nonempty Inside Apart Exit.
  pose proof (ghost_body _ _ _ _ _ _ Ghost Body) as Last.
  destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ z Heap Root (Z.le_refl size) Pass) as [Access Read].
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write (Z.le_refl size) eq_refl Pass) as Allowed.
  assert (Grant : grant c lo l x size Write).
  { right. exists p,raw,cap. split; [exact Use|]. split; [exact Input|].
    eapply retained_grants; [exact Heap|exact Root|unfold size; destruct z; cbn; lia|exact Allowed]. }
  assert (Args : forall name, e = Tmp name \/ n = Tmp name -> In name (next_uses (lf_at (lc_frame before)))).
  { intros name [H|H]; [subst e; right; left; reflexivity|subst n; destruct e; simpl; auto]. }
  unfold accessible in Access. rewrite <- Map in Access. rewrite <- Bytes in Read.
  set (old := load_bytes m x size).
  destruct (cas_inputs a c lo l rc half kind z e n v pm s last ge u d old Size Reg Half E N (Keep Last) Map
    (fun name src H => Typed name src (Args name H)) Access Grant Read) as (Range & ev & nv & Eval & New & Trace).
  set (hit := old =? wrap z ev). set (mem := if hit then store_bytes m x size nv else m).
  set (val := cas_value kind k old).
  assert (Regions : m_regions mem = m_regions m) by (unfold mem; destruct hit; reflexivity).
  assert (Exact : raw_address x 0 = x) by (unfold raw_address; rewrite Z.add_0_r; apply Z.mod_small, get_reg_range).
  destruct (replace_cell last (pm_home pm d) (integer_cell k val)) as (out & Other & Cell).
  assert (Width : k = W \/ k = L) by (unfold k; destruct half; [left|right]; reflexivity).
  pose proof (scalar_result_step md ge f last locals cs b locs rest j m fuel d k (RawCas kind 0) [Tmp q;e;n] val out mem
    Regions Skip (or_introl Width) Member Unique Other Cell
    (cas_eval ge (frame_of lo (lc_frame before)) m q x cap d half kind z e n ev nv Size Exact Pointer Eval New Pass)) as Done.
  assert (Full : SelectLiveness.local_path ge lo [] l (cursor f out locals cs b rest j mem fuel))
    by (eapply rt_trans; [exact Path|exact Done]).
  set (post := fun (dst : option target) next t => dst = None /\ run (cut endpc) next endpc t).
  assert (Start : match lines with [] => cut pc | _ => false end = false) by (destruct lines; congruence).
  assert (Local : stays_on mode lines).
  { intros line0 InOp t0. unfold lines,rraw_cas,k in InOp. destruct half,kind as [| |[]]; try discriminate Size;
      cbn [int_class cas_operand] in InOp; repeat rewrite in_app_iff in InOp;
      repeat match type of InOp with or _ _ => destruct InOp as [InOp|InOp] end;
      try solve [eapply SelectAccessSetup.value_load_stays; exact InOp];
      unfold rstore_key,slot_store,with_slot in InOp;
      repeat match type of InOp with context [match ?x with _ => _ end] => destruct x end;
      try contradiction; destruct InOp as [<-|[]]; apply ordinary_here; discriminate. }
  rewrite <- Start. refine (SelectInv.placed_local mode c ge lo cut rep post endpc l
    _ _ pc l v Local (rt_refl _ _ _) Here eq_refl Inside _).
  - intros dst next t i _ [-> Continue] Target. cbn [destination] in Target. now subst i.
  - refine (trace_fragment a c lo l ge pc _ v _ post Nonempty Trace _).
    intros t (mid & Result & Mapping & Data & Same).
    assert (Room : exit_area rc s v).
    { destruct Area as [A B C D F G AccessAt I J]. constructor; try assumption.
      intros y At. unfold accessible. rewrite Map. now apply AccessAt. }
    destruct (cas_frame md (call_machine c) cs s v links pm rc last mid z x hit nv
      (chain_bytes _ _ _ _ _ _ _ Chain Bytes) (Keep Last) Frame Room Apart Mapping Data Same) as [Saved State].
    eexists. split; [exact (SelectLiveness.local_run _ _ _ _ _ Full)|]. split; [reflexivity|].
    refine (Exit out mid t hit nv Full Saved State (eq_trans Mapping Map) _ _ _ _ _).
    { rewrite Data,Bytes. fold hit. destruct hit; [intro y; apply write_at_wrap|reflexivity]. }
    all: unfold integer_destination in Reg; destruct (nm_find d (rc_reg rc)) as [r|];
      [destruct Reg as [Home Saves]; subst t|destruct Reg as (off & Slot & Home & [[Bounds Good] _]); rewrite (Result _ Home)];
      try reflexivity; try (intros; reflexivity); try (unfold local_bytes; intros; reflexivity).
    + rewrite Home in Other,Cell. refine (register_write _ _ _ _ _ _ _ _ State Other _ Saves).
      rewrite Cell. apply integer_write. unfold k. destruct half; exact Range.
    + rewrite Home in Other,Cell. refine (spill _ _ _ _ _ _ _ _ State Other _ (slot_range _ _ _ _ Good)
        (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)). rewrite Cell. apply integer_write. destruct half; exact Range.
    + apply (private_slot rc); [|exact (body_frame _ _ _ _ _ State)]. destruct Good. constructor; try assumption.
      unfold accessible. now rewrite Mapping,Map.
    + intros i Al Ne. apply spill_other; [congruence|exact Al|exact (slot_align _ _ _ _ Good)].
Qed.
