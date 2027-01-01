(** The collector may return with a smaller set of objects to keep
    alive. The program still needs the destination pointer, so the
    processor can write both its field and the matching [[shadow]]
    word before continuing with the next instruction. *)
From Backend Require BufferedClearAfter.
From Backend Require BufferedAccess BufferedBase BufferedFrame BufferedScan FixedSender.

From Stdlib Require Import String List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64Checks Amd64AuditCompiler Amd64StaticUsesLines Amd64NativeHeap Amd64Published Amd64AllocatedHome
  Located LocatedAllocation SelectRep SelectFile SelectFragment SelectHeap SelectRetained SelectFootprint
  SelectAccessStep SelectInv SelectALU SelectSpill SelectCompare SelectDriver SelectRuntimePoll SelectLiveness
  SelectMoves SelectAuxSlot SelectClearStep SelectClearTrace SelectClearAfter Gimso SelectAccessSetup
  SelectRootedReload SelectLoadForm SelectLoad SelectClearForm LocatedTyped LocatedNeed SelectMap SelectMapActive.
From Backend Require SelectPollPath.
From Backend Require Import SelectRouting.
From Backend Require Import Amd64Survives SelectClearPayload.
From Backend Require RootPush RootScan PacketRoot RootSaved PacketTransfer ProviderLoan BufferEntry.
From Backend Require SelectLiveness BufferedStoreRetained.
Import ListNotations.
Local Open Scope Z_scope.
Lemma follow_body w md ge l next K m ro u :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectLiveness.body_history md l -> local_path ge (layout_of md) [] l next ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  lreachable ge (layout_of md) l next /\ SelectLiveness.body_history md next /\
  demands w md K m ro u (lc_frame next) (get_reg S64 RBP u) [].
Proof.
  intros Valid Plain Reads Env Reach Path Old.
  destruct (SelectLiveness.carry_path_body _ _ _ _ _ Valid Plain Reads Env Reach Path) as (Later & Fn & Keep).
  split.
  - clear -Path. induction Path as [x y [Step _]|x|x y z _ A _ B]; [now apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  - split; [exact Later|]. intros n ptr Class Need Free Read d Slot.
    destruct (Keep n Need Class Free d Slot) as [Prev Same]. rewrite Same in Read. rewrite Fn in Class,Slot.
    exact (Old n ptr Class Prev Free Read d Slot).
Qed.
Theorem clear_payload_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep x c inner s st last locals cs b ins
    locs rest j m fuel u K ro arrays p d aux addr base obj q val block index pc :
  let f := fn x in let rc := context x in let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let physical := cursor f (after_poll st u) locals cs b ins j m fuel in
  let before := cursor f last locals cs b (RawStorePointer 0 val (Tmp q) Validate.store_effects :: locs ++ rest) j m fuel in
  let lines := clear_lines rc block index val p in let endpc := (pc + length lines)%nat in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  program_ok md ge -> SelectRuntime.origin_links w rt -> In (IFunc f) md -> BufferedAccess.setup w md c inner -> surviving (call_machine c) (call_machine inner) -> BufferedFrame.intact c inner u -> BufferedStoreRetained.pointer w c -> SelectLiveness.body_history md l ->
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) -> allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  rc_framed rc = true -> active_frame w md os a inner s physical u -> FixedSender.backed c u ->
  retained_on w md c l u K ro arrays -> demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  suspended_demands w md c l u K ro -> mapped_slots w (call_machine c) K m u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  K base -> object_region base (m_regions m) = Some obj -> r_life obj = Live -> pointer_position (Values.addr base) obj addr ->
  arrays base <> 0 -> ro base = false -> access_res m addr (Obj base) 8 Write 8 = Some ok ->
  slot (rc_cx rc) KAux = Some aux -> aux_slot rc pm aux = true -> contents s u aux = arrays base ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some d -> contents s u d = Values.addr base ->
  saved_source x p = true -> In (p,P) (pm_temps pm) -> pm_lower pm p = HSlot d ->
  In p (next_uses (lf_at (lc_frame l))) -> lookup p (view pm st) = Some (WPtr (mkPtr addr (Obj base))) ->
  read_temp pm st p P = Some (WPtr (mkPtr addr (Obj base))) ->
  prepared_insts locs = [] -> pm_home pm q = HGhost q false -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  local_path ge lo [] l before -> only_ghosts st last -> lookup q (view pm last) = Some (WPtr (mkPtr addr (Obj base))) ->
  raw_address addr 0 = addr -> placed_at (output_lines os) pc lines -> (forall i, (pc <= i < endpc)%nat -> cut i = false) ->
  stored_source x val -> located_operands lo before ->
  (local_roots w md c l u K ro /\ SelectLocalState.live w md c l u) ->
  (forall t value tag, let next := cursor f (after_poll last u) locals cs b rest j (store_aux (store_bytes m addr 8 value) addr tag) fuel in
    local_path ge lo [] l next -> BufferedFrame.intact c inner t -> FixedSender.backed c t -> active_frame w md os a inner s next t -> resident w md c next t ->
    SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) s u t ->
    run (cut endpc) next endpc t) -> run (cut pc) l pc u.
Proof.
  intros f rc lo pm l physical before lines endpc cut run (Valid & Plain & Reads & Env) Origins Fn Ready Prior Intact Stable Reach Plan Ctx
    Frame Active Back H Live Parents Scanned Free Keep Found Alive Pos NZ RW Pass Aux Spare Array Lower Base Saved
    Member LP Use Input Bits Skip Ghost Class Path Only Word Fits Here Inside Good Typed Excluded Exit.
  assert (Body : body pm rc s (after_poll st u) u).
  { destruct (here _ _ _ _ _ _ _ _ Active) as (pl & rc' & P & C & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) f (lowered x) = Some rc') in C.
    rewrite Ctx in C. injection C as <-. exact Body. }
  pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
  destruct (aux_slot_ok _ _ _ _ _ Spare Room) as [Safe _].
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Slots : forall n off, In (n,P) (pm_temps pm) -> occupies pm n P (HSlot off) -> slot_ok rc s u off).
  { rewrite Pm. intros n off. exact (slots _ _ _ _ _ _ _ _ Active _ _ n P off Plan Ctx). }
  pose proof (Slots p d Member (or_intror (conj eq_refl (eq_sym LP)))) as Ok.
  destruct (follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Reach Path Live) as (_ & There & Need).
  destruct (stored_words w md ge x s u st last b (locs ++ rest) j locals cs m fuel val q K ro Validate.store_effects Pm Good
    Typed Only Body Need Slots) as (lw & value & tag & Source & Home & Range & Eval).
  set (next := cursor f (after_poll last u) locals cs b rest j (store_aux (store_bytes m addr 8 value) addr tag) fuel).
  assert (Root : lower_on K m ro u (Values.addr base) (Obj base)).
  { left. left. split; [|right; exists base; rewrite RW; auto]. pose proof (RegionRoot m ro base obj Found) as R. now rewrite RW in R. }
  pose proof (BufferedClearAfter.loan_bounds _ _ _ _ _ Ready (bounds_at _ _ _ _ _ _ _ _ Active)) as Bounds.
  destruct (saved_move a (PacketTransfer.physical c) lo l x pm s st u p addr _ Pm Saved Bounds (or_intror Body)
    (fun e E => Slots p e Member (or_introl (eq_sym E))) Bits) as [Move _].
  pose proof (clear_trace a (PacketTransfer.physical c) lo l w md K ro arrays rc block index val p s u d aux addr base lw value
    Bounds (proj1 (body_frame _ _ _ _ _ Body)) Lower Ok Aux Safe Move Fits Base Array
    (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Root Pass NZ Use Input Source) as Trace.
  assert (Full : local_path ge lo [] l next).
  { eapply rt_trans; [exact Path|exact (clear_path ge md f last locals cs b locs rest j m fuel val q addr (Obj base) u value tag
      false Skip Ghost Class Word Fits (Eval u) Pass)]. }
  destruct (follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Reach Full Live) as (More & _ & Roots).
  assert (AfterStore : body_demands w md next u K ro).
  { apply (at_cut w md c next u K ro).
    2: { intros name ptr InT Needed Not Read off Slot.
         eapply SelectRetained.home_change; [exact (Roots name ptr InT Needed Not Read off Slot)|reflexivity|auto|auto|auto|].
         intros y Meta. split; reflexivity. }
    destruct There as (ir & Link & _). inversion Link as [f0 e0 st0 ls0 why0 pt0 cs0 ds0 m0 fuel0 D _ _ R _ _]; subst.
    exact (SelectForwardKeep.past_helper f D b [] (RawStorePointer 0 val (Tmp q) Validate.store_effects) locs rest j R ltac:(discriminate) Skip). }
  set (post := fun (dst : option target) next' t => dst = None /\ run (cut endpc) next' endpc t).
  assert (Nonempty : lines <> []).
  { unfold lines,clear_lines. cbn [flat_map]. intro E. apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Start : match lines with [] => cut pc | _ => false end = false) by (destruct lines; congruence).
  assert (NoCut : cut pc = false) by (apply Inside; unfold endpc; destruct lines; [contradiction|cbn; lia]).
  set (stop := fun i => orb (Nat.eqb i endpc) (cut i)).
  rewrite NoCut. refine (ProviderLoan.transfer a mode OutsideStep result ge lo c cut rep stop _ false l pc u _).
  { intros i H0. now apply Bool.orb_false_iff in H0 as [_ H0]. }
  assert (Begin : match lines with [] => stop pc | _ => false end = false) by (destruct lines; congruence).
  rewrite <- Begin. refine (placed_local (ProviderLoan.restricted a mode) (PacketTransfer.physical c) ge lo stop
    (ProviderLoan.next a mode OutsideStep result ge lo c cut rep) post endpc l
    _ _ pc l u _ (rt_refl _ _ _) Here eq_refl _ _).
  - intros dst next' t i _ [-> Continue] Target. cbn [destination] in Target. subst i.
    unfold stop. rewrite Nat.eqb_refl. now apply as_tree, SelectRun.leaf.
  - intros line Seen y. unfold lines,clear_lines in Seen.
    cbn [flat_map rpointer_store_effect rflight_load] in Seen.
    unfold rflight_load,slot_load,with_slot in Seen. rewrite Aux in Seen.
    repeat match type of Seen with
    | In _ (app _ _) => apply in_app_iff in Seen as [Seen|Seen]
    | In _ (rload _ _ _ _) => exact (word_load_stays a mode _ _ _ line Seen y)
    | In _ (rlower_load _ _ _) => exact (lower_stays a mode _ _ _ line Seen y)
    | In _ (_ :: _) => destruct Seen as [<-|Seen]; [apply ordinary_here; discriminate|]
    | In _ [] => contradiction
    end.
  - intros i Range0. unfold stop. apply Bool.orb_false_iff. split; [apply Nat.eqb_neq|apply Inside]; lia.
  - refine (trace_fragment a (PacketTransfer.physical c) lo l ge pc _ u _ post Nonempty Trace _).
    intros t (v & Same & ->). exists next. split; [exact More|]. split; [reflexivity|].
    assert (Ret : retained_on w md c physical u K ro arrays) by (destruct H; constructor; assumption).
    destruct (BufferedClearAfter.clear_after w md os a x c inner s st locals cs b ins rest j m fuel u v K ro arrays last addr value lw tag base obj
      Ready Stable Prior Intact Plan Ctx Frame Active Body Only Ret Parents Scanned (BufferedScan.active_shape_access w md os rt a inner c s physical u K ro arrays Valid Ready Origins Back Fn Active Ret (proj1 Scanned))
      Free Same Keep Found Alive Pos NZ RW Pass Home Range AfterStore Excluded) as (IntactNew & After & Resident & Words).
    apply Exit; try assumption. intros y Lent. cbn [set_bytes mapped]. rewrite (proj1 (proj2 Same)). now apply Back.
Qed.
