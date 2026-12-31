(** The collector may return with a smaller set of objects to keep
    alive. The program still needs the destination pointer, so the
    processor can write both its field and the matching [[shadow]]
    word before continuing with the next instruction. *)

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
Import ListNotations.
Local Open Scope Z_scope.

Definition stored_source x val := match val with
  | Const _ => True | Tmp n => saved_source x n = true | Global _ => False end.

(** The collector can discard objects that the program no longer
    needs. The store still needs the pointer it is about to write,
    so we can recover both words of that pointer after the check. *)
Lemma stored_words w md ge x s u st last b rest j locals cs m fuel val q K ro effects :
  let f := fn x in let rc := context x in let pm := lo_place (layout_of md) f in
  let before := cursor f last locals cs b (RawStorePointer 0 val (Tmp q) effects :: rest) j m fuel in
  pm = allocated_placement f (lowered x) rc -> stored_source x val ->
  located_operands (layout_of md) before -> only_ghosts st last -> body pm rc s (after_poll st u) u ->
  demands w md K m ro u (lc_frame before) (get_reg S64 RBP u) [] ->
  (forall n d, In (n,P) (pm_temps pm) -> occupies pm n P (HSlot d) -> slot_ok rc s u d) ->
  exists lw addr tag, source_at rc s u val lw addr /\ SelectRuntime.home_lower w K m ro u lw tag /\
    0 <= addr < 2^64 /\ forall t, value_x ge (view pm (after_poll last t)) P val = Some (WPtr (mkPtr addr tag)).
Proof.
  intros f rc pm before Pm Good Typed (_ & Reg & Slot) [Homes Frame] Live Slots.
  destruct val as [n|num|]; [| |contradiction].
  2: { exists 0,(wrap S64 num),CNone. split; [now split|]. split; [left; left; split; [constructor|now left]|].
       split; [apply wrap_range|reflexivity]. }
  unfold stored_source,saved_source in Good. fold rc in Good. cbn zeta in Good.
  rewrite !Bool.andb_true_iff in Good. destruct Good as [[InT Kept] Good]. apply temp_member in InT.
  destruct (slot (rc_cx rc) (KLower (KTmp n))) as [off|] eqn:Low; [|discriminate].
  assert (Member : In (n,P) (pm_temps pm)) by (rewrite Pm; exact InT).
  assert (LP : pm_lower pm n = HSlot off).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold SelectLoadForm.kept in Kept. unfold f. now rewrite Kept,Low. }
  assert (Use : In n (next_uses (lf_at (lc_frame before)))) by now left.
  destruct (Typed n P Use Member) as (word & Lookup & Read & _).
  change (read_temp pm last n P = Some word) in Read.
  pose proof Read as Bits. unfold read_temp in Bits. rewrite LP in Bits.
  destruct (last (pm_home pm n)) as [[num| |]| |] eqn:Val; try discriminate.
  destruct (last (HSlot off)) as [| |tag] eqn:Cap; try discriminate. injection Bits as <-.
  assert (Root := Live n _ InT (operand _ _ _ Use) ltac:(auto) Read off LP).
  rewrite (proj1 Frame) in Root.
  assert (HP : pm_home pm n = match key_pm_loc rc (KTmp n) with
    | Some (PmReg r) => HReg r | Some (PmSlot d) => HSlot d | _ => HGhost n false end).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. unfold SelectLoadForm.kept in Kept. unfold f. now rewrite Kept. }
  assert (Physical : (match nm_find n (rc_reg rc) with
    | Some r => hreg_callee_saved r = true /\ get_reg S64 (home_register r) u = num
    | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\ slot_ok rc s u d /\ contents s u d = num end) /\
    0 <= num < 2^64 /\ forall t, after_poll last t (pm_home pm n) = last (pm_home pm n)).
  { unfold key_pm_loc in HP. destruct (nm_find n (rc_reg rc)) as [r|] eqn:R.
    - destruct (Homes n P _ Member (or_introl (eq_sym HP))) as [_ V]. rewrite HP,Reg in Val.
      assert (A : get_reg S64 (home_register r) u = num) by (destruct r; try discriminate; cbn [after_poll] in V; now rewrite Val in V).
      split; [auto|]. split; [rewrite <- A; apply get_reg_range|]. rewrite HP. destruct r; discriminate || reflexivity.
    - destruct (slot (rc_cx rc) (KTmp n)) as [d|] eqn:S; [|discriminate]. change (pm_home pm n = HSlot d) in HP.
      destruct (Homes n P _ Member (or_introl (eq_sym HP))) as (_ & _ & _ & V). rewrite HP,Slot in Val.
      cbn [after_poll] in V. rewrite Val in V. change (contents s u d = num) in V.
      split; [exists d; split; [reflexivity|]; split; [apply (Slots n d Member); now left|exact V]|].
      split; [rewrite <- V; apply read_at_range|now rewrite HP]. }
  destruct Physical as (Place & Range & Same). exists (contents s u off),num,tag. split.
  - exists off. split; [exact Low|]. split; [apply (Slots n off Member); now right|now split].
  - split; [exact Root|]. split; [exact Range|]. intro t. cbn [value_x].
    assert (L : lookup n (view pm (after_poll last t)) = lookup n (view pm last)).
    { apply LocatedLive.view_kept. intros k I h [->|[_ ->]]; [apply Same|now rewrite LP]. }
    rewrite L. change (lookup n (view pm last) = Some (WPtr (mkPtr num tag))) in Lookup. now rewrite Lookup.
Qed.

(** The check and the final store read the same address. A call to
    the collector may change the caller's scratch registers between
    those reads, but it preserves a saved register or frame slot. *)
Lemma saved_move {rt code} (a : addresses rt code) c lo l x pm s st u p addr cap :
  let rc := context x in
  pm = allocated_placement (fn x) (lowered x) rc -> saved_source x p = true ->
  within c s -> (body pm rc s st u \/ body pm rc s (after_poll st u) u) ->
  (forall e, pm_home pm p = HSlot e -> slot_ok rc s u e) ->
  read_temp pm st p P = Some (WPtr (mkPtr addr cap)) ->
  moves a c lo l u (address_lines rc p None) (set_reg S64 RAX (raw_address addr 0) u) /\ raw_address addr 0 = addr.
Proof.
  intros rc Pm Good Bounds Body Slots Bits.
  unfold saved_source in Good. fold rc in Good. cbn zeta in Good.
  rewrite !Bool.andb_true_iff in Good. destruct Good as [[InT Kept] Good]. apply temp_member in InT.
  destruct (slot _ _) in Good; [|discriminate].
  assert (Member : In (p,P) (pm_temps pm)) by (rewrite Pm; exact InT).
  assert (HP : pm_home pm p = match key_pm_loc rc (KTmp p) with
    | Some (PmReg r) => HReg r | Some (PmSlot d) => HSlot d | _ => HGhost p false end).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. unfold SelectLoadForm.kept in Kept. now rewrite Kept. }
  unfold read_temp in Bits. destruct (st (pm_home pm p)) as [[num| |]| |] eqn:Val; try discriminate.
  destruct (st (pm_lower pm p)); try discriminate. injection Bits as -> _.
  unfold key_pm_loc in HP. destruct (nm_find p (rc_reg rc)) as [r|] eqn:R.
  - assert (V : get_reg S64 (home_register r) u = addr).
    { rewrite HP in Val. destruct Body as [[Homes _]|[Homes _]];
        destruct (Homes p P _ Member (or_introl (eq_sym HP))) as [_ A];
        destruct r; try discriminate; cbn [after_poll] in A; now rewrite Val in A. }
    rewrite <- V. split; [exact (address_move a c lo l rc u p r R)|].
    unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small,get_reg_range.
  - destruct (slot (rc_cx rc) (KTmp p)) as [e|] eqn:S; [|discriminate]. change (pm_home pm p = HSlot e) in HP.
    rewrite HP in Val. assert (V : contents s u e = addr /\ get_reg S64 RBP u = stack s - 8).
    { destruct Body as [[Homes [BP _]]|[Homes [BP _]]]; split; try exact BP;
        destruct (Homes p P _ Member (or_introl (eq_sym HP))) as (_ & _ & _ & A);
        cbn [after_poll] in A; now rewrite Val in A. }
    destruct V as [<- BP]. unfold raw_address. rewrite Z.add_0_r. split; [|apply Z.mod_small,read_at_range].
    cbn [address_lines rload class_half]. rewrite R. unfold with_slot. rewrite S.
    exact (reload a c lo l s Bounds rc u e false "rax"%string "eax"%string RAX (Slots e HP) BP eq_refl eq_refl).
Qed.

Theorem clear_payload_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep x c s st last locals cs b ins
    locs rest j m fuel u K ro arrays p d aux addr base obj q val block index pc :
  let f := fn x in let rc := context x in let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let physical := cursor f (after_poll st u) locals cs b ins j m fuel in
  let before := cursor f last locals cs b (RawStorePointer 0 val (Tmp q) Validate.store_effects :: locs ++ rest) j m fuel in
  let lines := clear_lines rc block index val p in let endpc := (pc + length lines)%nat in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  program_ok md ge -> SelectRuntime.origin_links w rt -> In (IFunc f) md -> SelectRuntime.ready w md c -> reached md ge c l ->
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) -> allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  rc_framed rc = true -> active_frame w md os a c s physical u -> backed c u ->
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
  stored_source x val -> (reached md ge c before -> located_operands lo before) ->
  (local_roots w md c l u K ro /\ SelectLocalState.live w md c l u) ->
  (forall t value tag, let next := cursor f (after_poll last u) locals cs b rest j (store_aux (store_bytes m addr 8 value) addr tag) fuel in
    local_path ge lo [] l next -> backed c t -> active_frame w md os a c s next t -> resident w md c next t ->
    SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) s u t ->
    run (cut endpc) next endpc t) -> run (cut pc) l pc u.
Proof.
  intros f rc lo pm l physical before lines endpc cut run (Valid & Plain & Reads & Env) Origins Fn Ready Reach Plan Ctx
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
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Reach Path Live) as (_ & There & Need).
  destruct (stored_words w md ge x s u st last b (locs ++ rest) j locals cs m fuel val q K ro Validate.store_effects Pm Good
    (Typed There) Only Body Need Slots) as (lw & value & tag & Source & Home & Range & Eval).
  set (next := cursor f (after_poll last u) locals cs b rest j (store_aux (store_bytes m addr 8 value) addr tag) fuel).
  assert (Root : lower_on K m ro u (Values.addr base) (Obj base)).
  { left. left. split; [|right; exists base; rewrite RW; auto]. pose proof (RegionRoot m ro base obj Found) as R. now rewrite RW in R. }
  pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  destruct (saved_move a c lo l x pm s st u p addr _ Pm Saved Bounds (or_intror Body)
    (fun e E => Slots p e Member (or_introl (eq_sym E))) Bits) as [Move _].
  pose proof (clear_trace a c lo l w md K ro arrays rc block index val p s u d aux addr base lw value
    Bounds (proj1 (body_frame _ _ _ _ _ Body)) Lower Ok Aux Safe Move Fits Base Array
    H Root Pass NZ Use Input Source) as Trace.
  assert (Full : local_path ge lo [] l next).
  { eapply rt_trans; [exact Path|exact (clear_path ge md f last locals cs b locs rest j m fuel val q addr (Obj base) u value tag
      false Skip Ghost Class Word Fits (Eval u) Pass)]. }
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Reach Full Live) as (More & _ & Roots).
  assert (AfterStore : body_demands w md next u K ro).
  { apply (at_cut w md c next u K ro).
    2: { intros name ptr InT Needed Not Read off Slot.
         eapply SelectRetained.home_change; [exact (Roots name ptr InT Needed Not Read off Slot)|reflexivity|auto|auto|auto|].
         intros y Meta. split; reflexivity. }
    destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready There) as [_ [D R]].
    exact (SelectForwardKeep.past_helper f D b [] (RawStorePointer 0 val (Tmp q) Validate.store_effects) locs rest j R ltac:(discriminate) Skip). }
  set (post := fun (dst : option target) next' t => dst = None /\ run (cut endpc) next' endpc t).
  assert (Nonempty : lines <> []).
  { unfold lines,clear_lines. cbn [flat_map]. intro E. apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Start : match lines with [] => cut pc | _ => false end = false) by (destruct lines; congruence).
  assert (NoCut : cut pc = false) by (apply Inside; unfold endpc; destruct lines; [contradiction|cbn; lia]).
  rewrite NoCut,<- Start. refine (placed_local mode c ge lo cut rep post endpc l
    _ _ pc l u _ (rt_refl _ _ _) Here eq_refl (fun i Range => Inside i ltac:(lia)) _).
  - intros dst next' t i _ [-> Continue] Target. cbn [destination] in Target. now subst i.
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
  - refine (trace_fragment a c lo l ge pc _ u _ post Nonempty Trace _).
    intros t (v & Same & ->). exists next. split; [exact More|]. split; [reflexivity|].
    assert (Ret : retained_on w md c physical u K ro arrays) by (destruct H; constructor; assumption).
    destruct (clear_after w md os a x c s st locals cs b ins rest j m fuel u v K ro arrays last addr value lw tag base obj
      Ready Plan Ctx Frame Active Body Only Ret Parents Scanned (active_shape w md os rt a c s physical u K ro arrays Valid Ready Origins Back Fn Active Ret (proj1 Scanned))
      Free Same Keep Found Alive Pos NZ RW Pass Home Range AfterStore Excluded) as (After & Resident & Words).
    apply Exit; try assumption. intros y Lent. cbn [set_bytes mapped]. rewrite (proj1 (proj2 Same)). now apply Back.
Qed.

(** For one file every step follows the file schedule. *)
Definition clear_payload {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) hs :=
  @clear_payload_by OutsideStep result w md os rt a (FileRun a hs).
