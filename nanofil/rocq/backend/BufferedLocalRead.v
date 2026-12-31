(** A local pointer load reads an address and a [[lower]] from
    separate arrays. The collector already traces that lower, so
    storing it in the result slot needs no new heap object. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64LocalAccess
  Located LocatedAllocation LocatedTyped LocatedNeed SelectRep SelectFile Gimso SelectFragment SelectCompare
  SelectAccessStep SelectDriver SelectSpill SelectLiteral SelectScalar SelectInv SelectMoves SelectLayout
  SelectLocalPrefix SelectLocalInit SelectLocalState SelectLocalWindow SelectLocalForm SelectLocalPair
  SelectLoadForm SelectLoad SelectLet SelectFootprint SelectPointerLive SelectPointerFrame SelectPointerResult
  SelectLiveness SelectTyped SelectRetained SelectReturn SelectTerms.
From Backend Require LocatedCuts SelectRuntime SelectForwardKeep SelectPair SelectAllocForm SelectLocalKeep.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require RootReadFacts RootEntry RootCarry RootSaved RootPaths PacketRoot PacketTransfer Ledger OpenLocated ProviderRoot ColdOrigin.

From Backend Require BufferedLocalNext BufferedLocalWrite BufferedLocalPrivate.
Lemma read_local_by {how : BufferedOrigin.binding} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge c inner sites rep s x st last locals cs b lead gap
    locs rest j m fuel u v q id size base obj root off d pc :
  let f := fn x in let rc := context x in let pl := lowered x in
  let lo := layout_of md in let pm := lo_place lo f in
  let raw := Let d P (RawLoadPointer 0 [AuxRead;AddressRead]) [Tmp q] in
  let check := Let q A (CheckLocal id off 8 Read 8) [] in
  let ins := lead ++ check :: gap ++ raw :: locs ++ rest in
  let l := cursor f st locals cs b ins j m fuel in
  let before := cursor f last locals cs b (raw :: locs ++ rest) j m fuel in
  let p := at_slot s (ls_payload obj)+off in let h := at_slot s (ls_aux obj)+8+off in
  let reads := flat_map local_load_eff_lines [AuxRead;AddressRead] in
  let lines := reads ++ rflight_store rc d in let finish := (pc + length lines)%nat in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  SelectRuntime.origin_links w rt -> In (IFunc f) md -> pm = allocated_placement f pl rc ->
  pointer_home x d = true -> body pm rc s st u -> SelectALU.unchanged u v RAX ->
  get_reg S64 RAX v = p -> get_reg S64 RDX v = h -> accessible S64 p u = true -> accessible S64 h u = true ->
  (forall t, FileCall.owned (PacketTransfer.physical c) m t p 8 Read) -> FileCall.owned (PacketTransfer.physical c) m v h 8 Read ->
  read_at S64 (bytes u) p = load_bytes m (Values.addr base+off) 8 -> access_res m (Values.addr base+off) (Obj base) 8 Read 8 = Some ok ->
  prepared_insts lead = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> local_path ge lo [] l before -> only_ghosts st last ->
  lookup q (view pm last) = Some (WPtr (mkPtr (Values.addr base+off) (Obj base))) -> raw_address (Values.addr base+off) 0 = Values.addr base+off ->
  In (q,A) (function_temps f) -> declarations ins = [] -> declarations rest = [] ->
  In (id,size) (local_objects f) -> lookup id locals = Some (Some base) -> layout_ok f pl rc id size = true ->
  storage rc id = Some (obj,root) -> rc_framed rc = true -> local_pass off size 8 8 = true -> local_parameters off 8 8 ->
  fuel < 0 -> active_frame w md os a inner s l u ->
  BufferedOrigin.buffered c = true -> (exists start, BufferedBase.current w md os a how ge sites [] c inner l start u) ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) m -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < finish)%nat -> cuts os md i = false) -> ordinary_cut os md finish ->
  (forall out, exists y, site os md y (cursor f out locals cs b rest j m fuel) finish) ->
  (forall next t, (exists y, site os md y next finish) -> BufferedBase.current w md os a how ge sites [] c inner next finish t ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep (PacketTransfer.physical c) next finish t) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) rep (PacketTransfer.physical c) false l pc v.
Proof.
  intros f rc pl lo pm raw check ins l before p h reads lines finish Plan Ctx Origins At Pm Home Image Same PAddr HAddr Access Aux Own Priv Data Pass
    Lead Gap Skip Run Ghost Word Exact Q Start End Member Lookup Layout Storage Framed Test Params Neg Active
    Adapter [start Inv] Reach Account Here Inside [Boundary Begin] Site Leaf.
  pose proof Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Facts) as Inputs.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (Bounds & Saved).
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & TLS & Limit & Top & _).
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  pose proof Program as (Valid & Plain & Reads & Env).
  unfold pointer_home in Home. fold rc in Home. cbn zeta in Home.
  destruct (slot (rc_cx rc) (KLower (KTmp d))) as [dest|] eqn:Dest; [|discriminate].
  rewrite !andb_true_iff,negb_true_iff in Home. destruct Home as [[[DI DH] Wide] Addr]. apply temp_member in DI.
  assert (Inventory : pm_temps pm = function_temps f) by now rewrite Pm.
  change (In (d,P) (function_temps f)) in DI. rewrite <- Inventory in DI.
  assert (LD : pm_lower pm d = HSlot dest).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,f,pl,rc. unfold kept in DH. unfold rc in Dest. now rewrite DH,Dest. }
  assert (Good : slot_ok rc s u dest).
  { eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P dest Plan Ctx); change (lf_fn (lc_frame l)) with f; rewrite <- Pm; [exact DI|now right]. }
  assert (Output : output_home pm rc s u d /\ pm_home pm d <> HSlot dest).
  { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Addr). intros ofs Place.
    eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P ofs Plan Ctx); change (lf_fn (lc_frame l)) with f; rewrite <- Pm; [exact DI|now left]. }
  destruct Output as [Out Sep].
  assert (Len : finish = (pc+4)%nat).
  { unfold finish,lines,reads,rflight_store,rstore_key,slot_store,with_slot. rewrite Dest. unfold output_home in Out.
    destruct (nm_find d _); [reflexivity|]. destruct Out as (e & Place & _). now rewrite Place. }
  destruct Roots as (K & ro & arrays & Heap & [Away Homes] & (Current & Retained & Held) & Wait & Scanned & Free).
  assert (Root : SelectRuntime.home_lower w K m ro u (read_at S64 (bytes u) h) (aux_at m (Values.addr base+off))).
  { apply (local_pass_spec _ _ _ _ Params) in Test as (Low & High & Align).
    pose proof (Z.div_mod off 8 ltac:(lia)). pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)).
    pose proof (Homes pl rc Plan Ctx Framed id size base obj root Member Lookup Layout Storage (off/8)) as Cell.
    unfold layout_ok in Layout. rewrite Storage in Layout. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Layout.
    specialize (Cell ltac:(lia)). unfold SelectLocalHomes.local_cap in Cell. replace (8*(off/8)) with off in Cell by lia.
    rewrite (proj2 (Z.leb_le _ _) High) in Cell.
    replace h with (at_slot s (ls_aux obj-8-off)) by (unfold h,at_slot; lia). rewrite (proj1 (body_frame _ _ _ _ _ Image)) in Cell. exact Cell. }
  destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as (state & Rel & _ & History).
  assert (R : exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l))) by (inversion Rel; subst; eexists; eassumption).
  destruct R as [D R].
  assert (Prior : forall n e, In (n,P) (function_temps f) -> needed f (Exec b rest j) n ->
      pm_lower pm n = HSlot e -> e <> dest -> needed f (Exec b ins j) n /\ exists ptr, read_temp pm st n P = Some (WPtr ptr)).
  { intros n e N Need Slot Ne. assert (Earlier : needed f (Exec b ins j) n).
    { assert (Empty : forall xs, prepared_insts xs = [] -> flat_map (fun i => map fst (Validate.inst_temp_defs i)) xs = []).
      { induction xs as [|i xs IH]; [reflexivity|]. destruct i; try discriminate. apply IH. }
      assert (NotQ : n <> q) by (intro E; subst n; pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) Q N); discriminate).
      pose proof (earlier_need md f b (lead ++ check :: gap ++ raw :: locs) rest j n D Valid At) as Prev.
      repeat (rewrite <- app_assoc in Prev; cbn [app] in Prev). apply Prev; [exact R|exact Need|].
      rewrite flat_map_app,(Empty _ Lead). cbn [flat_map]. rewrite flat_map_app,(Empty _ Gap).
      cbn [flat_map]. rewrite (Empty _ Skip). simpl. intuition congruence. }
    split; [exact Earlier|exact (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Rel History N Earlier)]. }
  destruct (Amd64NativeReuseSetup.placed_split _ _ reads (rflight_store rc d) Here) as [ReadAt WriteAt].
  assert (Trace : trace a (PacketTransfer.physical c) lo l reads v (eq (set_reg S64 RAX (read_at S64 (bytes v) p) (set_reg S64 RCX (read_at S64 (bytes v) h) v)))).
  { apply read_pair; try assumption; unfold accessible; now rewrite (proj1 (proj2 Same)). }
  refine (SelectPair.finish_trace_by a mode ge lo _ _ (PacketTransfer.physical c) l pc v reads _ ltac:(intros op [<-|[<-|[]]] t; apply ordinary_here; discriminate) ltac:(discriminate) Trace ReadAt _ _).
  - intros i Range. change (pc < i <= pc+2)%nat in Range. apply Inside. lia.
  - intros t <- _. exists l. split; [apply rt_refl|].
    set (t := set_reg S64 RAX _ _).
    refine (pointer_result_segment_by md a mode ge _ _ (PacketTransfer.physical c) s f pl rc st last locals cs b ins locs rest j m fuel u t (Values.addr base+off) 0 (Values.addr base+off) (Obj base) q d dest _
      [AuxRead;AddressRead] (or_intror eq_refl) Plan Ctx Out Wide Dest DI _ Sep LD Bounds Good (here _ _ _ _ _ _ _ _ Active)
      (proj1 (proj2 Same)) (proj1 Same) _ _ Exact Pass Skip Run Ghost Word WriteAt _ _).
    + intros k J. change (In (d,k) (pm_temps pm)) in J. rewrite Inventory in DI,J.
      exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) J DI).
    + intro I. apply (preserve_body pm rc s last u t); [|exact I].
      destruct Same as (B & M & Reg). split; [exact B|]. split; [exact M|]. intros r O Ne.
      unfold t. rewrite !get_set_reg_other; [now apply Reg|destruct O as [->|[->|[r' ->]]]; try discriminate; destruct r'; discriminate|exact Ne].
    + unfold t. rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range. now rewrite (proj1 Same).
    + change (cuts os md (S (pc+2)) = false). apply Inside. lia.
    + intros out v' next More State M Local Update Words.
      replace (S (S (pc+length reads))) with finish by (change (finish = S (S (pc+2)))%nat; lia).
      assert (Lower : get_reg S64 RCX t = read_at S64 (bytes u) h).
      { unfold t. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range. now rewrite (proj1 Same). }
      rewrite Lower in Update.
      destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _).
      destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Count).
      destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
      destruct (pair_frame_by w md os a c inner s f st st out locals cs b ins rest j m fuel u v' K K ro arrays dest _ _ _ _ Valid At Origins Scanned Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia) Active Plan Ctx Current Wait Free State M Local
        (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H) Heap Root Update (or_intror (conj (SelectAuxPrivate.live_headers w md c l _ _ _ _ Live (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate) Plan Ctx) Words)) Prior)
        as [Frame New].
      destruct (RootEntry.paths _ _ _ _ _ _ _ Program (proj1 Inputs) More Path Replay Reach) as (Later & Again & Open).
      assert (RunReady : frame_ready next).
      { split; [reflexivity|]. split; [intro Bad; change (local_objects f = []) in Bad; now rewrite Bad in Member|]. split; [exact Neg|discriminate]. }
      rewrite Boundary. apply local_leaf. refine (Leaf next v' (Site _) _ Open Account). constructor; try assumption.
      * unfold FixedSender.backed. now rewrite M.
      * exact (Saved v' Local).
      * auto.
      * left. split; [exact Begin|]. apply running; [exact RunReady|now exists s|exact Begin].
      * destruct New as (Heap' & Active' & Parents'). exists K,ro,arrays. split; [exact Heap'|]. split.
        { split; [exact Away|]. refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s
            (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active)) (active_base _ _ _ _ State) Homes eq_refl eq_refl _ _ _).
          - intros pl' rc' P C _. change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in P.
            rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f pl = Some rc') in C.
            rewrite Ctx in C. injection C as <-. split; [exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
            change (untouched_words pm s u v') in Words. rewrite Pm in Words.
            intros ofs Safe Different _. apply Words; [exact (slot_align _ _ _ _ Safe)|exact Different].
          - reflexivity.
          - intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
            intros y Y. destruct (metadata_at _ _ _ _ _ _ _ _ Heap y Y),(metadata_at _ _ _ _ _ _ _ _ Heap' y Y). split; congruence. }
        split; [|exact Parents']. split; [exact Active'|]. eapply SelectForwardKeep.keep_member; [exact Valid|exact Plain|exact Reads|exact Env|exact (proj1 Inputs)|exact Path|
          exact More|exact (fun z (H : K z) => H)|exact Current|exact Retained|exact Held|].
        exact (SelectPointerDemand.held_update w md K m ro s u v' f st out dest _ _ rc d next (body_frame _ _ _ _ _ Image) State eq_refl eq_refl LD Root Update).
      * eapply SelectLocalKeep.private_live; [exact Live|exact (here _ _ _ _ _ _ _ _ Active)|exact (here _ _ _ _ _ _ _ _ Frame)|exact (area _ _ _ _ _ _ _ _ Active)|discriminate|discriminate|reflexivity|reflexivity|reflexivity|].
        split; [reflexivity|]. split; [change (declarations rest = declarations ins); congruence|exact Words].
Qed.
