(** The [[fast-generic-convention|adapter]] saves the packet before it
    calls the private body. We give the body its [[snapshot]], the
    caller's roots and the account of the helper's allocation.

    This proof ends at [ProviderCursor.cursor]. The image driver
    [PacketDriver.enter] follows that cursor. This proof does not run
    the body. The two entries share the machine proof but start the
    IR with different bindings for the named arguments. *)

From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack SelectDriver SelectCall SelectPacket
  SelectFile SelectRoutes SelectRetained SelectGenericWords SelectHomes SelectVariadicStep SelectVariadicRoute
  SelectSnapshotAccess SelectSnapshotArgs SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout
  SelectSnapshotStage SelectSnapshotReceive SelectSnapshotPredict SelectSnapshotPacket SelectSnapshotRun
  SelectSnapshotLines SelectSnapshotSeed SelectSnapshotLive.
From Backend Require SelectRuntime SelectInv OpenLocated PacketRoot PacketTransfer ColdOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectVariadicSave SelectRuntime Amd64Compiled.
From Backend Require ProviderEnter ProviderOpen ProviderCursor ImageOrigin SelectPromotion
  SelectVariadicDepth PacketFacts SelectNamedTarget.
From Backend Require ProviderPrivate ProviderRoot PacketBodyCut.
From Backend Require ProviderScan SelectMapOuter SelectAuxCut SelectForwardWindow Ledger History.
From Backend Require RootInstall ConvertedPrefix ConvertedEnter ConvertedPath MissEntry SelectImport.
From Nanofil Require Import ExternalMachine.
From Backend Require Import SelectFootprint.

(** The entry selects both the values that the private body receives
    and the public execution that justifies those values. *)
Definition source E w md ge c ctx prefix_values path cells :=
  (PacketRoot.Generic.ready w md c /\ prefix_values = firstn (List.length (fn_params (call_function c))) (call_arguments c) /\
    path = OpenLocated.open_reached E md ge c /\ cells = PacketRoot.cells w c) \/
  exists before flags site conv, variadic_func (call_function c) = true /\
    MissEntry.entry w md c before flags site prefix_values conv ctx /\
    path = ConvertedPath.path E md ge c prefix_values (call_arguments c) /\
    cells = (fun K ro args => K = before /\ ro = flags /\ args = SelectImport.buffer_args (site_args site)).

Theorem enter_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c dst outside first bs pl ctx im ws res body target
    prefix_values path cells :
  let g := call_function c in let m := call_memory c in let xs := call_arguments c in
  let callers : list (lframe * Semantics.pending) := [] in
  let s := call_machine c in let sy := Abi.module_symbols md in let lo := layout_of md in
  let n := List.length (fn_params g) in let k := List.length (Abi.fast_params (fn_params g)) in
  let generic := call_label c in let need := 8 * Z.of_nat n in let fn := private_body g in
  let pc := (dst + List.length (check (generic ++ ".short") need) + 1)%nat in
  let fuel := -1 in
  let run := run_by mode BufferEntry.owned result ge lo cut rep c in
  let program := rest generic need ws res in
  source OutsideStep w md ge c ctx prefix_values path cells -> honest w rt -> compiles_to_amd64 md code ->
  label_pc code generic = Some dst -> placed_at code dst (tl (tl (tl (variadic_adapter generic (generic ++ ".body") need ws res)))) ->
  returns_outside a c -> sites_for_by (fun p u => SelectRouting.needs (code:=code) w p /\ reaches mode c p u /\
    forall x, nth_error code p = Some x -> stays mode x u) outside w md (ImageOrigin.lender c) a ->
  fn_blocks g = first::bs -> Abi.public_object g = Some (GenericOnly need ws res) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some ctx ->
  parameters im (allocated_placement g pl ctx) (body_sources g) (incoming_registers pl) = true ->
  linked_word rt (generic ++ ".body") 0 = Some body -> body_read rt code body 8 Read ->
  (forall h mem, SelectRuntime.represents_memory w h mem -> accessible S64 body h = true /\ line_at a (read_at S64 (bytes h) body) = Some target) ->
  (forall state, line_at a (SelectRuntime.word_at state (get_reg S64 RSI state)) = Some target -> stays mode SelectFastCall.indirect_line state) ->
  (target <= pc \/ pc + List.length program <= target)%nat ->
  (forall i, (pc <= i < pc + List.length program)%nat -> cut i = false) ->
  (forall ro b y resume more arr,
    let mem := SelectVariadicStep.promoted m xs b in let ys := prefix_values ++ [SelectVariadicStep.hidden m xs b] in
    let inner := child generic g ys mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    (xs = [] -> b = 0) -> (xs <> [] -> fresh m (packet_request xs) b) ->
    (xs <> [] -> b + req_extent (packet_request xs) <= 2^48) ->
    path next ->
    retained_on w md c next t more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) ys ->
    loaded (lo_place lo g) (bindings fn ys) init ->
    SelectCall.packet fn ys t -> incoming_roots w md more mem ro t (lc_frame next) ->
    (forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    ProviderRoot.root c inner -> PacketBodyCut.resume_at a c t resume ->
    line_at a (address_of a resume) = Some resume ->
    PacketRoot.backed c t -> stack t mod 16 = 8 ->
    PacketBodyCut.body_resident w md c next t -> SelectInv.callers_linked w s t t ->
    History.paid w m mem -> ProviderPromote.reserved_locals w md c mem -> Ledger.account w m mem ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t) -> ProviderCursor.cursor a mode c (fun p v => reaches mode c p v /\
      exists cfg, path cfg /\ run (cut p) cfg p v) dst s.
Proof.
  intros g m xs callers s sy lo n k generic need fn pc fuel run program Source Honest Built Label Placed Out Sites
    Blocks Object Plan Ctx Inputs Link Own Read Local Apart Open Done.
  assert (Labels : unique_labels code = true) by (destruct Built as (os & _ & -> & U); exact U).
  assert (Common : RootInstall.public w md c /\ ProviderOpen.admission a c w md cells /\
    limit s <= stack s - 24 + SelectVariadicDepth.promotion_bound /\ (n <= 32)%nat /\ SelectNamedTarget.separate g = true).
  { destruct Source as [(Ready & _ & _ & ->)|(before & flags & site & conv & Var & Entry & _ & ->)].
    - destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
        (_ & _ & _ & _ & Separate & _ & _ & _ & _ & _ & _ & raw & plan & rc & old & flags & _ & _ & Low & _ &
          _ & _ & _ & _ & (([Few Bound] & _) & _) & _).
      pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Bound))). fold s in Low. fold g n in Few.
      split; [now apply RootInstall.ordinary_public|]. split; [now apply ProviderOpen.ordinary|]. split; [lia|]. split; [lia|exact Separate].
    - destruct (ConvertedPrefix.admission a c w md before flags site prefix_values conv ctx Var Entry) as [Adapter Route].
      destruct (ConvertedPrefix.public _ _ _ _ _ _ _ _ _ _ Entry Adapter Plan Ctx) as (Public & Low & Count).
      destruct Entry as (_ & _ & _ & _ & _ & _ & Sep & _). exact (conj Public (conj Route (conj Low (conj Count Sep)))). }
  destruct Common as (Public & Route & Low & Count & Separate).
  pose proof Public as (_ & Adapter & Preserve & _ & _ & _ & plan & rc & old & flags & _ & _ & _ & [Zero _] & _).
  assert (Var : variadic_func g = true) by (apply Bool.andb_true_iff in Adapter; exact (proj1 Adapter)).
  refine (ProviderOpen.route a mode c _ w md outside dst generic ws res _ Route Honest Built Label Placed Out Sites _).
  intros args before prior u v K ro arrays b mem Cells Saved TLS BX Storage Thread Pair Words Fresh End Empty Root Ext Held
    Shape Parents Slots Top Free Paid Reserved Reach Here.
  split; [exact Reach|]. fold pc in Here |- *.
  assert (Fit : (k <= 64)%nat).
  { unfold k. enough (forall ps, (List.length (Abi.fast_params ps) <= 2 * List.length ps)%nat) by
      (specialize (H (fn_params g)); unfold n in *; lia).
    unfold Abi.fast_params. induction ps as [|[cl id] ps IH]; [easy|]. destruct cl; cbn; lia. }
  assert (Back : PacketRoot.backed c v).
  { intros x X. rewrite (proj1 Storage), (proj1 (proj2 Saved)); [reflexivity|].
    apply ImageOrigin.lender_loan. unfold ImageOrigin.lent. now rewrite Adapter. }
  assert (SP : stack v = stack s - 24).
  { unfold s. rewrite <- (proj1 Saved). apply (registers_kept _ _ _ _ (proj1 Thread)). cbn; intuition discriminate. }
  fold s in Zero.
  assert (Range : 504 <= stack v <= stack s - 24) by (unfold stack_slack in Zero;lia).
  assert (Floor : limit s - stack_slack <= stack v - 504) by (unfold stack_slack;lia).
  enough (After : forall y resume (more : tracked) arr words h,
    let ys := prefix_values ++ [SelectVariadicStep.hidden m xs b] in
    let inner := child generic g ys mem y body (address_of a resume) in let t := call_machine inner in
    let init := seed rt inner im (lo_place lo g) (body_sources g) (bindings fn ys) in
    let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
    path next -> (forall d, K d -> more d) -> (forall kind i, handles K kind i -> handles more kind i) ->
    (forall d e, object_region d (m_regions mem) = Some (mkRegion d e Stack Live) -> more d -> K d) ->
    retained_on w md c next v more ro arr ->
    Forall2 (fun p x => word_at_class (fst p) x = Some x) (fn_params fn) ys ->
    loaded (lo_place lo g) (bindings fn ys) init ->
    (private_change s v t -> limit t - stack_slack <= stack t -> stack t + 8 + pop k <= stack s ->
      SelectCall.packet fn ys t /\ incoming_roots w md more mem ro t (lc_frame next) /\ borrowed c inner /\
      forall i, In (LocStack i) (inputs fn) -> 0 <= i) ->
    stack h = stack v - pop k -> mapped h = mapped v ->
    (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
    (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
    List.length (firstn 4 ws) = List.length words -> bare y = fill bank (firstn 4 ws) words h ->
    line_at a (address_of a resume) = Some resume -> placed_at code resume (finish generic res (pop k)) ->
    (forall i, (resume <= i < resume + List.length (finish generic res (pop k)))%nat -> cut i = false) ->
    run (cut target) next target t).
  { destruct Source as [(Ready & Prefix & Path & Eq)|(sender & bits & site & conv & _ & Entry & Path & Eq)]; subst path cells.
    - subst prefix_values. pose proof Cells as (([Few _] & _) & _ & Packet & _).
      pose proof (Forall2_length (proj2 (PacketFacts.described _ _ _ _ _ _ Packet))) as Len. rewrite length_map in Len.
      destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & Ret & _).
      exact (ProviderEnter.enter (OutsideStep:=OutsideStep) (result:=result) w md a mode ge cut rep c pc v K ro arrays fuel args first bs b
        before prior pl ctx im generic need ws res body target Blocks ltac:(unfold fuel;lia) Ready Back Held Fresh Empty Root eq_refl Pair Words
        Range Floor Cells ltac:(lia) Count Fit Var (proj2 (SelectNamedTarget.separate_spec _ Separate))
        Plan Ctx Inputs Object Ret Link Own (fun h => Read h mem) Local Labels Here Apart Open After).
    - destruct Cells as (Same & Flags & Packet). subst before prior args.
      exact (ConvertedEnter.enter (OutsideStep:=OutsideStep) (result:=result) w md a mode ge cut rep c pc v K ro arrays fuel site prefix_values conv first bs b
        sender bits pl ctx im generic need ws res body target Blocks ltac:(unfold fuel;lia) Entry Back Held Fresh Empty Root eq_refl Pair Words
        Range Floor Count Fit Var (proj2 (SelectNamedTarget.separate_spec _ Separate))
        Plan Ctx Inputs Object Link Own (fun h => Read h mem) Local Labels Here Apart Open After). }
  clear Range Floor.
  - intros y resume more arr words h ys inner t init next Path Grow Handles Prior Heap Canonical Load Args Gap Pages Outside Keep Width Fill Addr Finish Tail.
    pose proof (proj1 (located _ _ a _ _ Addr)) as Last.
    destruct (ProviderPrivate.frame w md c u v y body (address_of a resume) h _ _ Public Low Saved TLS BX Storage Thread Fit
      (address_word _ _ a resume Last) Gap Pages Outside Keep Width Fill) as (Frame & Caller & Private & Backed & Align & Map & Upper).
    change (PacketBodyCut.private_frame s t (pop k)) in Frame.
    pose proof Frame as (Range & _ & Offset & Floor & ThreadT & Limit & Head & _).
    assert (Room : stack t + 8 + pop k <= stack s) by lia.
    destruct (Args Private ltac:(rewrite Limit; lia) Room) as (InPacket & Roots & Borrow & Nonneg).
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Private) as Final.
    pose proof (proj1 (SelectMapOuter.outer_shape _ _ _ Shape (links_held _ _ _ _ _ _ _ _
      (outside_at _ _ _ _ _ _ _ _ Heap)) (proj1 Slots) (metadata_at _ _ _ _ _ _ _ _ Heap))) as Scan.
    pose proof (proj1 Saved) as SavedSP. fold s in SavedSP.
    destruct (ProviderScan.copy w c v t K mem Scan Parents Slots Top Head Map (private_metadata_by _ _ _ _ _ Preserve Private)
      (fun x X => Upper x ltac:(fold s in X; lia))) as [Older Mapped].
    refine (Done ro b y resume more arr Empty Fresh End Path Final Canonical Load InPacket Roots Nonneg
      (conj Adapter (conj Frame Borrow)) _ Addr Backed Align _ _ Paid Reserved (Ledger.advance w m m mem (Ledger.start w m) Paid) Tail).
    + refine (conj Adapter (conj Frame (conj Caller (conj Last (ex_intro _ res (conj _ Finish)))))).
      unfold Abi.public_object in Object. rewrite Var in Object.
      fold g. destruct (Abi.adapter_return (fn_ret g)); inversion Object. reflexivity.
    + exists more,ro,arr. split; [exact Final|]. split; [exact (proj1 (RootInstall.pending_roots w md c next t more ro eq_refl))|].
      split; [exact Roots|]. pose proof (SelectForwardWindow.arrival g first bs None Blocks) as Vacant.
      split; [intros p q ptr [Win _]; now elim (Vacant _ _ _ Win)|].
      split; [intros p q ptr [Win _]; now elim (Vacant _ _ _ Win)|].
      split; [exists []; split; [constructor|exact Head]|]. split.
      * refine (SelectAuxCut.grow _ _ _ _ _ _ _ Mapped _ Handles). intros d obj D Found. split; [now apply Grow|now exists obj].
      * exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Private)) Free).
    + unfold SelectInv.callers_linked. cbn zeta. intros p o Chain.
      assert (Eq : top_link t t = top_link s s) by (unfold top_link at 1; now rewrite ThreadT).
      change (frame_chain t (top_link t t) (word_at t (top_link t t+8)) p o) in Chain.
      rewrite Eq in Chain. destruct (Older _ _ Chain) as (Above & Away & RestLinks). fold s in Above.
      split; [change (stack t + 8 <= p);lia|]. split; [change (p+16 <= tls t \/ tls t+24 <= p);now rewrite ThreadT|exact RestLinks].
Qed.
Definition enter {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt code}
    (a : addresses rt code) (mode : routing a) ge cut rep c dst outside first bs pl ctx im ws res body target
    (Ready : PacketRoot.Generic.ready w md c) :=
  enter_by (OutsideStep:=OutsideStep) (result:=result) w md a mode ge cut rep c dst outside first bs pl ctx im ws res body target
    _ _ _ (or_introl (conj Ready (conj eq_refl (conj eq_refl eq_refl)))).
