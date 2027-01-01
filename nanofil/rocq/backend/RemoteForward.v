(** A forwarded access reads the original pointer rather than the name
    of its earlier check. The packet replay supplies permission even
    when the allocator kept the original only for this use. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Nanofil Require Doomed.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLoadResult SelectLoadLine SelectStoreForm SelectStoreLine SelectStoreResult SelectStoreRetained SelectStore
  SelectLet SelectCompare SelectFootprint SelectInv SelectForwardUse SelectForwardAddress SelectForwardForm SelectForwardSite.
From Backend Require Import SelectPointerRead SelectPointerResult SelectPointerFrame SelectPointerLive
  SelectShadowKeep SelectSpill SelectTyped LocatedNeed SelectTerms.
From Backend Require SelectLocalHeapWrite SelectLocalKeep LocatedCuts LocatedForward SelectPollPath Amd64NativeReuseSetup Amd64Reused.
From Backend Require Import SelectRouting SelectAccessSetup SelectLiveness.
From Backend Require RootForwardEvidence SelectPointerForm RemotePayload BufferedStoreRetained ConvertedChild ConvertedInvoke
  RootPointerHomes.
From Backend Require Import RootStoreResult.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require LocatedCuts LocatedFrameDemand ConvertedCut ConvertedDelivery RemoteSnapshot
  RemoteReplay MissEntry ConvertedLive BufferEntry PacketTransfer ProviderLoan ProviderRoot
  SelectForwardKeep SelectPointerDemand RemoteStore BufferedClearPayload RootReuse LocatedBindings
  LocatedMemory SelectTyped BufferBody.

Definition reads e := match e with
  | EPlain _ (PInst (FReused (ALoad _ _ _ _ _ | ALoadPointer _ _ _ _))) => true
  | _ => false end.
Definition item x e := forward_item x e && reads e.
Definition accepts := access_family true item.

Lemma reading_only x e xs raw : item x e = true -> selected_chunk (prepared_insts xs) e ->
  filter unlocated xs = [raw] -> forall w off d q, raw <> RawStore w off d (Tmp q).
Proof.
  unfold item, forward_item. rewrite andb_true_iff. intros [Test Read] Pick Only.
  repeat match type of Test with match ?v with _ => _ end = _ => destruct v eqn:?; try discriminate end.
  all: destruct (original_reuse _ _ _ _ Pick eq_refl) as (lead & orig & trail & proofName & _ & _ & _ & Eq & Source);
    rewrite Only in Eq; injection Eq as ->; first [apply load_source in Source|apply SelectPointerForm.pointer_source in Source];
    rewrite Source; discriminate.
Qed.

Theorem access E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u
    inner entry :
  let rep := ConvertedChild.combined E w md os a mode ge c ys call in
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  fam_forward x = true -> (accepts x = true \/ BufferedStoreRetained.scalar w c) ->
  site os md x l pc -> frame_ready l ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u -> ConvertedInvoke.direct md c inner l u ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l -> resident w md c l u ->
  ConvertedCut.anchor w md os a c ys inner u -> active_frame w md os a inner entry l u ->
  (forall next j v, (exists y, site os md y next j) -> item_start os md j -> frame_ready next ->
    SelectRep.active md entry next v -> private_step ge (layout_of md) entry l u next v -> rep c next j v) ->
  (forall next j v d, (exists y, site os md y next j) -> item_start os md j -> frame_ready next ->
    local_path ge (layout_of md) [d] l next -> lc_mem next = lc_mem l -> lc_callers next = lc_callers l ->
    lf_fn (lc_frame next) = lf_fn (lc_frame l) -> preserves_locals (layout_of md) entry l u next v ->
    mapped v = mapped u -> local_bytes entry u v -> resident w md c next v ->
    active_frame w md os a inner entry next v -> rep c next j v) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md)
    rep c false l pc u.
Proof.
  intros rep Honest Built Labels Program Entry Ok Allowed Site (Doom & Objects & Neg & _) Child Direct Replay
    (K & ro & arrays & Ret & Exclude & (Prior & Retained & Homes) & Wait & Scanned & Free) Anchor Active Scalar Pointer.
  pose proof Child as (_ & _ & _ & _ & _ & _ & _ & _ & Locals & _).
  refine (ProviderLoan.transfer a mode E (ConvertedDelivery.returned E w ge call) ge (layout_of md) c
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  rename mode into route, c into outer, E into OutsideStep.
  set (mode := ProviderLoan.restricted a route).
  pose proof Entry as ((Parent & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Low & Apart & _) & _).
  pose proof Anchor as (pl0 & base0 & resume0 & _ & _ & _ & _ & Return & _ & _ & Loan & _).
  assert (Root : ProviderRoot.root outer inner) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Below. destruct Root as (_ & (_ & _ & _ & _ & TLS & Lim & Top & _) & _).
  destruct (bounds_at _ _ _ _ _ _ _ _ Active) as [Height Limit].
  destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Callers).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  set (c := PacketTransfer.physical outer).
  assert (Bounds : within c entry) by (change (stack entry <= stack (call_machine outer) /\ limit entry = limit (call_machine outer)); lia).
  set (lo := layout_of md) in *.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (access_site true forward_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [-> Site]. destruct l as [[f st locals doom pt] cs m fuel].
  cbn [lc_frame lc_fuel lf_fn lf_at lf_doomed] in Fn,Doom,Neg,Site. subst f doom.
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
  pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
  destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk _].
  destruct (forward_shape _ _ _ Test Chunk) as (p & delta & lead & raw & trail & q & kind & need &
    Code & Lead & Trail & Only & Raw & Base & Shape).
  assert (WriteLaw : forall t d, raw = RawStore t delta d (Tmp q) -> BufferedStoreRetained.scalar w outer).
  { intros t d Eq. destruct Allowed as [OnlyReads|Stable]; [|exact Stable].
    unfold accepts,access_family in OnlyReads. rewrite Act in OnlyReads. apply andb_true_iff in OnlyReads as [Read _].
    exact (False_rect _ (reading_only _ _ _ _ Read Chunk Only t delta d q Eq)). }
  unfold forward_base in Base. cbn zeta in Base.
  destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
  rewrite !andb_true_iff in Base. destruct Base as [[[[Fits PI] PH] Same] PlaceP]. apply temp_member in PI.
  destruct (same_source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act B Aligned Prefix Only Raw Same) as [Source Use].
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
  destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
    as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
  rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point,Use.
  set (ins := raw :: (trail ++ extra) ++ rest).
  assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)) by (rewrite Point; cbn [app]; now rewrite (app_assoc trail extra rest)).
  clear Point. subst pt. cbn [app] in Use. rewrite (app_assoc trail extra rest) in Use.
  assert (End : (start os x + List.length (emitted x))%nat =
    (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
     List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
  { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
    cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
  assert (Interior : forall j, (start os x < j < start os x + List.length (emitted x))%nat -> cuts os md j = false).
  { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
    unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
  unfold emitted in Placed,Interior,End. rewrite Act in Placed,Interior,End.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof (valid_function_temps _ _ Valid At) as Unique.
  set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
  assert (Home : forall src, nm_find p (rc_reg (context x)) = Some src -> pm_home pm p = HReg src).
  { intros src Reg. rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc.
    unfold kept in PH. now rewrite PH,Reg. }
  assert (LP : pm_lower pm p = HSlot slotP).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
    unfold kept in PH. now rewrite PH,Slot. }
  assert (Body : body pm (context x) entry st u).
  { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
    cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
  assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
  assert (Decl : SelectLocalPrefix.declarations (lead ++ ins) = SelectLocalPrefix.declarations rest).
  { rewrite (skip_declarations _ _ Lead). unfold ins. destruct raw; try discriminate; exact (skip_declarations _ _ Last). }
  set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  destruct (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay) as [Past Inputs].
  destruct (BufferedClearPayload.follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Past Strip Prior) as (_ & Present & Demand).
  assert (Current : body_demands w md cur u K ro).
  { split; [exact Demand|]. eapply SelectForwardKeep.keep_body with (w:=w); [exact Valid|exact Plain|exact Reads|exact Env|exact Past|
      exact Strip|exact (fun _ h => h)|exact Prior|exact Retained|exact Homes|]. intros. left. split; [simpl; tauto|reflexivity]. }
  assert (Ready : forall l, body_history md l -> exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l))).
  { intros l (s & Link & _). inversion Link; subst. eexists; eassumption. }
  destruct (Ready cur Present) as [D Defined].
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Strip) as Now.
  assert (Forward : RootForwardEvidence.forward_at md cur).
  { refine (RootForwardEvidence.body_forward md ge cur Valid Present _).
    intro Checked. destruct Now as (Fit & _ & n & fr & initial & _ & _ & _ & _ & Witness).
    destruct (Witness Checked) as (s & _ & H). split; [exact Fit|now exists s]. }
  destruct (Forward (b_label b) raw _ (b_jump b) q kind delta need p eq_refl eq_refl Raw Source)
    as ([addr cap] & Q & Input & Pass).
  assert (OriginAt : read_temp pm st p P = Some (WPtr (mkPtr addr cap)) /\
    lower_on K m ro u (SelectRuntime.word_at u (get_reg S64 RBP u-slotP)) cap).
  { destruct Use as [Use|Held].
    - assert (Live : LocatedNeed.needed (fn x) (Exec (b_label b) ins (b_jump b)) p).
      { eapply block_use; [exact Defined|].
        assert (Skip : filter unlocated lead = []) by (apply length_zero_iff_nil; now rewrite source_length,Lead).
        rewrite filter_app,Skip in Use. exact Use. }
      exact (forward_home w md K m ro u (lc_frame cur) p (mkPtr addr cap) slotP
        (proj1 Current) PI (fun k J => LocatedCuts.unique_class _ _ _ _ Unique J PI) Live (Input Live) LP).
    - assert (HP : pm_home pm p <> HGhost q false).
      { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc. unfold kept in PH. rewrite PH.
        destruct (nm_find p _) eqn:Reg; [discriminate|].
        unfold SelectLet.has_location in PlaceP. rewrite Reg in PlaceP.
        destruct (slot (rc_cx (context x)) (KTmp p)) eqn:Loc; [discriminate|discriminate PlaceP]. }
      assert (Win : SelectForwardWindow.forward_window md (lc_frame cur) p q (mkPtr addr cap)).
      { refine (held_at md x b eb off pre g post lead raw ((trail ++ extra) ++ rest) st locals None p q _ slotP D
          Valid At (nth_error_In _ _ B) Pm Aligned Prefix _ Lead Defined PI HP LP Q Held).
        rewrite Code,Tail,<- app_assoc. cbn [app]. now rewrite (app_assoc trail extra rest). }
      destruct Current as (_ & Retain & HeldHome). split.
      + exact (HeldHome p q _ Win).
      + destruct (Retain p q _ Win slotP LP) as (Kept & Native & _).
        left. left. split; [exact Native|now right]. }
  destruct OriginAt as [ReadP Root]. cbn [ptr_addr ptr_cap lc_mem cursor] in Pass.
  assert (H : retained_on w md outer cur u K ro arrays) by (destruct Ret; constructor; assumption).
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  pose proof (eq_trans (SelectLiveness.pointer_view _ _ st _ Valid At PI) ReadP) as Lookup.
  change (lookup p (view pm st) = Some (WPtr (mkPtr addr cap))) in Lookup.
  rewrite <- Inventory in PI.
  destruct (read_base a c lo x pm entry st u p slotP None 0 Pm PH (proj2 (andb_true_iff _ _) (conj PlaceP eq_refl)) PI LP Body
    (ex_intro _ _ (conj Lookup (conj ReadP eq_refl))) eq_refl Bounds)
    as (base & tag & Found & _ & _ & Small & Move).
  { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
      cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
  rewrite Lookup in Found. injection Found as <- <-.
  destruct Shape as [(tail & Transfer & Lines)|(d & dest & idx & Eq & Dst & Wide & Dest & DI & DH & Lines)].
  2: { subst raw. injection Raw as <- <-.
       rewrite Lines in Placed,Interior,End.
       apply temp_member in DI. rewrite <- Inventory in DI.
       assert (LD : pm_lower pm d = HSlot dest).
       { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,kept in *. now rewrite DH,Dest. }
       assert (Output : output_home pm (context x) entry u d /\ pm_home pm d <> HSlot dest).
       { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
         eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P ofs Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
       destruct Output as [Out Sep].
       assert (Good : slot_ok (context x) entry u dest).
       { eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P dest Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now right]. }
       assert (Access : slot_access (context x) c entry m u slotP S64 Read).
       { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
         eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
       set (read := flat_map (pointer_load_effect (rc_cx (context x)) (eb_label eb) idx) load_effects).
       set (tail := read ++ rflight_store (context x) d).
       assert (Len : List.length tail = 19%nat).
       { unfold tail,rflight_store,rstore_key,slot_store,with_slot. rewrite Dest. unfold output_home in Out.
         destruct (nm_find d _); [reflexivity|]. destruct Out as (ofs & Place & _). now rewrite Place. }
       unfold rflight_load in Placed,Interior,End. rewrite <- app_assoc in Placed,Interior,End.
       fold read tail in Placed,Interior,End.
       set (first := cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel).
       set (adjust := Amd64Reused.offset_lines delta) in *.
       refine (setup_segment_by a c lo first entry (context x) p addr None 0 slotP u mode ge (cuts os md)
         _ (start os x) (adjust ++ tail) cur
         (Move first) Slot Access (local_run _ _ _ _ _ Strip)
         Placed ltac:(destruct adjust; discriminate) Interior _).
       intros Size Here A C _. cbn [address_lines] in Size. rewrite Size,(length_app adjust tail),Len in End,Interior.
       set (i := (S (S (start os x)) + List.length adjust)%nat).
       set (s := set_reg S64 RCX (read_at S64 (bytes u) (get_reg S64 RBP u - slotP))
         (set_reg S64 RAX (raw_address addr 0) u)).
       refine (adjust_address_by a mode ge lo (cuts os md) _ c cur s
         (S (S (start os x))) addr delta tail Fits (eq_trans A Small) Here _ _).
       { apply Interior. unfold adjust in *. lia. }
       intros v After Keep Effective Lower. fold s in C. rewrite C in Lower.
       destruct (Amd64NativeReuseSetup.placed_split _ _ read (rflight_store (context x) d) After) as [ReadAt WriteAt].
       destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ (retained_heap _ _ _ _ _ _ _ _ H) Root ltac:(lia) Pass)
         as (id & obj & EqId & _ & _ & _ & _ & Identity).
       unfold SelectRuntime.word_at in EqId,Root. rewrite EqId in Root,Lower.
       refine (pointer_read_segment_by a mode ge lo (cuts os md) _ c cur i v u
         (rc_cx (context x)) (eb_label eb) idx w md K ro arrays id cap q addr (raw_address addr delta)
         Labels ReadAt _ (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Root Identity (proj1 Keep) (proj1 (proj2 Keep)) Effective Lower (or_introl eq_refl) Q Pass _).
       - change (forall h, (i < h < i + 17)%nat -> cuts os md h = false). intros. apply Interior. unfold i in *. lia.
       - clear Same. intros t lower Same Data Word Lowered SourceAt.
         destruct (retain_read _ _ _ _ _ _ _ _ _ _ _ _ H Root Identity Pass Lowered SourceAt) as (more & arr & Grow & Handles & OldLive & State & New).
         change (run_by mode (OutsideStep:=OutsideStep) FileCall.owned (fun _ => ConvertedDelivery.returned OutsideStep w ge call outer) ge lo (cuts os md)
           (ProviderLoan.next a route OutsideStep (ConvertedDelivery.returned OutsideStep w ge call) ge lo outer (cuts os md) rep)
           c (cuts os md (i+17)%nat) cur (i+17)%nat t).
         rewrite (Interior (i+17)%nat) by (unfold i; lia).
         assert (Ghost : SelectAccessStep.only_ghosts st st) by (split; [intros h a' Cell _; now exists h|now split]).
         refine (pointer_result_segment_by md a mode ge (cuts os md) _ c entry (fn x)
           (lowered x) (context x) st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u t
           addr delta (raw_address addr delta) cap q d dest (i+17)%nat load_effects (or_introl eq_refl) Plan Ctx Out Wide Dest DI _ Sep LD
           Bounds Good (ex_intro _ (lowered x) (ex_intro _ (context x)
           (conj Plan (conj Ctx Body)))) (eq_trans (proj1 (proj2 Same)) (proj1 (proj2 Keep)))
           (eq_trans (proj1 Same) (proj1 Keep)) _ Data eq_refl Pass Last (rt_refl _ _ _) Ghost Q WriteAt _ _).
         + intros k J. change (In (d,k) (pm_temps pm)) in J. rewrite Inventory in DI,J.
           exact (LocatedCuts.unique_class _ _ _ _ Unique J DI).
         + intro Body0. eapply preserve_body; [exact Same|]. eapply preserve_body; [exact Keep|].
           apply scratch_body; [apply scratch_body; auto|auto].
         + apply Interior. unfold i. lia.
         + intros out machine next More State' M Local Update Words.
           replace (S (S (i+17))) with (start os x + S (S (List.length adjust + 19)))%nat by (unfold i; lia). rewrite Word in Update.
           assert (All : local_path ge lo [d] first next) by (eapply rt_trans; [exact (local_prefix _ _ _ _ _ Strip)|exact More]).
           change (tls (call_machine outer) + 24 <= limit (call_machine outer) - stack_slack \/ stack (call_machine outer) + 8 <= tls (call_machine outer)) in Apart.
           destruct (pair_frame_by w md os a outer inner entry (fn x) st st out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
             u machine K more ro arr dest lower _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia)
             Active Plan Ctx Prior Wait Free State' M Local Grow Handles OldLive ltac:(destruct State; now constructor) New Update (or_intror (conj
               (RootPointerHomes.prior_headers _ _ _ _ _ _ _ _ _ _ u _ _ Active Locals ltac:(discriminate) Plan Ctx ltac:(intros ? ? ? ?; reflexivity)) Words)))
             as [AfterFrame (Heap' & Live' & Parents)].
           { intros name ofs Class Need Home' Ne.
             destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Past All) as (_ & _ & Carry).
             change (pm_lower pm name = HSlot ofs) in Home'.
             assert (Other : ~ In name [d]) by (intros [Eq'|[]]; subst name; congruence).
             destruct (Carry name Need Class Other ofs Home') as [Old _]. split; [exact Old|exact (Inputs name Class Old)]. }
           rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
           refine (Pointer _ _ _ d _ Begin _ All eq_refl eq_refl eq_refl _ M Local _ AfterFrame).
           * now apply Site'.
           * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
           * exact (conj eq_refl (conj (eq_sym Decl) Words)).
           * exists more,ro,arr. split; [exact Heap'|]. split.
             { split; [exact (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) OldLive)|].
               eapply RootPointerHomes.result_homes; [exact Active|exact (here _ _ _ _ _ _ _ _ AfterFrame)|exact Plan|exact Ctx|exact (proj2 Exclude)|
                 reflexivity|reflexivity|reflexivity| |exact Words|].
               - intros ? ? ? ?. reflexivity.
               - intros lw' cap' Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
                 intros y' Y'. destruct (metadata_at _ _ _ _ _ _ _ _ Ret y' Y'), (metadata_at _ _ _ _ _ _ _ _ Heap' y' Y'). split; congruence. }
             split; [|exact Parents].
             split; [exact Live'|]. eapply SelectForwardKeep.keep_body with (w:=w); [exact Valid|exact Plain|exact Reads|exact Env|exact Past|
               exact All|exact Grow|exact Prior|exact Retained|exact Homes|].
             exact (SelectPointerDemand.held_update w md more m ro entry u machine (fn x) st out dest lower _ (context x) d next
               (body_frame _ _ _ _ _ Body) State' eq_refl eq_refl LD New Update). }
  assert (AddrCell : st (pm_home pm p) = CWord (WInt addr)).
  { unfold read_temp in ReadP. destruct (st (pm_home pm p)) as [[z| |]| |]; try discriminate.
    destruct (st (pm_lower pm p)); congruence. }
  assert (Address : forall src, nm_find p (rc_reg (context x)) = Some src -> get_reg S64 (home_register src) u = addr).
  { intros src Reg. pose proof (Home src Reg) as HP. rewrite HP in AddrCell.
    destruct (body_homes _ _ _ _ _ Body p P (HReg src) PI (or_introl (eq_sym HP))) as [_ Bits].
    rewrite AddrCell in Bits. exact Bits. }
  rewrite Lines in Placed,Interior,End.
  assert (Nonempty : tail <> []).
  { clear -Transfer. destruct Transfer as [d k t z Width Dst _ _|t v z k Width Class Frame Data].
    - destruct (load_decode (context x) d _ _ _ _ Width eq_refl) as (line & op & -> & _). discriminate.
    - exact (store_nonempty _ _ _ _ Width). }
  cbn [SelectAccessStep.index_base] in Move. rewrite Small in Move.
  refine (forward_move_by a mode ge lo (cuts os md) _ c _ cur u (start os x)
    (context x) p addr delta tail Fits Placed (local_run _ _ _ _ _ Strip) Nonempty Interior Address (Move _) Small _).
  intros pc v PastBase Len Payload SameHomes Exact. rewrite Len in Interior,End. rewrite <- Exact in Pass.
  assert (State : active md entry cur u) by (exists (lowered x),(context x); auto).
  assert (Ghost : SelectAccessStep.only_ghosts st st) by (split; [intros h a' Cell _; now exists h|now split]).
  clear Lines. destruct Transfer as [d k t z Width Dst DI DH|t d z k Width Class Link Data].
  - assert (Size : access_size_align (XLoad t) = (operand_size z,1)).
    { destruct t as [| | | |[]], k; try discriminate; injection Width as <-; reflexivity. }
    rewrite Size in Pass. cbn [fst snd] in Pass. apply temp_member in DI.
    rewrite <- Inventory in DI.
    assert (HD : integer_destination pm (context x) c entry m u d).
    { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
      apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d k ofs Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    refine (payload_segment_by md a mode ge (cuts os md) _ c entry (fn x) (lowered x)
      (context x) st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u v (get_reg S64 RAX v) cap
      (operand_size z) Read 1 q addr delta d t k z pc Plan Ctx Width HD DI _
      State (proj1 SameHomes) (proj1 (proj2 SameHomes)) _ (heap_read c lo _ u v z K ro arrays _ cap q addr (operand_size z) Read 1
        Heap Root (or_introl eq_refl) Q (Z.le_refl _) Pass)
      (Z.le_refl _) Pass Last (rt_refl _ _ _) Ghost Q (eq_sym Exact) Payload _ _).
    + intros k' J. change (In (d,k') (pm_temps pm)) in J. rewrite Inventory in DI,J.
      exact (LocatedCuts.unique_class _ _ _ _ Unique J DI).
    + intros s OldBody. eapply preserve_body; eassumption.
    + intro Bound. apply Interior. lia.
    + intros next out More [_ [last ->]] State' [Mem [_ [Origin' [Mapping Keep]]]] [Eff [results [Steps [Preserved Flow]]]].
      rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
      refine (Scalar _ _ _ _ Begin _ State' _).
      * now apply Site'.
      * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * split; [exact Eff|]. exists results. split; [eapply rt_trans; [exact (local_prefix _ _ _ _ _ Strip)|exact Steps]|].
        split; [exact (conj eq_refl (conj (eq_sym Decl) (proj2 (proj2 Preserved))))|].
        split; [exact (proj1 Flow)|]. intros n h cap0 Place Al Cell.
        destruct (proj2 Flow n h cap0 Place Al Cell) as [Unchanged|[(src & ptr & off0 & Cl & Need & Rest)|Zero]]; [now left| |right; right; exact Zero].
        right. left. exists src,ptr,off0. split; [exact Cl|]. split; [|exact Rest].
        destruct (Ready _ Past) as [D0 Initial].
        eapply earlier_need; [exact Valid|exact At|exact Initial|exact Need|].
        clear -Lead. induction lead as [|z zs IH]; [auto|]. destruct z; try discriminate. exact (IH Lead).
  - pose proof (WriteLaw t d eq_refl) as Stable.
    assert (Size : access_size_align (XWidth t) = (operand_size z,1)).
    { destruct t; try discriminate; injection Width as <-; reflexivity. }
    rewrite Size in Pass. cbn [fst snd] in Pass.
    assert (DataOK : store_operand pm (context x) c entry u k d).
    { apply (store_home x pm c entry u k d Pm Bounds Data). intros name cls ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    assert (Sub : forall y, reserved (call_machine inner) y -> reserved (call_machine c) y).
    { change (forall y, reserved (call_machine inner) y -> reserved (call_machine outer) y).
      unfold reserved,cc. rewrite TLS,Lim. intuition lia. }
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    destruct (written_live _ _ _ _ _ _ _ _ z Heap Root Pass) as (ident & obj & EqBase & Kept & Found & Alive & Lo & High).
    rewrite EqBase in Lo.
    refine (store_payload_by md a mode ge (cuts os md) _ c (fn x) (context x)
      st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u v K ro arrays _ cap q addr
      (operand_size z) 1 q addr delta d t k z pc entry ls (call_machine inner) Width Class DataOK Chain Body Link Room
      (proj1 SameHomes) (proj1 (proj2 SameHomes)) _ Heap Root (Doomed.raw_access_uses _ _ _ _ _ Raw) Q (Z.le_refl _) Pass Last (rt_refl _ _ _) Ghost Q
      (eq_sym Exact) (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Now)) Payload Nonempty _ _ _).
    + intros OldBody. eapply preserve_body; eassumption.
    + intros i Between. apply Interior. lia.
    + intros _ y Reserved. pose proof (protected_at _ _ _ _ _ _ _ _ H y
        (SelectRuntime.protect_reserved _ _ _ _ _ _ _ (Sub _ Reserved)) _ _ Kept Found) as [Away _]. unfold operand_size. lia.
    + intros val out next More Saved State' Mapping Store Permit.
      rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
      refine (RemotePayload.finish OutsideStep w md os a ge route outer ys call _ _ _ _ x inner entry st locals cs
        (b_label b) lead ins rest (b_jump b) m fuel u out K ro arrays ls st (get_reg S64 RAX v) z val ident obj _ _ Honest Program Entry
        Stable Child Anchor Direct Decl Exclude At Plan Ctx Active Body Chain Callers Ret Wait Scanned Free (conj Prior (conj Retained Homes))
        (rt_trans _ _ _ _ _ Strip More) Saved State' Mapping Store Kept Found Alive Lo High _ Begin _).
      * now apply Site'.
      * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
Qed.
