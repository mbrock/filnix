(** A load or store may rely on a [[check]] several instructions back.
    We use the IR permission at the access itself and compare its
    pointer with the address that the processor computes. *)
From Backend Require BufferedStore.
From Backend Require BufferedBase BufferedAdvance BufferedSegment BufferedLet BufferedUpdate BufferedStoreRetained BufferedStoreFrame BufferedScan BufferedFrame FixedSender FixedPublic FixedAnchor.
From Backend Require BufferedOrigin.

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
From Backend Require Import SelectRouting SelectAccessSetup.
From Backend Require RootAccessPath RootAdvance RootPush RootForwardEvidence RootStore ColdOrigin.
From Backend Require Import RootStoreResult SelectStack.
From Backend Require RootStoreFrame RootStoreRetained RootSaved RootCarry RootCut RootKind RootReadFacts RootScan RootPaths
  ProviderLoan PacketTransfer ProviderRoot PacketRoot AdapterExit AdapterCases ProviderDelivery BufferEntry RootReturn RootUpdate Ledger SelectFamilies.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Theorem forward_run_by {how : BufferedOrigin.binding} (route : routing a) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  forall x outer inner l pc u, BufferedOrigin.buffered outer = true -> fam_forward x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] outer inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge outer l -> Ledger.account w (call_memory outer) (lc_mem l) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route outer) outer false l pc u.
Proof.
  intros Honest Valid Built Labels x outer inner l pc u Adapter Ok Site Inv Actual Account. apply BufferedSegment.provider.
  refine (ProviderLoan.transfer a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge lo outer
    (cuts os md) _ (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  destruct (access_site true forward_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Facts Outside Origin Program Path Replay Map Anchor _ Phase Roots Locals _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (FixedPublic.inputs _ _ _ _ Valid Facts) as Inputs.
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { rewrite Start in Suffix. now elim (SelectFamilies.fresh_cut md os Built x X). }
  destruct Phase as [callee fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function callee)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate. }
  2: { subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia. }
  subst pc. destruct l as [[f st locals doom pt] cs m fuel].
  destruct Control as (Doom & Objects & Neg & _).
  cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as [Bounds _].
    pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (Below & _ & Thread & Lim & Top & _ & Intact).
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Sep0 & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (chain0 & Stack0 & _).
  destruct (chain_bounds _ _ _ _ _ _ Stack0) as (High0 & Limit0 & Thread0).
  assert (Apart : tls entry + 24 <= limit entry - stack_slack \/ stack entry + 8 <= tls entry) by lia.
  assert (Sub : forall y, reserved (call_machine inner) y -> reserved (call_machine c) y).
  { change (forall y, reserved (call_machine inner) y -> reserved (call_machine outer) y).
    unfold reserved,cc. rewrite Thread,Lim. intuition lia. }
  pose proof (BufferedBase.prior _ _ _ _ Setup) as Survive.
  pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
  destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk _].
  destruct (forward_shape _ _ _ Test Chunk) as (p & delta & lead & raw & trail & q & kind & need &
    Code & Lead & Trail & Only & Raw & Base & Shape).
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
  pose proof Roots as (K & ro & arrays & Ret & Exclude & Old & Parents & Scanned & Free). pose proof Program as (_ & Plain & Reads & Env).
  pose proof (BufferedScan.active_shape _ _ _ _ a inner outer entry (cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u K ro arrays Valid Setup Origins Map At Active Ret (proj1 Scanned)) as CoverMap.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env (proj1 Inputs) Path Strip Old) as [Reach Current].
  destruct (RootPush.reached_ready _ _ _ cur Valid Plain Reads Env (proj1 Inputs) Reach) as [_ [D Defined]].
  pose proof (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip) as History.
  pose proof (RootForwardEvidence.current_forward md ge outer cur Valid Plain Reads Env (fun _ _ _ => History)) as Forward.
  destruct (Forward (b_label b) raw _ (b_jump b) q kind delta need p (proj1 Inputs) Reach eq_refl eq_refl Raw Source)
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
         change (run_by mode (OutsideStep:=OutsideStep) FileCall.owned (fun _ => BufferedBase.checked OutsideStep w ge outer) ge lo (cuts os md)
           (ProviderLoan.next a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge lo outer (cuts os md)
             (BufferedBase.either w md os a how OutsideStep ge route outer)) c (cuts os md (i+17)%nat) cur (i+17)%nat t).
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
           destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as (state & Rel & _ & Trace).
           destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as [_ [D0 Initial]].
           assert (Prior : forall n e, In (n,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) n ->
             pm_lower pm n = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) (lead ++ ins) (b_jump b)) n /\
               exists ptr, read_temp pm st n P = Some (WPtr ptr)).
           { intros n h Class Later SlotN Ne. enough (Earlier : needed (fn x) (Exec (b_label b) (lead ++ ins) (b_jump b)) n).
             { split; [exact Earlier|exact (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Rel Trace Class Earlier)]. }
             set (defs := fun i => map fst (inst_temp_defs i)).
             assert (EmptyDefs : forall xs, prepared_insts xs = [] -> flat_map defs xs = []).
             { induction xs as [|z xs IH]; [reflexivity|]. destruct z; try discriminate. apply IH. }
             pose proof (earlier_need md (fn x) (b_label b) (lead ++ Let d P (RawLoadPointer delta load_effects) [Tmp q] :: trail ++ extra)
               rest (b_jump b) n D0 Valid At) as Back. rewrite <- app_assoc in Back. cbn [app] in Back.
             apply Back; [exact Initial|exact Later|]. fold defs. rewrite flat_map_app,(EmptyDefs _ Lead).
             cbn [flat_map]. rewrite (EmptyDefs _ Last). simpl. intuition congruence. }
           destruct Old as (Live & Retained & Homes).
           destruct (pair_frame_by w md os a outer inner entry (fn x) st st out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
             u machine K more ro arr dest lower _ _ _ Valid At Origins Scanned Preserve (Z.lt_le_incl _ _ Below) Thread Top Bounds Apart Active Plan Ctx Live Parents Free State' M Local Grow Handles OldLive
             ltac:(destruct State; now constructor) New Update (or_intror (conj
               (SelectAuxPrivate.live_headers _ _ _ _ _ _ _ _ Locals Rep ltac:(discriminate) Plan Ctx) Words)) Prior) as [Frame' Resident].
           assert (All : local_path ge lo [d] first next) by (eapply rt_trans; [exact (local_prefix _ _ _ _ _ Strip)|exact More]).
           rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
           refine (BufferedUpdate.advance (how:=how) OutsideStep w md os a ge route outer inner _ _ u next _ machine entry [d]
             Adapter Inv Actual Account All eq_refl _ _ Frame' _ _ _ Begin _).
           * unfold FixedSender.backed. now rewrite M.
           * intros y Y. rewrite Local by (right; left; unfold BufferedFrame.window in Y; lia). now apply Intact.
           * destruct Resident as (Ret' & Active' & Parents'). exists more,ro,arr. split; [exact Ret'|].
             split.
             { split; [exact (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) OldLive)|].
               eapply (SelectAuxCut.result_homes _ _ _ _ _ inner); [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx|exact (proj2 Exclude)|
                 reflexivity|reflexivity|reflexivity| |exact Words|].
               - intros ? ? ? ?. reflexivity.
               - intros lw' cap' Before'. eapply home_change; [exact Before'|reflexivity|auto|auto|auto|].
                 intros y' Y'. destruct (metadata_at _ _ _ _ _ _ _ _ Ret y' Y'), (metadata_at _ _ _ _ _ _ _ _ Ret' y' Y'). split; congruence. }
             split; [|exact Parents'].
             split; [exact Active'|]. eapply SelectForwardKeep.keep_member; [exact Valid|exact Plain|exact Reads|exact Env|exact (proj1 Inputs)|exact Path|
               exact All|exact Grow|exact Live|exact Retained|exact Homes|].
             exact (SelectPointerDemand.held_update w md more m ro entry u machine (fn x) st out dest lower _ (context x) d next
               (body_frame _ _ _ _ _ Body) State' eq_refl eq_refl LD New Update).
           * eapply SelectLocalKeep.private_live; [exact Locals|exact (here _ _ _ _ _ _ _ _ Active)|exact (here _ _ _ _ _ _ _ _ Frame')|exact (area _ _ _ _ _ _ _ _ Active)|discriminate|discriminate|reflexivity|reflexivity|reflexivity|].
             -- exact (conj eq_refl (conj (eq_sym Decl) Words)).
           * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
           * now apply Site'. }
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
    + intros next out More [_ [last ->]] State' [Mem [Callers [Origin' [Mapping Keep]]]] [Eff [results [Steps [Preserved Flow]]]].
      rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
      split; [reflexivity|]. split; [now apply Site'|]. left. exists inner.
      refine (let h := BufferedAdvance.advance OutsideStep w md os a ge (FixedAnchor.tail w md os a how) how outer inner Adapter _ entry _ u _ out _ _ Origins Inv Actual Active At ltac:(discriminate) State' _ _ Begin in conj (proj1 h) (conj (proj2 h) Account)).
      * split; [exact Eff|]. exists results. split; [eapply rt_trans; [exact (local_prefix _ _ _ _ _ Strip)|exact Steps]|].
        split; [exact (conj eq_refl (conj (eq_sym Decl) (proj2 (proj2 Preserved))))|].
        split; [exact (proj1 Flow)|]. intros n h cap0 Place Al Cell.
        destruct (proj2 Flow n h cap0 Place Al Cell) as [Unchanged|[(src & ptr & off0 & Cl & Need & Rest)|Zero]]; [now left| |right; right; exact Zero].
        right. left. exists src,ptr,off0. split; [exact Cl|]. split; [|exact Rest].
        destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as [_ [D0 Initial]].
        eapply earlier_need; [exact Valid|exact At|exact Initial|exact Need|].
        clear -Lead. induction lead as [|z zs IH]; [auto|]. destruct z; try discriminate. exact (IH Lead).
      * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - assert (Size : access_size_align (XWidth t) = (operand_size z,1)).
    { destruct t; try discriminate; injection Width as <-; reflexivity. }
    rewrite Size in Pass. cbn [fst snd] in Pass.
    assert (DataOK : store_operand pm (context x) c entry u k d).
    { apply (store_home x pm c entry u k d Pm Bounds Data). intros name cls ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    destruct (written_live _ _ _ _ _ _ _ _ z Heap Root Pass) as (ident & obj & EqBase & Kept & Found & Alive & Low & High). rewrite EqBase in Low.
    refine (store_payload_by md a mode ge (cuts os md) _ c (fn x) (context x)
      st st locals cs (b_label b) ins (trail ++ extra) rest (b_jump b) m fuel u v K ro arrays _ cap q addr
      (operand_size z) 1 q addr delta d t k z pc entry ls (call_machine inner) Width Class DataOK Chain Body Link Room
      (proj1 SameHomes) (proj1 (proj2 SameHomes)) _ Heap Root (Doomed.raw_access_uses _ _ _ _ _ Raw) Q (Z.le_refl _) Pass Last (rt_refl _ _ _) Ghost Q
      (eq_sym Exact) (BufferedLet.typed w md ge outer cur how Program Facts Reach) Payload Nonempty _ _ _).
    + intros OldBody. eapply preserve_body; eassumption.
    + intros i Between. apply Interior. lia.
    + intros _ y Reserved. pose proof (protected_at _ _ _ _ _ _ _ _ H y
        (SelectRuntime.protect_reserved _ _ _ _ _ _ _ (Sub _ Reserved)) _ _ Kept Found) as [Away _]. unfold operand_size. lia.
    + intros val out next More Saved State' Mapping Store Allowed.
      destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env (proj1 Inputs) Reach More Current) as [Later Now].
      destruct (BufferedStore.store_after w md os a x outer inner entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u out K ro arrays ls st
        (get_reg S64 RAX v) z val _ obj (BufferedAccess.prepared _ _ _ _ Setup) (BufferedStoreRetained.ordinary_scalar _ _ _ Ready)
        Survive Plan Ctx Active Body Chain Callers H Parents Scanned CoverMap Free Saved State' Mapping
        Store Kept Found Alive Low High Now Exclude) as (After & Resident & Words).
      rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
      refine (BufferedUpdate.advance (how:=how) OutsideStep w md os a ge route outer inner _ _ u next _ out entry []
        Adapter Inv Actual Account (rt_trans _ _ _ _ _ Strip More) eq_refl _ _ After Resident _ _ Begin _).
      * unfold FixedSender.backed. now rewrite Mapping.
      * intros y Y. transitivity (bytes u y); [rewrite Store; apply write_bytes_outside|now apply Intact].
        pose proof (proj1 (BufferedFrame.range _ _ _ _ _ how _ _ Adapter _ y Facts Anchor Y)) as InStack.
        pose proof (proj1 (protected_at _ _ _ _ _ _ _ _ H y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ InStack) _ _ Kept Found)).
        unfold operand_size in High. lia.
      * eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After))|exact Plan|exact Ctx|exact Room|exact Words|exact Decl|exact (proj1 Exclude)|exact Kept|exact Found|reflexivity|].
        -- intros y Away. split; [|reflexivity]. unfold store_bytes. cbn [m_bytes].
           destruct ((get_reg S64 RAX v <=? y) && (y <? get_reg S64 RAX v + operand_size z)) eqn:Inside; [|reflexivity].
           rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside. unfold operand_size in Inside. lia.
      * split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * now apply Site'.
Qed.
End File.
