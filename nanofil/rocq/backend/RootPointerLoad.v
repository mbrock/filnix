(** A pointer load can recover a pointer to an object that the program
    has freed. The next [[check]] must still be able to read a header.
    We follow the [[lower]] from the shadow array into its new slot. *)

From Stdlib Require Import String List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectAtomicRoots SelectGetterResult SelectAccessStep SelectLiveness SelectRuntimePoll.
From Backend Require SelectLocalState.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLet SelectCompare SelectFootprint SelectInv LocatedNeed SelectTyped
  SelectPointerForm SelectPointerLive SelectPointerFrame SelectPointerSegment SelectTerms.
From Backend Require SelectLocalHeapWrite SelectLocalKeep LocatedCuts LocatedFrameDemand SelectPollPath.
From Backend Require Import SelectRouting.
From Backend Require Import RootReadWindow RootAccessPath RootAccessRun RootPointerSegment.
From Backend Require RootAtomicRoots RootReadFacts RootEntry RootReturn RootCarry RootSaved RootPaths RootKind
  PacketRoot PacketTransfer Ledger OpenLocated ProviderRoot ColdOrigin RootSegment ImageOrigin BufferEntry
  AdapterExit ProviderLoan SelectFamilies RootPointerHomes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Theorem pointer_load (mode : routing a) : unique_labels (output_lines os) = true ->
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  forall x c inner l pc u (rel : function_call -> lconfig -> nat -> machine -> Prop),
  PacketRoot.adapter c = true -> fam_pointer_load x = true -> site os md x l pc -> cuts os md pc = true ->
  reaches mode c pc u -> RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site os md y next j) -> RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c inner next j v ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rel c next j v) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (AdapterExit.checked OutsideStep w ge) ge lo (cuts os md) rel c false l pc u.
Proof.
  intros Labels Honest Built x c inner l pc u rel Adapter Ok Site Cut Machine Inv OpenPath Account Leaf.
  destruct (pointer_site os md x Built Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (pointer_shape x e Test) as (p & ptr & delta & side & d & idx & es & Good & Cases & Lines & Source).
    destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
      as (entry & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & Objects & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Block & Placed & Interior & [Cut' Begin] & Site').
    pose proof (proj1 Site) as X. pose proof (proj1 (RootCut.program _ _ _ _ _ _ _ _ _ _ _ _ _ Inv)) as Valid.
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src).
    destruct (access_interval true _ p ptr delta q side 8 Read 8 old _ All Src I)
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q ptr side 8 Read 8 prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      destruct delta; [right; apply in_or_app; right|]; now left. }
    set (raw := Let d P (RawLoadPointer 0 es) [Tmp q]).
    set (check := original_guard q ptr side 8 Read 8 prior).
    set (ins := prefix_code p ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
    assert (Pt : SelectLayout.source g ++ extra ++ rest = lead ++ ins).
    { rewrite Code. unfold ins,check,raw. destruct delta; cbn [prefix_code app];
        repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    rewrite Pt in Active,Inv,OpenPath,Account |- *.
    pose proof Inv as [Facts Outside Origin Program Path Replay Map Anchor _ _ Roots Locals Bank].
    pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Anchor) as Setup.
    pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
    pose proof (RootReadFacts.inputs _ _ _ Ready) as Inputs.
    pose proof (conj (proj1 (ProviderLoan.physical _ _ _ Ready)) (proj1 (RootSaved.limits _ _ _ _ Setup))) as Loan.
    destruct (RootPaths.frame _ _ _ _ _ _ _ _ Adapter Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (Parent & Bounds & Saved).
    pose proof (ProviderRoot.below _ _ Parent) as Below.
    destruct Parent as (_ & (_ & _ & _ & _ & TLS & Limit & Top & _) & _).
    pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Parents0).
    destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
    unfold ImageOrigin.backed,ImageOrigin.lent in Map. rewrite Adapter in Map.
    set (phys := PacketTransfer.physical c).
    assert (Eq : emitted x = checked_lines (context x) p delta side 8 Read 8
      (flat_map (pointer_load_effect (rc_cx (context x)) (b_label b) idx) es ++
        rflight_store (context x) d)).
    { unfold emitted. rewrite Act,(proj1 Aligned). apply Lines. }
    rewrite Eq in Interior,Cut',Begin,Site',Placed.
    unfold pointer_ok in Good. cbn zeta in Good.
    destruct (base_ok (context x) p delta) eqn:Base; [|discriminate].
    destruct (slot (rc_cx (context x)) (KLower (KTmp p))) as [slotP|] eqn:Slot; [|discriminate].
    destruct (slot (rc_cx (context x)) (KLower (KTmp d))) as [dest|] eqn:Dest; [|discriminate].
    destruct (access_offset_ok x delta) eqn:Index; [|discriminate].
    rewrite !andb_true_iff, negb_true_iff in Good. destruct Good as [[[[[[[[Addr Frame] Kind] Wide] PI] PH] DI] DH] Fold].
    apply temp_member in PI,DI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (Home : pm_lower pm p = HSlot slotP /\ pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home, key_pm_loc.
      unfold kept in PH,DH. now rewrite PH,DH,Slot,Dest. }
    destruct Home as (LP & LD).
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    assert (F : folded pm p ptr delta).
    { destruct delta; [|now apply name_eqb_true in Fold]. apply andb_true_iff in Fold as [D H].
      apply temp_member in D. apply negb_true_iff in H. unfold kept in H. unfold folded. rewrite Inventory.
      split; [exact D|]. split; [intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J D)|].
      rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home. now rewrite H. }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    assert (Use : In p (next_uses (lf_at (lc_frame cur)))).
    { unfold cur,ins,check. cbn [cursor lf_at lc_frame]. now apply (SelectAccessPath.checked_use pm). }
    pose proof Program as (_ & Plain & Reads & Env).
    destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Path) as (state & Rel & _ & History).
    assert (R : exists D, LocatedLive.ready (fn x) D (Exec (b_label b) (lead ++ ins) (b_jump b))) by (inversion Rel; subst; eexists; eassumption).
    destruct R as [D R].
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge c cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,DI,Q.
    pose proof (RootReturn.typed w md ge c cur Program Ready Reach p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_offset ge x pm st entry u delta phys m Pm Body Index Bounds
      ltac:(intros sub name IsIndex; subst delta; apply (RootReturn.typed w md ge c cur Program Ready Reach name L); destruct sub; first [now left | right; now left]))
      as (amount & AtIndex & Offset).
    { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
        cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
    destruct (read_base a phys lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
      as (baseAddr & cap & Input & Lower & Bits & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) phys entry m u slotP S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    assert (GoodSlot : slot_ok (context x) entry u dest).
    { eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P dest Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now right]. }
    assert (Output : output_home pm (context x) entry u d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Addr). intros ofs Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P ofs Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    destruct Output as [Out Sep].
    destruct Roots as (K & ro & arrays & H & Exclude & (Live & Retained & Homes) & Wait & Scanned & Free).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (RootReadFacts.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env (proj1 Inputs) Initial Strip Live) as (_ & _ & Current).
    rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ slotP Honest Current PI Use Bits LP) as [Root Link].
    assert (HereHeap : retained_on w md c cur u K ro arrays) by (destruct H; now constructor).
    assert (Prior : forall n e, In (n,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) n ->
      pm_lower pm n = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) (lead ++ ins) (b_jump b)) n /\
        exists ptr, read_temp pm st n P = Some (WPtr ptr)).
    { intros n h Class Later SlotN Ne. rewrite Inventory in Q.
      pose proof (pointer_earlier md (fn x) pm (b_label b) p ptr delta lead gap locs (trail ++ extra) rest (b_jump b)
        q d n h dest D side prior es Valid At R Lead Gap Skip Last F Q LD Class Later SlotN Ne) as Earlier.
      split; [exact Earlier|exact (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Rel History Class Earlier)]. }
    assert (Earlier : RootAccessPath.reuse_at md ge cur side prior).
    { exact (conj Count (fun _ => ex_intro _ c (conj Program (conj Inputs (conj Reach
        (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip)))))). }
    destruct Cases as [->|[-> Check]].
    2: {
      set (firstLoad := cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel).
      set (tail := flat_map (pointer_load_effect (rc_cx (context x)) (b_label b) idx) [AtomicRead] ++ rflight_store (context x) d).
      destruct (access_path ge md (fn x) st locals cs (b_label b) gap locs (raw :: (trail ++ extra) ++ rest) (b_jump b)
        m fuel p ptr delta amount q baseAddr cap side 8 Read 8 prior K ro arrays u _ Earlier
        (retained_heap _ _ _ _ _ _ _ _ HereHeap) Root Offset Gap Skip F Input Lower Fits ltac:(lia) Q (fun j => U _ _ j Q) Ghost Inventory)
        as [Half Guard].
      refine (RootAccessRun.checked_prefix_by (result:=AdapterExit.checked OutsideStep w ge) (fun _ _ _ _ h => h) os md x a mode ge lo rel w c entry firstLoad firstLoad u K ro arrays p (index_base delta baseAddr) slotP delta amount cap side 8 Read 8 (start os x) tail
        Built Labels X Frame Kind (RootAccessRun.report_at w md os a phys inner entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
          Loan TLS Active Plan Ctx Body Current PI Use Bits LP) (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Root Link (Move _) Slot Access (rt_refl _ _ _) Half _ Placed Interior _ _).
      - unfold supported_check. intuition lia.
      - intros why Fail. destruct (Guard _ Fail) as (z & Run & Final). exists z. split; [|exact Final].
        eapply rt_trans; [exact (local_run _ _ _ _ _ Strip)|exact Run].
      - intros i z Pass Here Finish Bytes MapZ AddrZ BaseZ Keep Arrive Open. rewrite Open by discriminate.
        destruct (Guard ok Pass) as (last & Path' & Only & Value).
        assert (Len : List.length tail = 8%nat).
        { unfold tail,rflight_store,rstore_key,slot_store,with_slot. rewrite Dest. unfold output_home in Out.
          destruct (nm_find d _); [reflexivity|]. destruct Out as (e' & Place & _). now rewrite Place. }
        fold tail in Finish,Interior,Cut'. rewrite Len in Finish.
        assert (Range : (start os x <= i)%nat).
        { unfold checked_lines in Finish. rewrite !length_app,Len in Finish. lia. }
        destruct (@SelectFamilies.origin_address md os rt a Built x "c"%string X (or_introl eq_refl)) as (loc & Symbol & Size). rewrite <- Pm in Check.
        refine (RootAtomicRoots.atomic_roots_by a c inner ge mode rel i u z w md K ro arrays entry (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel
          (lowered x) (context x) loc _ cap (raw_address (index_base delta baseAddr) amount) idx d Valid (ex_intro _ os (conj Built (conj eq_refl Labels)))
          Honest Setup Outside At Plan Ctx Check Active Map H Live Wait Scanned Free Symbol Size Root Pass Bytes MapZ (Keep _ _ _ Body)
          AddrZ BaseZ (Arrive Machine) Here _ _).
        + intros. apply Interior. lia.
        + intros t more arr after AX Back FrameT Change HeapT LiveT Parents Slots Lock New Grow Handles OldLive KeepWords Stores.
          destruct (here _ _ _ _ _ _ _ _ FrameT) as (pl & rc & Plan' & Ctx' & BodyT).
          cbn [after SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',BodyT. rewrite Plan in Plan'. injection Plan' as <-.
          rewrite Ctx in Ctx'. injection Ctx' as <-.
          assert (GoodT : slot_ok (context x) entry t dest).
          { eapply (slots _ _ _ _ _ _ _ _ FrameT _ _ d P dest Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
            rewrite <- Pm; [exact DI|now right]. }
          assert (OutT : output_home pm (context x) entry t d /\ pm_home pm d <> HSlot dest).
          { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Addr). intros ofs Place.
            eapply (slots _ _ _ _ _ _ _ _ FrameT _ _ d P ofs Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
              rewrite <- Pm; [exact DI|now left]. }
          refine (ProviderLoan.transfer a mode OutsideStep (AdapterExit.checked OutsideStep w ge) ge lo c (cuts os md) rel (cuts os md) (fun _ h => h) false firstLoad (i+5)%nat t _).
          refine (helper_moves_by md a (ProviderLoan.restricted a mode) ge (cuts os md) _ phys entry (fn x) (lowered x) (context x) last locals cs (b_label b) firstLoad
            (trail ++ extra) rest (b_jump b) m fuel t d (RawLoadPointer 0 [AtomicRead]) [Tmp q] dest (i+5)%nat _ _ (aux_at m (raw_address (index_base delta baseAddr) amount))
            Plan Ctx (proj1 OutT) Wide Dest DI (fun j => U _ _ j DI) Sep LD Bounds GoodT _ _ Last ltac:(discriminate) _ AX eq_refl Stores _ _ _).
          * destruct BodyT as [Image Fr]. constructor; [|exact Fr]. intros n k h Member Occ. specialize (Image n k h Member Occ).
            destruct h as [r|e'|]; [destruct r; cbn [after_poll]; try rewrite (proj1 (proj2 Only)); exact Image|cbn [after_poll]; now rewrite (proj2 (proj2 Only))|exact I].
          * apply local_prefix. eapply rt_trans; [exact Strip|exact Path'].
          * intros fr Env'. cbn [inst_step op_arg_classes map2_option value_x]. rewrite Env',Value.
            cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
            assert (Same : raw_address (raw_address (index_base delta baseAddr) amount) 0 = raw_address (index_base delta baseAddr) amount).
            { unfold raw_address. rewrite Z.add_0_r,Z.mod_mod by lia. reflexivity. }
            change (access_res m (raw_address (index_base delta baseAddr) amount) cap 8 Read 8 = Some ok) in Pass. now rewrite Same,Pass.
          * apply Interior. lia.
          * apply Interior. lia.
          * intros out v next More State M Private (Written & Cap & Away & Same) Words.
            assert (Update : SelectPointerDemand.lower_update (context x) entry t v st out dest (get_reg S64 RDX t) (aux_at m (raw_address (index_base delta baseAddr) amount))).
            { split; [exact Written|]. split; [exact Cap|]. split; [exact Away|].
              intros e' k Ne Al Read. rewrite <- (proj2 (proj2 Only)). exact (Same e' k Ne Al Read). }
            destruct (pair_frame_by w md os a c inner entry (fn x) st (after_poll st t) out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
              t v K more ro arr dest _ _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia) FrameT Plan Ctx LiveT Parents Lock State M Private Grow Handles OldLive
              HeapT New Update (or_intror (conj (RootPointerHomes.prior_headers _ _ _ _ _ _ _ _ _ _ _ _ _ Active Locals
                ltac:(discriminate) Plan Ctx ltac:(intros e' Safe _ _; apply KeepWords; destruct Safe; constructor; assumption)) Words)) Prior) as [Frame' Resident].
            replace (S (S (S (i+5)))) with (i+8)%nat by lia. rewrite Finish,Cut'. apply as_tree,SelectRun.leaf.
            unfold ProviderLoan.next. rewrite Cut'. apply RootSegment.local_leaf.
            destruct (RootEntry.paths _ _ _ _ _ _ _ Program (proj1 Inputs) More Initial Replay OpenPath) as (Later & Again & Open').
            refine (Leaf next _ v (Site' next eq_refl eq_refl) _ Open' Account). constructor; try assumption.
            -- unfold ImageOrigin.backed,ImageOrigin.lent. rewrite Adapter,M. exact Back.
            -- refine (RootCarry.carry _ _ _ _ _ _ Adapter _ _ Setup Anchor _).
               eapply rt_trans; [apply rt_step,RootSaved.spill; exact Change|].
               apply rt_step,RootSaved.spill. exact (outer_change inner entry t v (bounds_at _ _ _ _ _ _ _ _ FrameT) M Private).
            -- intros _ _. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
            -- left. split; [exact Begin|]. apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
            -- destruct Resident as (Heap' & Active' & Parents'). exists more,ro,arr. split; [exact Heap'|].
               split.
               { split; [exact (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) OldLive)|].
                 eapply RootPointerHomes.result_homes; [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx|exact (proj2 Exclude)|
                   reflexivity|reflexivity|reflexivity| |exact Words|].
                 - intros e' Safe _ _. apply KeepWords. destruct Safe. constructor; assumption.
                 - intros lw' cap' Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
                   intros y' Y'. destruct (metadata_at _ _ _ _ _ _ _ _ H y' Y'), (metadata_at _ _ _ _ _ _ _ _ Heap' y' Y'). split; congruence. }
               split; [|exact Parents']. apply at_cut; [|exact Active'].
               set (before := lead ++ prefix_code p ptr delta gap (check :: locs)).
               apply (SelectForwardKeep.past_helper (fn x) D (b_label b) before raw (trail ++ extra) rest (b_jump b)); [|discriminate|exact Last].
               unfold before. rewrite <- app_assoc. unfold ins in R. destruct delta; cbn [prefix_code app]; try rewrite <- (app_assoc gap); exact R.
            -- eapply SelectLocalState.carry; [exact Locals|reflexivity|reflexivity|reflexivity|discriminate|discriminate| |auto|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Frame'))|].
               ++ symmetry. exact (access_declarations lead p ptr delta gap q side 8 Read 8 prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
               ++ intros pl rc f Lower' Context LayoutName k Layout. unfold f in Lower',Context,Layout. cbn [SelectCopy.at_inst lc_frame lf_fn] in Lower',Context,Layout.
                  rewrite Plan in Lower'. injection Lower' as <-. rewrite Ctx in Context. injection Context as <-.
                  eapply SelectLocalKeep.kept_binding; [exact Layout|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
                  intros e' Safe Away' _. rewrite (Words e' (slot_align _ _ _ _ Safe) ltac:(cbn [SelectCopy.at_inst lc_frame lf_fn] in Away'; rewrite <- Pm in Away'; exact Away')).
                  apply KeepWords. destruct Safe. constructor; assumption.
    }
    refine (ProviderLoan.transfer a mode OutsideStep (AdapterExit.checked OutsideStep w ge) ge lo c (cuts os md) rel (cuts os md) (fun _ h => h) false _ (start os x) u _).
    refine (pointer_segment_by (result:=fun _ => AdapterExit.checked OutsideStep w ge c) (fun _ _ _ _ h => h) os md x a (ProviderLoan.restricted a mode) ge _ w phys entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p baseAddr slotP delta amount cap (start os x)
      ptr q d dest idx K ro arrays side prior c eq_refl Built Labels X Frame Kind Plan Ctx Out Wide Dest DI (fun j => U _ _ j DI) Sep LD
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost
      (Move _) Fits Offset Slot Access Input Lower Root Link
      HereHeap Bounds GoodSlot Rep (report_at w md os a phys inner entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
        Loan TLS Active Plan Ctx Body Current PI Use Bits LP) Earlier Placed Interior _).
    intros out v more arr lw k next More State M Local Grow Handles OldLive Kept New Update Words.
    destruct (pair_frame_by w md os a c inner entry (fn x) st st out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
      u v K more ro arr dest lw k _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia) Active Plan Ctx Live Wait Free State M Local Grow Handles OldLive
      ltac:(destruct Kept; now constructor) New Update (or_intror (conj
        (RootPointerHomes.prior_headers _ _ _ _ _ _ _ _ _ _ u _ _ Active Locals ltac:(discriminate) Plan Ctx ltac:(intros ? ? ? ?; reflexivity)) Words)) Prior) as [Frame' Resident].
    unfold load_effects in Cut'. rewrite Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply RootSegment.local_leaf.
    destruct (RootEntry.paths _ _ _ _ _ _ _ Program (proj1 Inputs) More Initial Replay OpenPath) as (Later & Again & Open').
    refine (Leaf next _ v (Site' next eq_refl eq_refl) _ Open' Account). constructor; try assumption.
      * unfold ImageOrigin.backed,ImageOrigin.lent. rewrite Adapter,M. exact Map.
      * exact (Saved v Local).
      * intros _ _. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * left. split; [exact Begin|]. apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|].
        split; [exact Neg|discriminate].
      * destruct Resident as (Heap & Active' & Parents'). exists more,ro,arr. split; [exact Heap|].
        split.
        { split; [exact (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) OldLive)|].
          eapply RootPointerHomes.result_homes; [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx|exact (proj2 Exclude)|
            reflexivity|reflexivity|reflexivity| |exact Words|].
          - intros ? ? ? ?. reflexivity.
          - intros lw' cap' Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
            intros y' Y'. destruct (metadata_at _ _ _ _ _ _ _ _ H y' Y'), (metadata_at _ _ _ _ _ _ _ _ Heap y' Y'). split; congruence. }
        split; [|exact Parents'].
        split; [exact Active'|]. eapply SelectForwardKeep.keep_member; [exact Valid|exact Plain|exact Reads|exact Env|exact (proj1 Inputs)|exact Initial|
          exact More|exact Grow|exact Live|exact Retained|exact Homes|].
        exact (SelectPointerDemand.held_update w md more m ro entry u v (fn x) st out dest lw k (context x) d next
          (body_frame _ _ _ _ _ Body) State eq_refl eq_refl LD New Update).
      * eapply SelectLocalKeep.private_live; [exact Locals|exact (here _ _ _ _ _ _ _ _ Active)|exact (here _ _ _ _ _ _ _ _ Frame')|exact (area _ _ _ _ _ _ _ _ Active)|discriminate|discriminate|reflexivity|reflexivity|reflexivity|].
        -- split; [reflexivity|]. split; [|exact Words]. symmetry.
           exact (access_declarations lead p ptr delta gap q side 8 Read 8 prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
Qed.
End File.
