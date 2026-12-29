(** A pointer load can recover a pointer to an object that the program
    has freed. The next [[check]] must still be able to read a header.
    We follow the [[lower]] from the shadow array into its new slot. *)

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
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
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

Theorem pointer_load_run : SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  run_family w md os a ge hs fam_pointer_load.
Proof.
  intros Honest Valid Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  destruct (access_site true pointer_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (pointer_shape x e Test) as (p & ptr & delta & side & d & idx & Good & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals].
  destruct Phase as [inner fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r z Resume _ _].
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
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
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := Let d P (RawLoadPointer 0 [AuxRead;LowerResolve;AddressRead]) [Tmp q]).
    set (check := original_guard q ptr side 8 Read 8 prior).
    set (ins := prefix_code p ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw. destruct delta; cbn [prefix_code app];
        repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    clear Point. subst pt.
    assert (End : (start os x + List.length (emitted x))%nat =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + List.length (emitted x))%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
    assert (Eq : emitted x = checked_lines (context x) p delta side 8 Read 8
      (flat_map (pointer_load_effect (rc_cx (context x)) (b_label b) idx) [AuxRead;LowerResolve;AddressRead] ++
        rflight_store (context x) d)).
    { unfold emitted. rewrite Act,(proj1 Aligned). apply Lines. }
    rewrite Eq in Interior,End,Placed.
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
    { eapply checked_use. exact F. }
    pose proof Program as (_ & Plain & Reads & Env).
    destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready Path) as [_ [D R]].
    destruct (reached_live _ _ _ _ _ Valid Plain Reads Env Ready Path) as (state & Rel & _ & History).
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge c cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,DI,Q.
    pose proof (Typed _ _ Ready Reach p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_offset ge x pm st entry u delta c m Pm Body Index Bounds
      ltac:(intros sub name IsIndex; subst delta; exact (Typed _ _ Ready Reach name L (or_intror (or_introl eq_refl)))))
      as (amount & AtIndex & Offset).
    { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
    destruct (read_base a c lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
      as (baseAddr & cap & Input & Lower & Bits & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotP S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    assert (GoodSlot : slot_ok (context x) entry u dest).
    { eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P dest Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now right]. }
    assert (Output : output_home pm (context x) entry u d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Addr). intros ofs Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P ofs Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    destruct Output as [Out Sep].
    destruct Roots as (K & ro & arrays & H & Exclude & (Live & Retained & Homes) & Wait & Scanned & Free).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Initial Strip Live) as (_ & _ & Current).
    rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ slotP Honest Current PI Use Bits LP) as [Root Link].
    assert (HereHeap : retained_on w md c cur u K ro arrays) by (destruct H; now constructor).
    refine (pointer_segment os md x a hs ge (rep os md (inv w md os a ge)) w c entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p baseAddr slotP delta amount cap (start os x)
      ptr q d dest idx K ro arrays side prior Built Labels X Frame Kind Plan Ctx Out Wide Dest DI (fun j => U _ _ j DI) Sep LD
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost
      (Move _) Fits Offset Slot Access Input Lower Root Link
      HereHeap Bounds GoodSlot Rep (report_at w md os a c entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
        Ready Active Plan Ctx Body Current PI Use Bits LP)
      (conj Count (fun _ => conj Program (conj Ready (conj Reach (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip)))))
      Placed Interior _).
    intros out v more arr lw k next More State M Local Grow OldLive Kept New Update Words.
    assert (Prior : forall n e, In (n,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) n ->
      pm_lower pm n = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) (lead ++ ins) (b_jump b)) n /\
        exists ptr, read_temp pm st n P = Some (WPtr ptr)).
    { intros n h Class Later SlotN Ne. rewrite Inventory in Q.
      pose proof (pointer_earlier md (fn x) pm (b_label b) p ptr delta lead gap locs (trail ++ extra) rest (b_jump b)
        q d n h dest D side prior Valid At R Lead Gap Skip Last F Q LD Class Later SlotN Ne) as Earlier.
      split; [exact Earlier|exact (needed_pointer _ _ _ _ _ _ _ Valid Plain Env Ready Rel History Class Earlier)]. }
    destruct (pair_frame w md os a c entry (fn x) st st out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
      u v K more ro arr dest lw k _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Ready Active Plan Ctx Live Wait Free State M Local Grow
      ltac:(destruct Kept; now constructor) New Update Prior) as [Frame' Resident].
    rewrite End, Cut'. apply leaf. split.
    + now apply Site'.
    + constructor; try assumption.
      * exists ticks,init,first. split; [exact Negative|]. split; [exact Start|].
        eapply SelectLiveness.append_core; [exact Path|exact (local_run _ _ _ _ _ More)].
      * exact (replay_local _ _ _ _ _ _ _ Program Ready Replay More).
      * unfold backed. rewrite M. exact Map.
      * apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|].
        split; [exact Neg|discriminate].
      * destruct Resident as (Heap & Active' & Parents'). exists more,ro,arr. split; [exact Heap|].
        split; [exact (SelectLocalHeapWrite.exclude_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx Exclude OldLive)|].
        split; [|exact Parents'].
        split; [exact Active'|]. eapply SelectForwardKeep.keep; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Initial|
          exact More|exact Grow|exact Live|exact Retained|exact Homes|].
        exact (SelectPointerDemand.held_update w md more m ro entry u v (fn x) st out dest lw k (context x) d next
          (body_frame _ _ _ _ _ Body) State eq_refl eq_refl LD New Update).
      * eapply SelectLocalKeep.private_live; [exact Locals| |exact (area _ _ _ _ _ _ _ _ Active)|discriminate|discriminate|reflexivity|reflexivity|reflexivity|].
        -- intro Top. change (cs = []) in Top. pose proof (continuation _ _ _ _ _ _ _ _ Active) as Cont. subst cs. exact Cont.
        -- split; [reflexivity|]. split; [|exact Words]. symmetry.
           exact (access_declarations lead p ptr delta gap q side 8 Read 8 prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
End File.
