(** The collector can change the set of live [[root|roots]] between a
    pointer check and the write. Both replays then resume at the same
    point in the private body or its fixed child. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLet SelectCompare SelectFootprint SelectInv SelectTerms
  SelectClearForm SelectClearTrace SelectClearSegment SelectClearPayload SelectClearStep.
From Backend Require LocatedCuts LocatedFrameDemand SelectPollPath.
From Backend Require Import SelectRouting.
From Backend Require Import BufferedClearSegment RootAccessPath.
From Backend Require RootReuse LocatedBindings LocatedMemory SelectTyped SelectLocalState.
From Backend Require BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require BufferedAccess BufferedBase FixedSender ConvertedCut ConvertedDelivery RemoteSnapshot RemoteReplay MissEntry ConvertedLive LinkedIR.
From Backend Require BufferedOrigin.
From Backend Require PacketTransfer BufferBody Ledger History SelectBank BufferedStoreRetained BufferedClearPayload BufferedClearAfter.

Definition full i := match i with
  | Let _ A (HalfCheck _ _ _ _ _ | Renew _ _ _ _ | RenewHull _ _ _ _) _ => false
  | _ => true end.
Definition accepts x := fam_variable x && match action x with
  | Instruction ord _ _ _ => match nth_error (fn_blocks (fn x)) ord with
    | Some b => forallb full (b_insts b) | None => false end
  | _ => false end.

(** The converted packet starts a typed execution. At a reused check,
    the replay of that execution supplies the earlier capability and
    rules out an unchecked alias failure. *)
Lemma guard w md ge c ys call before flags0 words rc0 l side prior :
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l -> prior_count side prior -> guard_at md ge l side prior.
Proof.
  intros Program Entry Replay Count. split; [exact Count|]. intros _ next Path.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Path) as Later.
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Later)) as Past.
  pose proof (ConvertedLive.parameters _ _ _ _ _ _ _ _ _ Entry) as Params.
  destruct Entry as ((Member & _ & _ & Body & _) & _).
  destruct Program as (V & Plain & Reads & Env). pose proof Env as [G Canon].
  destruct Later as (Fit & Empty & fuel & fr & st & _ & Frame & _ & _ & Witness).
  refine (RootReuse.current_reuse md ge next V Plain Reads Env Past Fit Empty _).
  intro Checked. destruct (Witness Checked) as (state & Run & Link & Inv).
  exists state. split; [exact Link|]. split; [exact Inv|].
  assert (Initial : LocatedBindings.state_form md (mkConfig fr [] (call_memory c) fuel)).
  { split; [exact I|exact (LocatedBindings.entry_form md _ (ys,call_arguments c) fr V Member Params Frame)]. }
  assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel)))
    by exact (BufferBody.memory_ok _ _ _ Body).
  enough (LocatedMemory.canonical_memory (c_mem state) /\ LocatedBindings.state_form md state) by tauto.
  clear -Run V G Canon Initial Bytes. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
  destruct (IHRun1 Initial Bytes). now apply IHRun2.
Qed.

Theorem write E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u root entry rep :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  BufferedStoreRetained.pointer w c -> (fam_variable x || fam_clear x) = true -> site os md x l pc -> reaches mode c pc u ->
  frame_ready l -> RemoteReplay.replay E md ge c ys l -> RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  Ledger.account w (call_memory c) (lc_mem l) -> balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  FixedSender.backed c u -> resident w md c l u -> SelectLocalState.live w md c l u ->
  ConvertedCut.anchor w md os a c ys root u -> active_frame w md os a root entry l u ->
  (forall next j v, (exists y, site os md y next j) -> item_start os md j -> frame_ready next ->
    lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
    RemoteReplay.replay E md ge c ys next -> RemoteReplay.replay LinkedIR.E_boundary md ge c ys next ->
    Ledger.account w (call_memory c) (lc_mem next) -> balance w true c (lc_frame next) (lc_callers next) (lc_mem next) ->
    FixedSender.backed c v -> resident w md c next v -> SelectLocalState.live w md c next v ->
    ConvertedCut.anchor w md os a c ys root v -> active_frame w md os a root entry next v -> rep c next j v) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md)
    rep c false l pc u.
Proof.
  intros Honest Built Labels Program Entry Outside Stable Ok Site Machine
    Control Actual Replay Account Bank Map Roots Locals Anchor Active Exit.
  pose proof Entry as ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & Upper & _ & _ &
    (Low & Apart0 & Pages) & _ & Parents0 & _).
  pose proof Anchor as (pl0 & addr0 & resume & Plan0 & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Lent & Old & Meta & Links & Bytes).
  pose proof Return as (Test & (Pop & _ & SP0 & Floor & Thread & Lim & Head & _) & _).
  assert (Below : stack (call_machine root) < stack (call_machine c)) by lia.
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  assert (Ready : BufferedAccess.ready w md c).
  { exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart0 (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ before Parents0) (or_intror (conj Label Public)))))). }
  assert (Setup : BufferedAccess.setup w md c root).
  { constructor; [exact Ready|exact (conj Below (conj Floor (conj Thread (conj Lim (conj Head Loan)))))|].
    intros p H. apply Lent. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  set (lo := layout_of md) in *.
  assert (SourceOk : exists accept, pointer_store_form false accept x = true /\ forall n, accept n = true -> stored_source x n).
  { apply orb_true_iff in Ok as [Var|Clear].
    - unfold fam_variable in Var. eexists. split; [exact Var|]. intros []; cbn; intuition discriminate.
    - unfold fam_clear in Clear. eexists. split; [exact Clear|]. intros []; cbn; intuition discriminate. }
  destruct SourceOk as (accept & TestSource & Safe).
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (clear_site os md x _ _ Built TestSource) as (ord & eb & off & e & p & n & idx & side & Act & Good & Accepted & Empty & Original & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [H|[Bad _]]; [exact H|now rewrite Empty in Bad]. }
  clear Match. destruct Here as [Start Site].
    subst pc. destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_fuel lf_fn lf_at lf_doomed] in Fn,Doom,Neg,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & BlockEq & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (_ & _ & Block & _ & _ & _ & Groups). apply Forall_app in Groups as [_ Groups].
    apply Forall_cons_iff in Groups as [One _].
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B BlockEq Next)
      as (Cut & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Tail in Point. subst pt.
    rewrite flat_map_app,<- app_assoc in Block. cbn [flat_map] in Block. rewrite <- app_assoc,Tail in Block.
    assert (Interior : forall j, (start os x < j < start os x + length (emitted x))%nat -> cuts os md j = false).
     { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
    rewrite flat_map_app,Prefix,flat_map_app,length_app in Cut,Site'.
      cbn [flat_map] in Cut,Site'. rewrite Pick,app_nil_r in Cut,Site'. cbn [flat_map] in Cut,Site'.
      rewrite app_nil_r,Nat.add_assoc in Cut,Site'.
    assert (AtEnd : (start os x + length (emitted x) = S (length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
      length (flat_map (reinst_lines (context x) (eb_label eb)) (firstn off (eb_insts eb))) + length (reinst_lines (context x) (eb_label eb) e))%nat) by (unfold start,emitted; now rewrite Act).
    rewrite <- AtEnd in Cut,Site'. destruct Cut as [End Begin].
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src).
    destruct (access_interval true _ p p None q side 8 Write 8 old (RawStorePointer 0 n (Tmp q) (pointer_effects false)) All Src I)
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
    cbn [prefix_code] in Code.
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q p side 8 Write 8 prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      now left. }
    set (raw := RawStorePointer 0 n (Tmp q) (pointer_effects false)).
    set (check := original_guard q p side 8 Write 8 prior).
    set (ins := check :: locs ++ raw :: (trail ++ extra) ++ rest).
    assert (Pt : source g ++ extra ++ rest = lead ++ ins).
    { rewrite Code. unfold ins,check,raw. repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    rewrite Pt in Active,Actual,Replay,Roots,Locals,Account,Bank,Exit |- *.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    pose proof (BufferedClearAfter.loan_bounds _ _ _ _ _ Setup (bounds_at _ _ _ _ _ _ _ _ Active)) as Bounds.
    assert (Eq : emitted x = checked_lines (context x) p None side 8 Write 8
      (store_lines false (context x) (b_label b) idx n p)).
    { unfold emitted. rewrite Act,(proj1 Aligned),Lines. cbn [store_lines pointer_effects Validate.atomic_store_effects flat_map].
        unfold helper_lines,clear_lines. rewrite <- flat_map_app. reflexivity. }
    rewrite Eq in Interior,End,Placed,Begin,Site'.
    unfold clear_ok in Good. cbn zeta in Good.
    rewrite !andb_true_iff in Good. destruct Good as [[[Saved Kind] Poll] Spare].
    pose proof Saved as Place. unfold saved_source in Place. cbn zeta in Place.
    rewrite !andb_true_iff in Place. destruct Place as [[PI PH] Place].
    destruct (slot (rc_cx (context x)) (KLower (KTmp p))) as [slotP|] eqn:Slot; [|discriminate].
    apply temp_member in PI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in PH. now rewrite PH,Slot. }
    rewrite <- Pm in Poll,Spare.
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    assert (Use : In p (next_uses (lf_at (lc_frame cur)))) by
      exact (SelectAccessPath.checked_use pm p p None [] q side 8 Write 8 prior (locs ++ raw :: (trail ++ extra) ++ rest) (b_label b) (b_jump b) eq_refl).
    destruct Roots as (K & ro & arrays & H & Excluded & [Live _] & Wait & Scanned & Free).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Past.
    destruct (BufferedClearPayload.follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Past Strip Live) as (_ & Reach & Current).
    rewrite <- Inventory in PI,Q.
    pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Strip) as Now.
    pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Now) p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct Operand as (word & Input & Bits & _).
    change (read_temp pm st p P = Some word) in Bits. pose proof Bits as Read.
    unfold read_temp in Read. destruct (st (pm_home pm p)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower pm p)) as [| |cap] eqn:Lower; try discriminate. injection Read as <-.
    assert (Access : slot_access (context x) (PacketTransfer.physical c) entry m u slotP S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    assert (HereHeap : retained_on w md c cur u K ro arrays) by (destruct H; now constructor).
    refine (clear_segment_with guard_at (fun _ _ _ _ _ h => h) (result:=ConvertedDelivery.returned E w ge call) (fun _ _ _ _ h => h) w md os a mode ge _ x c root entry st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u K ro arrays p addr slotP false cap q n (b_label b) idx (start os x) side prior
      Program Honest Built Labels X At Setup Old Bytes Outside Reach Stable (fun bad => False_rect _ (Bool.diff_false_true bad)) Machine Plan Ctx Poll Kind Active Body Map HereHeap Current Wait Scanned Free
      Excluded Locals Spare Slot Access Saved PI LP Input Lower Bits Lead Skip Last Q Ghost (fun k => U _ _ k Q)
      (guard _ _ _ _ _ _ _ _ _ _ _ _ _ Program Entry Now Count) Placed Interior
      (Safe _ Accepted) (fun z Path => proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry
        (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Now Path))) _).
    intros last t value tag next More Protected Back State Resident Private.
    rewrite End. apply as_tree, SelectRun.leaf.
    refine (Exit next _ t _ Begin _ eq_refl eq_refl
      (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Strip) More)
      (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Now More) _ _ Back Resident Private _ State).
    - now apply Site'.
    - split; [reflexivity|split; [exact Objects|split; [exact Neg|discriminate]]].
    - eapply Ledger.advance; [exact Account|apply History.same; reflexivity].
    - eapply SelectBank.change; [exact Bank|reflexivity].
    - exists pl0,addr0,resume. do 12 (split; [assumption|]). exact Protected.
Qed.

Theorem run E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  returns_outside a c /\ BufferedBase.support w md os a mode c ->
  BufferedStoreRetained.pointer w c -> accepts x = true -> site os md x l pc -> reaches mode c pc u -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md)
    (ConvertedCut.initial E w md os a mode ge c ys call) c false l pc u.
Proof.
  intros Honest Built Labels Program Entry Outside Stable Ok Site Machine
    (_ & _ & _ & CS & Name & Control & Actual & Replay & Account & Bank & Backed & Roots & root & Anchor & Active).
  pose proof Anchor as (_ & _ & _ & _ & _ & _ & _ & (Test & _) & _).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  refine (write E w md os a ge mode x c ys call _ _ _ _ l pc u root _ _ Honest Built Labels Program Entry Outside Stable _ Site Machine
    Control Actual Replay Account _ _ Roots _ Anchor Active _).
  - apply orb_true_iff. left. exact (proj1 (proj1 (andb_true_iff _ _) Ok)).
  - unfold balance. rewrite CS,app_nil_r. exact Bank.
  - intros p H. apply Backed. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H).
  - pose proof Entry as (_ & _ & _ & _ & _ & NoLoc & _). intro Ne. elim Ne. now rewrite Name.
  - intros next j v Next Begin Frame Callers Fn Real Replay' Paid Spare Back Resident _ New State.
    left. rewrite CS in Callers. rewrite Name in Fn. unfold balance in Spare. rewrite Callers,app_nil_r in Spare.
    split; [reflexivity|]. split; [exact Next|]. split; [exact Begin|]. split; [exact Callers|]. split; [exact Fn|].
    split; [exact Frame|]. split; [exact Real|]. split; [exact Replay'|]. split; [exact Paid|]. split; [exact Spare|].
    split; [|split; [exact Resident|now exists root]].
    intros r H. apply Back. unfold BufferedOrigin.lent. rewrite Buffered. exact (proj1 (PacketTransfer.physical_loan _ _ Test) H).
Qed.
