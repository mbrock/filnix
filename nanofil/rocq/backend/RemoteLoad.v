(** A converted argument may name the object that the private body
    reads. We recover the [[capability]] from the packet replay before
    the load can overwrite its address. A pointer load also installs
    the result's [[lower]] in a slot that the collector scans. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectLet SelectCompare SelectFootprint SelectInv SelectTerms SelectSpill
  SelectAccessStep SelectPointerForm SelectPointerFrame SelectLiveness SelectRouting
  RootAccessPath RootAccessRun RootLoadSegment RootPointerSegment.
From Backend Require LocatedCuts LocatedFrameDemand ConvertedCut ConvertedDelivery RemoteSnapshot
  RemoteReplay MissEntry ConvertedLive BufferEntry PacketTransfer ProviderLoan ProviderRoot
  SelectForwardKeep SelectPointerDemand RemoteStore BufferedClearPayload RootReuse LocatedBindings
  LocatedMemory SelectTyped BufferBody.
Import ListNotations.
Local Open Scope Z_scope.

(** A child can reuse a check from its own execution. Atomic pointer
    reads call a helper and need a separate rule for its return. *)
Definition ordinary (reuse : bool) i := match i with
  | Let _ P (RawLoadPointer _ [AtomicRead]) _ => false
  | _ => reuse || RemoteStore.full i end.
Definition item x e := load_item x e || pointer_item x e.
Definition accepts_by reuse x := access_family true item x && match action x with
  | Instruction ord _ _ _ => match nth_error (fn_blocks (fn x)) ord with
    | Some b => forallb (ordinary reuse) (b_insts b) | None => false end
  | _ => false end.
Definition accepts := accepts_by false.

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

(** Both kinds of load start with the same address calculation and
    check. The raw instruction determines which result the frame saves. *)
Lemma shape x e xs : item x e = true -> selected_chunk xs e ->
  exists p ptr delta side n rights al d k op q old,
    xs = prefix p ptr delta ++ [prepared_guard q (Tmp ptr) side n rights al old; Let d k op [Tmp q]] /\
    (match k,op with A,Check _ _ _ _ => False | _,_ => True end) /\
    ((exists t, op = RawLoad t 0 /\ load_ok x p ptr delta n rights al d k t = true /\ supported_check n al /\
       forall b, reinst_lines (context x) b e = checked_lines (context x) p delta side n rights al (rraw_load (context x) t k d)) \/
     (exists idx es, op = RawLoadPointer 0 es /\ k = P /\ n = 8 /\ rights = Read /\ al = 8 /\
       pointer_ok x p ptr delta d = true /\ (es = load_effects \/ es = [AtomicRead]) /\
       forall b, reinst_lines (context x) b e = checked_lines (context x) p delta side 8 Read 8
         (flat_map (pointer_load_effect (rc_cx (context x)) b idx) es ++ rflight_store (context x) d))).
Proof.
  intros Test Chunk. apply orb_true_iff in Test as [Scalar|Pointer].
  - destruct (load_shape _ _ Scalar) as (p & ptr & delta & side & n & r & al & d & k & t & Good & Lines & Source).
    destruct (Source _ Chunk) as (q & old & Src & Size).
    exists p,ptr,delta,side,n,r,al,d,k,(RawLoad t 0),q,old. split; [exact Src|].
    split; [destruct k; exact I|]. left. exists t. auto.
  - destruct (pointer_shape _ _ Pointer) as (p & ptr & delta & side & d & idx & es & Good & Cases & Lines & Source).
    destruct (Source _ Chunk) as (q & old & Src).
    exists p,ptr,delta,side,8,Read,8,d,P,(RawLoadPointer 0 es),q,old. split; [exact Src|].
    split; [exact I|]. right. exists idx,es. do 5 (split; [reflexivity|]). tauto.
Qed.

(** The source pointer must still be live when the processor reads
    the payload. The packet supplies its value and the collector's map
    supplies its lower. Neither fact alone authorizes the read. *)
Theorem read E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u
    inner entry reuse (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  accepts_by reuse x = true -> site os md x l pc -> local_objects (fn x) = [] -> frame_ready l ->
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
  intros Honest Built Labels Program Entry Ok Site No (Doom & Objects & Neg & _) Replay
    (K & ro & arrays & Heap & _ & (Live & Retained & Homes) & Wait & Scanned & Free) Anchor Active Scalar Pointer.
  pose proof Entry as ((Parent & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & _ & _ & _ & (Low & Apart & _) & _).
  pose proof Anchor as (pl0 & base0 & resume0 & _ & _ & _ & _ & Return & _ & _ & Loan & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Below. destruct Root as (_ & (_ & _ & _ & _ & TLS & Lim & Top & _) & _).
  destruct (bounds_at _ _ _ _ _ _ _ _ Active) as [Height Limit].
  destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  set (phys := PacketTransfer.physical c).
  assert (Bounds : within phys entry) by (change (stack entry <= stack (call_machine c) /\ limit entry = limit (call_machine c)); lia).
  assert (Physical : preservation w md phys) by (destruct Preserve; constructor; assumption).
  set (lo := layout_of md) in *.
  pose proof Program as (Valid & Plain & Reads & Env).
  apply andb_true_iff in Ok as [Access Full].
  destruct (access_site true item os md x Access) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [H|[Bad _]]; [exact H|now rewrite Empty in Bad]. }
  clear Match. destruct Here as [-> Site]. destruct l as [[f st locals doom pt] cs m fuel].
  cbn [lc_frame lc_fuel lf_fn lf_at lf_doomed] in Fn,Doom,Neg,Site. subst f doom.
  pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
  destruct Site as (b & pre & g & post & B & BlockEq & Aligned & Prefix & Pick & Point & _).
  assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by now rewrite <- app_assoc.
  destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B BlockEq Next)
    as ([End Begin] & extra & rest & Tail & Extra & Site').
  rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Tail in Point. subst pt.
  assert (Interior : forall j, (start os x < j < start os x + length (emitted x))%nat -> cuts os md j = false).
  { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
    unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
  rewrite flat_map_app,Prefix,flat_map_app,length_app in End,Begin,Site'.
  cbn [flat_map] in End,Begin,Site'. rewrite Pick,app_nil_r in End,Begin,Site'. cbn [flat_map] in End,Begin,Site'.
  rewrite app_nil_r,Nat.add_assoc in End,Begin,Site'.
  assert (AtEnd : (start os x + length (emitted x) = S (length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
    length (flat_map (reinst_lines (context x) (eb_label eb)) (firstn off (eb_insts eb))) + length (reinst_lines (context x) (eb_label eb) e))%nat) by (unfold start,emitted; now rewrite Act).
  rewrite <- AtEnd in End,Begin,Site'.
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (shape _ _ _ Test Chunk) as (p & ptr & delta & side & n & rights & al & d & k & op & q & old & Src & Raw & Cases).
  destruct (access_interval true _ p ptr delta q side n rights al old (Let d k op [Tmp q]) All Src Raw)
    as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
  set (raw := Let d k op [Tmp q]). set (check := original_guard q ptr side n rights al prior).
  set (ins := prefix_code p ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
  assert (Pt : source g ++ extra ++ rest = lead ++ ins).
  { rewrite Code. unfold ins,check,raw. destruct delta; cbn [prefix_code app];
      repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
  assert (Inside : forall i, In i (check :: locs ++ raw :: trail) -> In i (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. cbn [flat_map].
    rewrite Code. intros i Member. apply in_or_app. left. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right.
    destruct delta; cbn [prefix_code]; [right; apply in_or_app; right|]; exact Member. }
  rewrite Act,B in Full.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof (valid_function_temps _ _ Valid At) as Unique.
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
    apply in_flat_map. exists check. split; [apply Inside; now left|now left]. }
  rewrite Pt in Scalar,Pointer,Active,Replay,Heap,Live,Retained,Homes,Wait |- *.
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
  set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
  assert (Ghost : pm_home pm q = HGhost q false).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
    exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
  assert (Body : body pm (context x) entry st u).
  { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
    cbn [SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
  set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  destruct (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay) as [Past Inputs].
  destruct (BufferedClearPayload.follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Past Strip Live) as (_ & _ & Current).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Strip) as Now.
  pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Now)) as Typed.
  assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
  { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
  assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
  pose proof (guard _ _ _ _ _ _ _ _ _ _ _ _ _ Program Entry Now Count) as Earlier.
  assert (HereHeap : retained_on w md c cur u K ro arrays) by (destruct Heap; now constructor).
  refine (ProviderLoan.transfer a mode E (ConvertedDelivery.returned E w ge call) ge lo c (cuts os md)
    rep (cuts os md) (fun _ H => H) false _ (start os x) u _).
  assert (Common : exists slotP, base_ok (context x) p delta = true /\ kept x p = true /\
    slot (rc_cx (context x)) (KLower (KTmp p)) = Some slotP /\ access_offset_ok x delta = true /\
    temp x p P = true /\ temp x d k = true /\ kept x d = true /\ folded pm p ptr delta).
  { destruct Cases as [(t & _ & Good & _)|(idx & es & _ & -> & _ & _ & _ & Good & _)].
    1: unfold load_ok in Good; cbn zeta in Good; destruct (SelectLoadLine.scalar_load t k); [|discriminate].
    2: unfold pointer_ok in Good; cbn zeta in Good.
    all: destruct (base_ok _ _ _) eqn:Base; [|discriminate].
    1: destruct (has_location _ _); [|discriminate].
    all: destruct (slot (rc_cx (context x)) (KLower (KTmp p))) as [slotP|] eqn:Slot; [|discriminate].
    2: destruct (slot (rc_cx (context x)) (KLower (KTmp d))); [|discriminate].
    all: destruct (access_offset_ok x delta) eqn:Index; [|discriminate];
      rewrite !andb_true_iff in Good; destruct Good as [[[[[_ PI] PH] DI] DH] Fold];
      exists slotP; do 7 (split; [assumption || reflexivity|]).
    all: destruct delta; [|now apply name_eqb_true in Fold]; apply andb_true_iff in Fold as [D H];
      apply temp_member in D; apply negb_true_iff in H; unfold kept in H; unfold folded; rewrite Inventory;
      split; [exact D|]; split; [intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J D)|];
      rewrite Pm; cbn [allocated_placement pm_home pm_lower]; unfold temp_home,lower_home; now rewrite H. }
  destruct Common as (slotP & Base & PH & Slot & Index & PI & DI & DH & F).
  apply temp_member in PI,DI. rewrite <- Inventory in PI,DI,Q.
  assert (LP : pm_lower pm p = HSlot slotP).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc. unfold kept in PH. now rewrite PH,Slot. }
  assert (Use : In p (next_uses (lf_at (lc_frame cur)))).
  { unfold cur,ins,check. cbn [cursor lf_at lc_frame]. now apply (SelectAccessPath.checked_use pm). }
  pose proof (Typed p P Use PI) as Operand.
  destruct (read_offset ge x pm st entry u delta phys m Pm Body Index Bounds
    ltac:(intros sub name IsIndex; subst delta; apply (Typed name L); destruct sub; first [now left | right; now left]))
    as (amount & AtIndex & Offset).
  { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
      cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
  destruct (read_base a phys lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
    as (addr & cap & Input & Lower & Bits & Fits & Move).
  { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
      cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
  assert (AccessSlot : slot_access (context x) phys entry m u slotP S64 Read).
  { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
    eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P slotP Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
  rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ slotP Honest Current PI Use Bits LP) as [Root Link].
  pose proof (report_at w md os a phys inner entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
    (conj Physical Low) TLS Active Plan Ctx Body Current PI Use Bits LP) as Report.
  set (route := ProviderLoan.restricted a mode).
  set (result := fun _ : function_call => ConvertedDelivery.returned E w ge call c).
  destruct Cases as [(t & Op & Good & Size & Lines)|(idx & es & Op & Class & Width & Rights & Align & Good & Effects & Lines)].
  - subst op. unfold load_ok in Good. cbn zeta in Good.
    destruct (SelectLoadLine.scalar_load t k) as [z|] eqn:Width; [|discriminate].
    rewrite Base,Slot,Index in Good. destruct (has_location _ _) eqn:Dst; [|discriminate].
    rewrite !andb_true_iff,Z.leb_le in Good. destruct Good as [[[[[[[Frame Kind] Span] _] _] _] _] _].
    apply kind_member in Kind.
    assert (HD : integer_destination pm (context x) phys entry m u d).
    { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
      apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d k ofs Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    unfold emitted in Placed,Interior,End,Begin,Site'. rewrite Act,Lines in Placed,Interior,End,Begin,Site'.
    refine (load_segment_with guard_at (fun _ _ _ _ _ h => h) (result:=result) (fun _ _ _ _ h => h) os md x a route ge _ w phys entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p addr slotP delta amount cap n rights al (start os x)
      ptr q d t k z K ro arrays side prior Built Labels X Frame Kind Plan Ctx Width HD DI (fun j => U _ _ j DI)
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost Size Span (Move _) Fits Offset Slot AccessSlot Input Lower Root Link
      Earlier (ProviderLoan.retained _ _ _ _ _ _ _ _ HereHeap) Rep Report Placed Interior _).
    intros next v More [_ [last ->]] State Effect (mid & Path & Mid & Mem & Step).
    rewrite End. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite End. apply as_tree,SelectRun.leaf.
    refine (Scalar _ _ _ _ Begin _ State _).
    + now apply Site'.
    + split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + destruct Step as [_ (results & Steps & (_ & _ & Words) & Write & Slots)].
      destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Past Path) as (_ & Fn & Keep).
      split; [exact Effect|]. exists results. split; [eapply rt_trans; [apply local_prefix; exact Path|exact Steps]|].
      split.
      * split; [reflexivity|]. split; [|now rewrite Fn in Words]. symmetry.
        exact (access_declarations lead p ptr delta gap q side n rights al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
      * split; [unfold writes_lower in Write; now rewrite Fn in Write|].
        intros name off' cap' Home Align Cell. rewrite <- Fn in Home.
        destruct (Slots name off' cap' Home Align Cell) as [Same|[(src & val & srcOff & Member & Need & Read & Tag & Slot' & Value)|Zero]]; auto.
        right. left. exists src,val,srcOff. assert (Temp : In (src,P) (function_temps (lf_fn (lc_frame mid)))).
        { unfold lo,layout_of in Member. now rewrite LocatedNeed.allocated_inventory in Member. }
        destruct (Keep src Need Temp ltac:(tauto) srcOff Slot') as [Before Eq].
        rewrite Eq in Read. rewrite Fn in Member,Slot'. auto 8.
  - subst op k n rights al. destruct Effects as [-> | ->].
    2: { apply forallb_forall with (x:=raw) in Full; [discriminate|]. apply Inside. right. apply in_or_app. right. now left. }
    unfold pointer_ok in Good. cbn zeta in Good. rewrite Base,Slot,Index in Good.
    destruct (slot (rc_cx (context x)) (KLower (KTmp d))) as [dest|] eqn:Dest; [|discriminate].
    rewrite !andb_true_iff,negb_true_iff in Good. destruct Good as [[[[[[[[Addr Frame] Kind] Wide] _] _] _] _] _].
    apply kind_member in Kind.
    assert (LD : pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc. unfold kept in DH. now rewrite DH,Dest. }
    assert (GoodSlot : slot_ok (context x) entry u dest).
    { eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P dest Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now right]. }
    assert (Output : output_home pm (context x) entry u d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm DH Addr). intros ofs Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d P ofs Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    destruct Output as [Out Sep].
    unfold emitted in Placed,Interior,End,Begin,Site'. rewrite Act,<- (proj1 Aligned),Lines in Placed,Interior,End,Begin,Site'.
    refine (pointer_segment_with guard_at (fun _ _ _ _ _ h => h) (result:=result) (fun _ _ _ _ h => h) os md x a route ge _ w phys entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p addr slotP delta amount cap (start os x)
      ptr q d dest idx K ro arrays side prior c eq_refl Built Labels X Frame Kind Plan Ctx Out Wide Dest DI (fun j => U _ _ j DI) Sep LD
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost (Move _) Fits Offset Slot AccessSlot Input Lower Root Link
      HereHeap Bounds GoodSlot Rep Report Earlier Placed Interior _).
    intros out v more arr lw tag next More State M Local Grow Handles OldLive Kept New Update Words.
    change (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) in Apart.
    destruct (pair_frame_by w md os a c inner entry (fn x) st st out locals cs (b_label b) (lead ++ ins) rest (b_jump b) m fuel
      u v K more ro arr dest lw tag _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Scanned Preserve (Z.lt_le_incl _ _ Below) TLS Top Bounds ltac:(lia)
      Active Plan Ctx Live Wait Free State M Local Grow Handles OldLive ltac:(destruct Kept; now constructor) New Update (or_introl No))
      as [After (Heap' & Live' & Parents)].
    { intros name off' Class Need Home Ne.
      destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Past More) as (_ & _ & Carry).
      change (pm_lower pm name = HSlot off') in Home.
      assert (Other : ~ In name [d]) by (intros [Eq|[]]; subst name; congruence).
      destruct (Carry name Need Class Other off' Home) as [Old _]. split; [exact Old|exact (Inputs name Class Old)]. }
    unfold load_effects in End. rewrite End. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite End. apply as_tree,SelectRun.leaf.
    refine (Pointer _ _ _ d _ Begin _ More eq_refl eq_refl eq_refl _ M Local _ After).
    + now apply Site'.
    + split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + split; [reflexivity|]. split; [|exact Words]. symmetry.
      exact (access_declarations lead p ptr delta gap q side 8 Read 8 prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
    + exists more,ro,arr. split; [exact Heap'|]. split; [now apply empty_locals|]. split; [|exact Parents].
      split; [exact Live'|]. eapply SelectForwardKeep.keep_body with (w:=w); [exact Valid|exact Plain|exact Reads|exact Env|exact Past|
        exact More|exact Grow|exact Live|exact Retained|exact Homes|].
      exact (SelectPointerDemand.held_update w md more m ro entry u v (fn x) st out dest lw tag (context x) d next
        (body_frame _ _ _ _ _ Body) State eq_refl eq_refl LD New Update).
Qed.

(** The original body has no suspended callers. Its own entry bounds
    the bytes that a load may change below the saved packet. *)
Theorem run E w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) x c ys call before flags0 words rc0 l pc u :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c before flags0 call ys words rc0 ->
  accepts x = true -> site os md x l pc -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge call) ge (layout_of md) (cuts os md)
    (ConvertedCut.initial E w md os a mode ge c ys call) c false l pc u.
Proof.
  intros Honest Built Labels Program Entry Ok Site First.
  pose proof First as (_ & _ & _ & CS & Name & Frame & Actual & Replay & Account & Bank & Back & Roots & inner & Anchor & Active).
  pose proof Entry as ((Parent & _) & _ & _ & _ & _ & No & _).
  refine (read E w md os a ge mode x c ys call _ _ _ _ l pc u inner _ false _ Honest Built Labels Program Entry Ok Site _ Frame Replay Roots Anchor Active _ _).
  - now rewrite <- (proj1 (proj2 Site)),Name.
  - intros next j v At Begin Ready State Step. left.
    exact (ConvertedLive.advance E w md os a ge c ys _ _ _ _ _ _ _ _ _ _ _ Program
      (SelectRuntime.linked_origins _ _ Honest) Entry First At Begin Ready (ex_intro _ inner (conj Anchor (conj Active (conj State Step))))).
  - intros next j v d At Begin Ready More Mem Stack Fn (Locals & _) M Local New After. left.
    split; [reflexivity|]. split; [exact At|]. split; [exact Begin|]. split; [now rewrite Stack|]. split; [now rewrite Fn|].
    split; [exact Ready|]. split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual More)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay More)|]. split; [now rewrite Mem|].
    split; [now rewrite Locals,Mem|]. split; [intros r H; rewrite M; now apply Back|]. split; [exact New|].
    exists inner. split; [|exact After]. destruct Anchor as (pl & base & resume & P0 & Zero & Fresh & Child & R & Addr0 & Tail0 & L & Saved & Prior & Meta & Links & Keep).
    exists pl,base,resume. do 12 (split; [assumption|]). intros r Range.
    rewrite Local by (right; left; lia). now apply Keep.
Qed.
