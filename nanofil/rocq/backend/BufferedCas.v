(** A caller can replace an integer only if it still has the expected
    value. Whether the comparison succeeds or fails, [[cas]] returns
    the old integer and keeps the caller's pointers intact. *)
From Backend Require BufferedAccess BufferedBase BufferedSegment BufferedLet BufferedUpdate BufferedStoreRetained BufferedStoreFrame BufferedScan BufferedFrame FixedSender FixedPublic.
From Backend Require BufferedOrigin.

From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectReturn SelectStoreForm SelectStoreLine SelectStore Amd64CmpXchg SelectCasForm SelectCasSegment
  SelectLet SelectCompare SelectFootprint SelectInv SelectLiteral.
From Backend Require SelectMap SelectMapActive SelectMapOuter SelectMapKeep SelectFlow LocatedSlots SelectStoreRetained.
From Backend Require SelectSuspended LocatedCuts LocatedFrameDemand SelectLocalKeep SelectLocalHeapWrite SelectAuxCut.
From Backend Require Import SelectRouting.
From Backend Require RootRecovery ColdOrigin.
From Backend Require Import SelectStack SelectMapFlow.
From Backend Require Import SelectStore RootAccessRun RootCasSegment.
From Backend Require RootSaved RootCarry RootCut RootKind
  ProviderLoan PacketTransfer ProviderRoot PacketRoot AdapterExit AdapterCases ProviderDelivery BufferEntry Ledger SelectFamilies.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

(** Saving the old integer on the stack must not overwrite a pointer
    the collector needs. The compiler can reuse a slot that held an
    unused integer because it keeps the collector's words elsewhere. *)
Lemma save_old x c inner s prior last locals cs b rest j m fuel mid v d :
  let f := fn x in let rc := context x in let pm := lo_place lo f in
  let before := cursor f prior locals cs b rest j m fuel in
  let next := cursor f last locals cs b rest j m fuel in
  BufferedBase.setup w md c inner -> SelectRuntime.origin_links w rt -> validated md -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  pm = allocated_placement f (lowered x) rc -> active_frame w md os a inner s before mid ->
  resident w md c next mid -> body pm rc s prior mid -> body pm rc s last v ->
  mapped v = mapped mid -> local_bytes s mid v ->
  SelectAuxPrivate.headers f (lowered x) rc s mid ->
  SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) s mid v ->
  (forall off, off mod 8 = 0 -> pm_home pm d <> HSlot off -> contents s v off = contents s mid off) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros f rc pm before next Setup Origins Valid Fn Plan Ctx Pm State Roots Body Final Map Local Heads SameWords Keep.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Setup)) as LowStack.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & TLS & Limit & Top & _).
  assert (Bound : within c s) by (destruct (bounds_at _ _ _ _ _ _ _ _ State); split; [lia|congruence]).
  pose proof (outer_change c s mid v Bound Map Local) as Change.
  assert (Rep : SelectRep.active md s next v) by (exists (lowered x),rc; exact (conj Plan (conj Ctx Final))).
  assert (After : active_frame w md os a inner s next v).
  { destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _).
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
    eapply keep_frame_metadata; [exact (private_metadata_by _ _ _ _ _ Preserve Change)|lia|exact State|exact Rep|reflexivity|exact Map|reflexivity|exact Local]. }
  split; [exact After|].
  eapply RootRecovery.change_roots; [exact Preserve|exact Roots|reflexivity|exact Map|exact Change|reflexivity|reflexivity| |].
  { intros K ro Meta Homes. destruct (local_objects f) eqn:Empty.
    - apply SelectLocalHomes.absent. exact Empty.
    - refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s (proj1 (body_frame _ _ _ _ _ Body))
        (proj1 (body_frame _ _ _ _ _ Final)) Homes eq_refl eq_refl _ _ _).
      + intros pl' rc' P C _. change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in P.
        rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f (lowered x) = Some rc') in C.
        rewrite Ctx in C. injection C as <-. exact (conj (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) SameWords).
      + intros. reflexivity.
      + intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta]. }
  intros K ro Meta [Live [Forward Homes]] Parents Init Words. split.
  { refine (local_map_by w md os a c inner s next mid v mid (lowered x) rc K (Z.lt_le_incl _ _ LowStack) TLS
      (links _ _ _ _ _ _ _ _ State) Preserve Origins Valid Fn Plan Ctx After
      (body_frame _ _ _ _ _ Body) eq_refl Local Map Init Meta _ _ Words).
    { eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Meta|exact Map|exact Heads|
        exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|exact SameWords]. }
    intros off _ Al Away Old. rewrite Keep by (try assumption; intro H; rewrite Pm in H;
      exact (Away (KTmp d) (or_intror (ex_intro _ d eq_refl)) (LocatedSlots.payload_slot _ _ _ _ _ (eq_sym H)))).
    eapply SelectMapKeep.classified_more; [exact Meta| |intros k0 i0 h0; exact h0|exact Old]. intros y obj Kb Found. split; [exact Kb|now exists obj]. }
  assert (Same : forall name off, In (name,P) (function_temps f) -> pm_lower pm name = HSlot off ->
    read_at S64 (bytes v) (get_reg S64 RBP v-off) = read_at S64 (bytes mid) (get_reg S64 RBP mid-off)).
  { intros name off Class Low. rewrite (proj1 (body_frame _ _ _ _ _ Body)),(proj1 (body_frame _ _ _ _ _ Final)).
    apply Keep.
    - apply (slot_align rc s mid). apply (slots _ _ _ _ _ _ _ _ State _ _ name P off Plan Ctx); [exact Class|].
      right. split; [reflexivity|]. now rewrite Pm in Low.
    - intro H. rewrite Pm in Low,H. exact (LocatedSlots.root_excludes_payload _ _ _ _ _ _ _ Valid Fn Plan
        (LocatedSlots.slot_context _ _ _ _ Ctx) Class (eq_sym Low) (eq_sym H)). }
  split.
  - split.
    + intros name ptr Class Need Not Read off Low. unfold SelectRuntime.word_at. rewrite (Same _ _ Class Low).
      eapply home_change; [exact (Live _ _ Class Need Not Read off Low)|reflexivity|auto|auto|auto|exact Meta].
    + split; [|exact Homes]. intros p q ptr Win off Low. cbn zeta. rewrite (Same _ _ (proj1 (proj2 Win)) Low).
      exact (Forward _ _ _ Win off Low).
  - destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
    assert (SameRoot : forall t z, suspended_demands w md c t z K ro <-> suspended_demands w md inner t z K ro).
    { intros t z. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite TLS,Top. }
    apply SameRoot. apply SameRoot in Parents.
    refine (SelectFlow.local_callers w md inner s before mid next v K ro ls Chain Count _ (here _ _ _ _ _ _ _ _ State)
      Rep eq_refl eq_refl (same_rows _ _) Local Meta Parents). eapply higher_chain; [exact Chain|]. intros. apply Local. lia.
Qed.
Theorem cas_run_by {how : BufferedOrigin.binding} (route : routing a) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  forall x outer inner l pc u, BufferedOrigin.buffered outer = true -> fam_cas x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] outer inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge outer l -> Ledger.account w (call_memory outer) (lc_mem l) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route outer) outer false l pc u.
Proof.
  intros Honest Valid Built Labels x outer inner l pc u Adapter Ok Site Inv Actual Account. apply BufferedSegment.provider.
  refine (ProviderLoan.transfer a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge lo outer
    (cuts os md) _ (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (access_site true cas_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (cas_shape x e Test) as (p & side & n & al & d & k & t & expected & new & Good & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Facts Outside Origin Program Path Replay Map Anchor _ Phase Roots Locals _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (FixedPublic.inputs _ _ _ _ Valid Facts) as Inputs.
  pose proof (conj (BufferedBase.physical _ _ _ Ready) (proj1 (BufferedBase.limits _ _ _ Ready))) as Loan.
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { rewrite Start in Suffix. now elim (SelectFamilies.fresh_cut md os Built x X). }
  destruct Phase as [callee fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function callee)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as [Bounds _].
    pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (Below & _ & Thread & Lim & TopPublic & _ & Intact).
    assert (Sub : forall y, reserved (call_machine inner) y -> reserved (call_machine c) y).
    { change (forall y, reserved (call_machine inner) y -> reserved (call_machine outer) y).
      unfold reserved,cc. rewrite Thread,Lim. intuition lia. }
    pose proof (BufferedBase.prior _ _ _ _ Setup) as Prior.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src & Size).
    destruct (access_interval true _ p p None q side n Write al old (Let d k (RawCas t 0) [Tmp q;expected;new]) All Src ltac:(destruct k; exact I))
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q p side n Write al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := Let d k (RawCas t 0) [Tmp q;expected;new]). set (check := original_guard q p side n Write al prior).
    set (ins := check :: locs ++ raw :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw. cbn [prefix_code app];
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
    assert (Eq : emitted x = checked_lines (context x) p None side n Write al (rraw_cas (context x) t k d expected new)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed.
    unfold cas_ok in Good. cbn zeta in Good.
    destruct (integer_cas t k) as [z|] eqn:Width; [|discriminate].
    destruct (has_location _ d) eqn:Dst; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    rewrite !andb_true_iff, !Z.eqb_eq, Bool.eqb_true_iff in Good.
    destruct Good as [[[[[[[[[[[Base Frame] Kind] Span] Align] PI] PH] DI] DH] Dest] Expected] New].
    apply temp_member in PI,DI. apply kind_member in Kind.
    assert (Class : exists half, k = int_class half) by
      (destruct t as [| |[]],k; try discriminate; first [now exists true|now exists false]).
    destruct Class as [half ->]. change (temp_is_w (context x) d = class_eqb (int_class half) W) in Dest.
    replace (class_eqb (int_class half) W) with half in Dest by (destruct half; reflexivity).
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (DataOK : forall arg, store_value x arg (int_class half) = true -> store_operand pm (context x) c entry u (int_class half) arg).
    { intros arg Data. apply (store_home x pm c entry u _ arg Pm Bounds Data). intros name src ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    assert (Use : In p (next_uses (lf_at (lc_frame cur)))).
    { exact (checked_use pm p p None gap q side n Write al prior (locs ++ raw :: (trail ++ extra) ++ rest) (b_label b) (b_jump b) eq_refl). }
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge outer cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,Q,DI.
    pose proof (BufferedLet.typed w md ge outer cur how Program Facts Reach p P Use PI) as Operand.
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_base a c lo x pm entry st u p slotP None 0 Pm PH Base PI LP Body Operand eq_refl Bounds)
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
    destruct Roots as (K & ro & arrays & Ret & Excluded & Old & Parents & Scanned & Free). pose proof Program as (_ & Plain & Reads & Env).
    pose proof (BufferedScan.active_shape _ _ _ _ a inner outer entry (cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u K ro arrays Valid Setup (SelectRuntime.linked_origins _ _ Honest)
      Map At Active Ret (proj1 Scanned)) as Shape.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env (proj1 Inputs) Initial Strip Old) as [_ Current].
    rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ slotP Honest (proj1 Current) PI Use Bits LP) as [Root Link].
    assert (H : retained_on w md outer cur u K ro arrays) by (destruct Ret; constructor; assumption).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    assert (HD : integer_destination pm (context x) c entry m u d).
    { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
      apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d (int_class half) ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    refine (cas_segment_by (result:=fun _ => BufferedBase.checked OutsideStep w ge outer) (fun _ _ _ _ h => h) os md x a mode ge _ w c st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u p baseAddr slotP cap n al (start os x)
      q d half t expected new z entry ls K ro arrays side prior (call_machine inner) Built Labels X Frame Kind Width HD Dest DI
      (fun j => U _ _ j DI) (DataOK _ Expected) (DataOK _ New)
      Lead Skip Last Q (fun j => U _ _ j Q) Ghost Size Span Align (Move _) Fits Slot Access Input Lower
      Root Link
      (report_at w md os a c inner entry _ u K m ro (lc_frame cur) p _ slotP _ _ _ _
        Loan Thread Active Plan Ctx Body (proj1 Current) PI Use Bits LP)
      (conj Count (fun _ => ex_intro _ outer (conj Program (conj Inputs (conj Reach
        (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip))))))
      (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Sub Chain Body Room _ Placed Interior _).
    { intros next More. apply (BufferedLet.typed w md ge outer next how Program Facts). exists ticks,init,first. split; [exact Negative|].
      split; [exact Start|]. eapply SelectLiveness.append_core; [|exact More]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    intros last preSave mid v addr hit val id obj next More Saved State Mapping Store Final Map' Local Keep EqId Kept Found Alive Low High.
    rewrite EqId in Low.
    destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env (proj1 Inputs) Reach More Current) as [Later Live].
    assert (Aftermath : active_frame w md os a inner entry (cursor (fn x) preSave locals cs (b_label b) rest (b_jump b) (lc_mem next) fuel) mid /\
      resident w md outer next mid /\ SelectLocalKeep.local_words (context x) (allocated_placement (fn x) (lowered x) (context x)) entry u mid).
    { refine (BufferedStoreFrame.protected_before_result w md os a x outer inner entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u mid K ro arrays ls last (lc_mem next) preSave
        (BufferedAccess.prepared _ _ _ _ Setup) Prior Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved State Mapping _ _ _ _ Live Excluded
        ltac:(intros; destruct hit; reflexivity)).
      - destruct hit; reflexivity.
      - destruct hit; [|apply same_rows]. eapply SelectPointerDemand.written_rows; [exact Kept|exact Found|reflexivity|].
        intros loc Away0. cbn [next cursor lc_mem store_bytes m_bytes m_aux]. destruct (_ && _)%bool eqn:InsideRange; [|auto].
        rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in InsideRange. lia.
      - intros y Word. destruct hit; [|now rewrite Store]. rewrite Store. apply write_bytes_outside.
        pose proof (protected_at _ _ _ _ _ _ _ _ H y Word _ _ Kept Found) as [Away _]. unfold operand_size in High. lia.
      - destruct hit.
        + exact (BufferedStoreRetained.retained_write w md outer cur next u mid K ro arrays _ obj addr z val
            (BufferedAccess.ordinary _ _ _ Ready) (BufferedStoreRetained.ordinary_scalar _ _ _ Ready) H
            eq_refl Kept Found Alive Low High Mapping Store).
        + split.
          * eapply retained_change_by; [exact (BufferedBase.preserve _ _ _ Ready)| |exact Mapping|intros y _; now rewrite Store,Mapping].
            destruct H; constructor; assumption.
          * split; [now rewrite Store|intros y _; now rewrite Store,Mapping]. }
    destruct Aftermath as (Before & Held & PriorWords).
    pose proof (SelectAuxPrivate.live_headers _ _ _ _ _ _ _ _ Locals (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate) Plan Ctx) as OldHeads.
    pose proof (SelectAuxPrivate.keep_headers _ _ _ _ _ _ OldHeads Room PriorWords) as Heads.
    assert (SavedWords : untouched_words (allocated_placement (fn x) (lowered x) (context x)) entry mid v).
    { intros i Al FreeSlot. apply Keep; [exact Al|].
      rewrite <- Pm in FreeSlot. intro Home. apply (FreeSlot _ _ DI). now left. }
    destruct (save_old x outer inner entry preSave last locals cs (b_label b) rest (b_jump b) (lc_mem next) fuel mid v d Setup
      (SelectRuntime.linked_origins _ _ Honest) Valid At Plan Ctx Pm Before Held State Final Map' Local Heads
      (fun i Safe F _ => SavedWords i (slot_align _ _ _ _ Safe) F) Keep) as [After Resident].
    assert (Words : SelectLocalKeep.local_words (context x) (allocated_placement (fn x) (lowered x) (context x)) entry u v).
    { intros i Safe F Aux. rewrite <- (PriorWords i Safe F Aux). exact (SavedWords i (slot_align _ _ _ _ Safe) F). }
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
    refine (BufferedUpdate.advance (how:=how) OutsideStep w md os a ge route outer inner _ _ u next _ v entry []
      Adapter Inv Actual Account (rt_trans _ _ _ _ _ Strip More) eq_refl _ _ After Resident _ _ Begin _).
    + unfold FixedSender.backed. now rewrite Map',Mapping.
    + intros y Y. rewrite Local by (right; left; unfold BufferedFrame.window in Y; destruct (bounds_at _ _ _ _ _ _ _ _ Active); lia).
      destruct hit; [|rewrite Store; now apply Intact].
      transitivity (bytes u y); [rewrite Store; apply write_bytes_outside|now apply Intact].
      pose proof (proj1 (BufferedFrame.range _ _ _ _ _ how _ _ Adapter _ y Facts Anchor Y)) as InStack.
      pose proof (proj1 (protected_at _ _ _ _ _ _ _ _ H y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ InStack) _ _ Kept Found)).
      unfold operand_size in High. lia.
    + eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (proj1 (body_frame _ _ _ _ _ Body))|exact (proj1 (body_frame _ _ _ _ _ Final))|exact Plan|exact Ctx|exact Room|exact Words| |exact (proj1 Excluded)|exact Kept|exact Found|destruct hit; reflexivity|].
        -- exact (access_declarations lead p p None gap q side n Write al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
        -- intros y Away. destruct hit; [|now split]. split; [|reflexivity]. unfold store_bytes. cbn [m_bytes].
           destruct ((addr <=? y) && (y <? addr + operand_size z)) eqn:Inside; [|reflexivity].
           rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside. lia.
    + split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + now apply Site'.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
End File.
