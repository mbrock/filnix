(** A scalar store changes the payload but leaves the region table
    alone. Both executions can follow that write while the same
    [[frame]] still holds the caller's packet. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectReturn SelectStoreForm SelectStoreLine SelectStoreSegment SelectStoreLinks SelectStoreRetained
  SelectLet SelectCompare SelectFootprint SelectInv SelectLiteral.
From Backend Require SelectMap SelectSuspended LocatedCuts LocatedFrameDemand SelectLocalHeapWrite.
From Backend Require Import SelectRouting SelectTerms SelectLiveness RootAccessPath.
From Backend Require Import SelectStore RootAccessRun RootStoreSegment.
From Backend Require BufferedAccess BufferedScan BufferedStore BufferedStoreRetained BufferedClearPayload BufferedClearAfter
  ConvertedInvoke ConvertedCut ConvertedChild ConvertedDelivery ConvertedLive RemoteReplay RemoteSnapshot RemoteStore
  MissEntry SelectForwardKeep ProviderLoan PacketTransfer BufferEntry Ledger History SelectBank FixedSender.
Import ListNotations.
Local Open Scope Z_scope.
Section Writes.
Context (OutsideStep : OpenIR.effect).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a)
  (outer : function_call) (ys : list Values.word) (call : call_site).
Let lo := layout_of md.
Let combined := ConvertedChild.combined OutsideStep w md os a route ge outer ys call.

Lemma finish before flags words rc0 x inner entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last addr z val base obj pc stop :
  let f := fn x in let pm := lo_place lo f in let rc := context x in
  let first := cursor f st locals cs b (lead ++ ins) j m fuel in
  let cur := cursor f st locals cs b ins j m fuel in
  let next := cursor f last locals cs b rest j (store_bytes m addr (operand_size z) val) fuel in
  SelectRuntime.honest w rt -> program_ok md ge -> MissEntry.entry w md outer before flags call ys words rc0 ->
  BufferedStoreRetained.scalar w outer -> ConvertedInvoke.nested OutsideStep w md os a ge outer ys outer first pc u ->
  ConvertedCut.anchor w md os a outer ys inner u -> ConvertedInvoke.direct md outer inner first u ->
  SelectLocalPrefix.declarations (lead ++ ins) = SelectLocalPrefix.declarations rest ->
  local_roots w md outer first u K ro -> In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  active_frame w md os a inner entry first u -> body pm rc entry st u ->
  chain md (call_machine inner) cs entry u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  retained_on w md outer first u K ro arrays -> suspended_demands w md outer cur u K ro ->
  SelectMap.mapped_slots w (call_machine outer) K m u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine outer)) = SelectRuntime.released ->
  body_demands w md first u K ro -> local_path ge lo [] first next ->
  chain md (call_machine inner) cs entry v ls -> body pm rc entry last v -> mapped v = mapped u ->
  (forall y, bytes v y = write_at z (bytes u) addr val y) -> K base -> object_region base (m_regions m) = Some obj ->
  r_life obj = Live -> Values.addr base <= addr -> addr + operand_size z <= r_end obj ->
  (exists y, site os md y next stop) -> item_start os md stop -> frame_ready next -> combined outer next stop v.
Proof.
  intros f pm rc first cur next Honest Program Entry Stable Child Anchor Direct Decl Excluded At Plan Ctx Active Body Chain Callers
    Ret Parents Scanned Free (Prior & Roots & Homes) Path Saved State Mapping Store Kept Found Alive Low High Site Begin Frame.
  destruct Child as (_ & NE & Actual & Replay & Account & Bank & Map & _ & Locals & _).
  pose proof (proj1 (proj1 Entry)) as Parent. pose proof Program as (Valid & Plain & Reads & Env).
  destruct (ConvertedChild.setup w md os a outer ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
  pose proof Anchor as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
  pose proof (BufferedScan.active_shape_access _ _ _ _ a inner outer entry first u K ro arrays Valid Setup
    (SelectRuntime.linked_origins _ _ Honest) Map At Active Ret (proj1 Scanned)) as Shape.
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Past.
  assert (Live : body_demands w md next u K ro).
  { split.
    { pose proof (proj2 (proj2 (BufferedClearPayload.follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Past Path Prior))) as Later.
      intros n ptr Class Need Not Read off Slot.
      eapply home_change; [exact (Later _ _ Class Need Not Read _ Slot)|reflexivity|auto|auto|auto|].
      intros y Meta. split; reflexivity. }
    eapply SelectForwardKeep.keep_body with (w:=w); [exact Valid|exact Plain|exact Reads|exact Env|exact Past|
      exact Path|exact (fun _ h => h)|exact Prior|exact Roots|exact Homes|]. intros. left. split; [simpl; tauto|reflexivity]. }
  assert (H : retained_on w md outer cur u K ro arrays) by (destruct Ret; constructor; assumption).
  destruct (BufferedStore.store_after w md os a x outer inner entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last
    addr z val base obj Setup Stable Survive Plan Ctx Active Body Chain Callers H Parents Scanned Shape Free Saved State Mapping Store Kept Found
    Alive Low High Live Excluded) as (After & Resident & Words).
  right. left. split; [exact Site|]. split; [reflexivity|]. split; [exact NE|].
  split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Path)|].
  split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Path)|].
  split; [eapply Ledger.advance; [exact Account|apply History.same; reflexivity]|].
  split; [eapply SelectBank.change; [exact Bank|reflexivity]|].
  split; [unfold FixedSender.backed; now rewrite Mapping|]. split; [exact Resident|].
  split.
  { eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (proj1 (body_frame _ _ _ _ _ Body))|exact (proj1 (body_frame _ _ _ _ _ State))|exact Plan|exact Ctx|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|exact Words|exact Decl|exact (proj1 Excluded)|exact Kept|exact Found|reflexivity|].
    intros y Away. split; [|reflexivity]. unfold store_bytes. cbn [m_bytes].
    destruct ((addr <=? y) && (y <? addr + operand_size z)) eqn:Inside; [|reflexivity].
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside. lia. }
  split; [exact Begin|]. exists inner. split.
  - eapply ConvertedChild.keep; [exact Anchor|]. intros y Range. rewrite Store. apply write_bytes_outside.
    pose proof (proj1 (proj2 (BufferedAccess.private_root _ _ _ _ Setup))) as Floor.
    assert (InStack : reserved (call_machine outer) y) by (left; lia).
    pose proof (proj1 (protected_at _ _ _ _ _ _ _ _ H y (SelectRuntime.protect_reserved _ _ _ _ _ _ _ InStack) _ _ Kept Found)).
    unfold operand_size in High. lia.
  - split; [apply running; [exact Frame|now exists entry|exact Begin]|].
    unfold ConvertedInvoke.direct,BufferedAccess.level in *. cbn [first next cursor lf_at lc_frame] in Direct |- *.
    rewrite (proj1 (body_frame _ _ _ _ _ State)), <- (proj1 (body_frame _ _ _ _ _ Body)). exact Direct.
Qed.

(** An ordinary store checks the destination before it writes. A
    renewed check uses the same packet replay as a load. *)
Theorem store before flags words rc0 x inner entry l pc u :
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md outer before flags call ys words rc0 ->
  BufferedStoreRetained.scalar w outer -> fam_store x = true -> site os md x l pc ->
  frame_ready l -> ConvertedInvoke.nested OutsideStep w md os a ge outer ys outer l pc u ->
  ConvertedCut.anchor w md os a outer ys inner u -> ConvertedInvoke.direct md outer inner l u ->
  active_frame w md os a inner entry l u ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (ConvertedDelivery.returned OutsideStep w ge call) ge lo (cuts os md)
    combined outer false l pc u.
Proof.
  intros Honest Built Labels Program Entry Stable Ok Site Control Child Anchor Direct Active.
  pose proof Child as (_ & _ & _ & Replay & _ & _ & _ & Roots & _).
  pose proof Program as (Valid & Plain & Reads & Env).
  refine (ProviderLoan.transfer a route OutsideStep (ConvertedDelivery.returned OutsideStep w ge call) ge lo outer
    (cuts os md) combined (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (access_site true store_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (store_shape x e Test) as (p & donor & ptr & delta & side & n & al & d & t & Supply & Good & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [-> Site]. destruct l as [[f st locals doom pt] cs m fuel].
    destruct (ConvertedChild.setup w md os a outer ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
    pose proof (BufferedClearAfter.loan_bounds _ _ _ _ _ Setup (bounds_at _ _ _ _ _ _ _ _ Active)) as Bounds.
    pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Below & _ & Thread & Lim & _).
    pose proof Entry as ((Parent & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (Low0 & _) & _).
    assert (Physical : preservation w md c) by (destruct Preserve; constructor; assumption).
    pose proof (conj Physical Low0) as Loan.
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    assert (Sub : forall y, reserved (call_machine inner) y -> reserved (call_machine c) y).
    { change (forall y, reserved (call_machine inner) y -> reserved (call_machine outer) y).
      unfold reserved,cc. rewrite Thread,Lim. intuition lia. }
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src & Size).
    destruct (interval_from true _ _ _ _ _ _ _ _ _ _ _ _ All Src I)
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q ptr side n Write al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      destruct delta; [right; apply in_or_app; right|]; now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := RawStore t 0 d (Tmp q)). set (check := original_guard q ptr side n Write al prior).
    set (ins := prefix_code_from p donor ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw. destruct delta; cbn [prefix_code_from app];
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
    assert (Eq : emitted x = checked_lines_from (context x) p donor delta side n Write al (rraw_store (context x) t d)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed.
    unfold store_ok in Good. cbn zeta in Good.
    destruct (scalar_store_size t) as [z|] eqn:Width; [|discriminate].
    destruct (Semantics.width_value_class t) as [k|] eqn:Class; [|discriminate].
    destruct (base_ok (context x) p delta) eqn:Base; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    destruct (access_offset_ok x delta) eqn:Index; [|discriminate].
    rewrite !andb_true_iff, Z.leb_le in Good. destruct Good as [[[[[[Frame Kind] Span] PI] PH] Data] Fold].
    apply temp_member in PI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (DataOK : store_operand pm (context x) c entry u k d).
    { apply (store_home x pm c entry u k d Pm Bounds Data). intros name src ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    assert (F : folded pm p ptr delta).
    { destruct delta; [|now apply name_eqb_true in Fold]. apply andb_true_iff in Fold as [D H].
      apply temp_member in D. apply negb_true_iff in H. unfold kept in H. unfold folded. rewrite Inventory.
      split; [exact D|]. split; [intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J D)|].
      rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home. now rewrite H. }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    rewrite <- Inventory in PI,Q.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Strip) as Now.
    pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Now)) as Typed.
    destruct (donor_home x pm p donor ptr delta gap q side n Write al prior (locs ++ raw :: (trail ++ extra) ++ rest)
      (b_label b) (b_jump b) slotP Pm (or_intror Supply) F PI LP Slot)
      as (Use & DUse & SameBase & MemberD & slotD & LDnr & SlotD).
    pose proof (Typed p P Use PI) as Operand.
    destruct (donor_value pm st donor (Typed donor P DUse MemberD))
      as (donorAddr & cap & Donor & Lower & Bits).
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_offset ge x pm st entry u delta c m Pm Body Index Bounds
      ltac:(intros sub name IsIndex; subst delta; apply (Typed name L); destruct sub; first [now left | right; now left]))
      as (amount & AtIndex & Offset).
    { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
    destruct (read_base a c lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
      as (baseAddr & addrCap & Input & _ & _ & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotD S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ donor P slotD Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact MemberD|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    destruct Roots as (K & ro & arrays & Ret & Excluded & Old & Parents & Scanned & Free).
    pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Past.
    destruct (BufferedClearPayload.follow_body _ _ _ _ _ K m ro u Valid Plain Reads Env Past Strip (proj1 Old)) as (_ & _ & Current).
    rewrite Inventory in MemberD. destruct (named_operand w md rt K m ro u (lc_frame cur) donor _ slotD Honest Current MemberD DUse Bits LDnr) as [Root Link].
    assert (H : retained_on w md outer cur u K ro arrays) by (destruct Ret; constructor; assumption).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    refine (store_segment_with guard_at (fun _ _ _ _ _ h => h) (result:=fun _ => ConvertedDelivery.returned OutsideStep w ge call outer)
      (fun _ _ _ _ h => h) os md x a mode ge _ w c st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p donor baseAddr addrCap donorAddr slotD delta amount cap n al (start os x)
      ptr q d t k z entry ls K ro arrays side prior (call_machine inner) Built Labels X Frame Kind Width Class DataOK
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost Size Span (Move _) Fits Offset SlotD Access Input SameBase Donor Lower
      Root Link
      (report_at w md os a c inner entry _ u K m ro (lc_frame cur) donor _ slotD _ _ _ _
        Loan Thread Active Plan Ctx Body Current MemberD DUse Bits LDnr)
      (RemoteStore.guard _ _ _ _ _ _ _ _ _ _ _ _ _ Program Entry Now Count)
      (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Sub Chain Body Room _ Placed Interior _).
    { intros next More. exact (proj1 (ConvertedLive.typed_after _ _ _ _ _ _ _ _ _ _ _ _ Program Entry Now More)). }
    intros last v addr val id obj next More Saved State Mapping Store EqId Kept Found Alive Low High.
    rewrite EqId in Low.
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. unfold ProviderLoan.next. rewrite Cut'. apply as_tree,SelectRun.leaf.
    refine (finish _ _ _ _ x inner entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u v K ro arrays ls last
      addr z val id obj _ _ Honest Program Entry Stable Child Anchor Direct
      (declarations_from lead p donor ptr delta gap q side n Write al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I)
      Excluded At Plan Ctx Active Body Chain Callers Ret Parents Scanned Free Old
      (rt_trans _ _ _ _ _ Strip More) Saved State Mapping Store Kept Found Alive Low High _ Begin _).
    - now apply Site'.
    - split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
Qed.
End Writes.
