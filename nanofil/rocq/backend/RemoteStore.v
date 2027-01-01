(** A full pointer check needs no evidence from an earlier access.
    The collector can change the set of live [[root|roots]] between the check
    and the write. Both replays then resume at the same point in the private body. *)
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
From Backend Require Import BufferedClearSegment.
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
  pose proof Entry as ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & Upper & _ & _ &
    (Low & Apart0 & Pages) & _ & Parents0 & _).
  pose proof Anchor as (pl0 & addr0 & resume & Plan0 & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Lent & Old & Meta & Links & Bytes).
  pose proof Return as (Test & (Pop & _ & SP0 & Floor & Thread & Lim & Head & _) & _).
  set (entry := call_machine root) in *.
  assert (Below : stack entry < stack (call_machine c)) by lia.
  assert (Bound : within c entry) by (split; [lia|exact Lim]).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  assert (Ready : BufferedAccess.ready w md c).
  { exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart0 (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ before Parents0) (or_intror (conj Label Public)))))). }
  assert (Setup : BufferedAccess.setup w md c root).
  { constructor; [exact Ready|exact (conj Below (conj Floor (conj Thread (conj Lim (conj Head Loan)))))|].
    intros p H. apply Lent. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  assert (Map : FixedSender.backed c u).
  { intros p H. apply Backed. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  assert (Locals : SelectLocalState.live w md c l u) by (intro Ne; elim Ne; now rewrite Name).
  set (lo := layout_of md) in *.
  apply andb_true_iff in Ok as [Ok Full]. unfold fam_variable in Ok.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (clear_site os md x _ _ Built Ok) as (ord & eb & off & e & p & n & idx & side & Act & Good & Accepted & Empty & Original & Lines & Source).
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
    rewrite Act,B in Full.
    assert (NoPrior : prior = []).
    { assert (Guard : In check (b_insts b)).
      { rewrite Block,Pt. apply in_or_app. right. apply in_or_app. right. now left. }
      pose proof (proj1 (forallb_forall _ _) Full check Guard) as Allowed.
      unfold check,original_guard in Allowed. destruct side; [discriminate|].
      destruct prior as [|h [|j tl]]; [reflexivity|discriminate|discriminate]. }
    rewrite Pt in Active,Actual,Replay,Roots,Locals,Account,Bank,Name,CS |- *.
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
    refine (clear_segment_by (result:=ConvertedDelivery.returned E w ge call) (fun _ _ _ _ h => h) w md os a mode ge _ x c root entry st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u K ro arrays p addr slotP false cap q n (b_label b) idx (start os x) side prior
      Program Honest Built Labels X At Setup Old Bytes Outside Reach Stable (fun bad => False_rect _ (Bool.diff_false_true bad)) Machine Plan Ctx Poll Kind Active Body Map HereHeap Current Wait Scanned Free
      Excluded Locals Spare Slot Access Saved PI LP Input Lower Bits Lead Skip Last Q Ghost (fun k => U _ _ k Q)
      (conj Count (fun neq => False_rect _ (neq NoPrior))) Placed Interior
      _ (fun z Path => proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry
        (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Now Path))) _).
    { destruct n; cbn in Accepted |- *; intuition discriminate. }
    intros last t value tag next More Protected Back State Resident Private.
    rewrite End. apply as_tree, SelectRun.leaf. left.
    split; [reflexivity|]. split; [now apply Site'|]. split; [exact Begin|]. split; [exact CS|]. split; [exact Name|].
    split; [split; [reflexivity|split; [exact Objects|split; [exact Neg|discriminate]]]|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Strip) More)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Now More)|].
    split; [eapply Ledger.advance; [exact Account|apply History.same; reflexivity]|].
    split; [eapply SelectBank.change; [exact Bank|reflexivity]|].
    split.
    { intros r H0. apply Back. unfold BufferedOrigin.lent. rewrite Buffered. exact (proj1 (PacketTransfer.physical_loan _ _ Test) H0). }
    split; [exact Resident|]. exists root. split; [|exact State].
    exists pl0,addr0,resume. do 12 (split; [assumption|]). exact Protected.
Qed.
