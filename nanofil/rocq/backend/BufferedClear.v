(** A pointer store can call the collector between the [[check]] and
    the write. When the source is a temporary, the processor reloads
    its [[lower]] after the call. The program either reports a failed
    check or resumes with the field and its shadow updated together. *)
From Backend Require BufferedAccess BufferedBase BufferedFrame BufferedLet BufferedOrigin BufferedSegment BufferedUpdate FixedPublic.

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
From Backend Require Import BufferedReadWindow.
From Backend Require Import RootAccessPath.
From Backend Require RootPollMoves PacketTransfer SelectLiveness.
From Backend Require Import BufferedClearSegment.
From Backend Require BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Theorem row {how : BufferedOrigin.binding} (mode : routing a) c atomic (accept : plan_item -> value -> bool) :
  (forall x val, accept x val = true -> stored_source x val) ->
  BufferedOrigin.buffered c = true -> SelectRuntime.honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  forall x l pc u inner, site os md x l pc -> reaches mode c pc u -> pointer_store_form atomic (accept x) x = true ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] c inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge mode c) c false l pc u.
Proof.
  intros Accept Test Honest Built Labels x l pc u inner Site Machine Ok Inv OpenPath Account.
  apply BufferedSegment.provider.
  destruct (clear_site os md x _ _ Built Ok) as (ord & eb & off & e & p & n & idx & side & Act & Good & Accepted & Empty & Original & Lines & Source).
    destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
      as (entry & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & Objects & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Block & Placed & Interior & [End Begin] & Site').
    pose proof (proj1 Site) as X. pose proof Inv as [_ _ _ [Valid _] _ _ _ _ _ _ _ _ _].
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src).
    destruct (access_interval true _ p p None q side 8 Write 8 old (RawStorePointer 0 n (Tmp q) (pointer_effects atomic)) All Src I)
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
    set (raw := RawStorePointer 0 n (Tmp q) (pointer_effects atomic)).
    set (check := original_guard q p side 8 Write 8 prior).
    set (ins := check :: locs ++ raw :: (trail ++ extra) ++ rest).
    assert (Pt : source g ++ extra ++ rest = lead ++ ins).
    { rewrite Code. unfold ins,check,raw. repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    rewrite Pt in Active,Inv,OpenPath,Account |- *.
    pose proof Inv as [Facts Outside _ Program Path Replay Map Anchor _ _ Roots Locals _].
    pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
    pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
    pose proof (FixedPublic.inputs _ _ _ _ Valid Facts) as Inputs.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (Bounds & _).
    pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & _ & _ & _ & _ & Intact).
    pose proof (BufferedBase.prior _ _ _ _ Setup) as Prior.
    assert (Eq : emitted x = checked_lines (context x) p None side 8 Write 8
      (store_lines atomic (context x) (b_label b) idx n p)).
    { unfold emitted. rewrite Act,(proj1 Aligned),Lines. destruct atomic; cbn [store_lines pointer_effects Validate.atomic_store_effects flat_map].
      - now rewrite app_nil_r.
      - unfold helper_lines,clear_lines. rewrite <- flat_map_app. reflexivity. }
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
    pose proof Program as (_ & Plain & Reads & Env).
    destruct Roots as (K & ro & arrays & H & Excluded & [Live _] & Wait & Scanned & Free).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (RootPollMoves.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env (proj1 Inputs) Path Strip Live) as (_ & Reach & Current).
    rewrite <- Inventory in PI,Q.
    pose proof (BufferedLet.typed w md ge c cur how Program Facts Reach p P Use PI) as Operand.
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
    pose proof (match BufferedBase.cases _ _ _ Ready with or_introl G => PacketRoot.Generic.pointer_stable _ _ _ G | or_intror (ex_intro _ _ fixed) => BufferedOrigin.pointer _ _ _ (proj1 (proj1 fixed)) end) as Stable.
    refine (clear_segment_by (result:=BufferedBase.checked OutsideStep w ge) (fun _ _ _ _ h => h) w md os a mode ge _ x c inner entry st locals cs (b_label b)
      lead locs (trail ++ extra) rest (b_jump b) m fuel u K ro arrays p addr slotP atomic cap q n (b_label b) idx (start os x) side prior
      Program Honest Built Labels X At (BufferedAccess.prepared _ _ _ _ Setup) Prior Intact Outside
      (SelectLiveness.reached_body _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Reach) Stable (fun _ => conj Setup Reach) Machine Plan Ctx Poll Kind Active Body Map HereHeap Current Wait Scanned Free
      Excluded Locals Spare Slot Access Saved PI LP Input Lower Bits Lead Skip Last Q Ghost (fun k => U _ _ k Q)
      (conj Count (fun _ => ex_intro _ c (conj Program (conj Inputs (conj Reach (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip)))))) Placed Interior
      (Accept _ _ Accepted) (fun z Steps => BufferedLet.typed w md ge c z how Program Facts
        (proj1 (SelectLiveness.carry_path_member _ _ _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Reach Steps))) _).
    intros last t value tag next More Protected Back State Resident Private.
    rewrite End. apply as_tree, SelectRun.leaf.
    refine (BufferedUpdate.advance (how:=how) OutsideStep w md os a ge mode c inner _ _ u next _ t entry [] Test Inv OpenPath Account
      (rt_trans _ _ _ _ _ Strip More) eq_refl Back Protected State Resident Private _ Begin _).
    - split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    - now apply Site'.
Qed.
End File.
