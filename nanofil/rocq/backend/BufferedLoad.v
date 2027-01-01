(** A load can overwrite the register that held the pointer. To see
    why the read was safe, we look up the pointer before the processor
    checks it. We then follow the code until it reports an error or
    puts the value in its register or frame slot. *)
From Stdlib Require Import String List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoadSegment SelectLet SelectCompare SelectFootprint SelectInv.
From Backend Require Import SelectSpill SelectAccessStep.
From Backend Require Import SelectRouting.
From Backend Require Import SelectLoad RootAccessPath RootAccessRun RootLoadSegment.
From Backend Require LocatedCuts LocatedFrameDemand RootReadFacts ProviderLoan PacketTransfer RootSegment
  BufferedOrigin BufferEntry OpenLocated Ledger BufferedBase BufferedSegment BufferedAdvance FixedPublic
  FixedAnchor BufferedFrame BufferedReadWindow BufferedCut BufferedLet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

(** The scalar read uses the private frame but preserves the public caller's loan. *)
Theorem load {how : BufferedOrigin.binding} (route : routing a) : unique_labels (output_lines os) = true ->
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  forall x outer inner l pc u, BufferedOrigin.buffered outer = true -> fam_load x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] outer inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge outer l -> Ledger.account w (call_memory outer) (lc_mem l) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route outer) outer false l pc u.
Proof.
  intros Labels Honest Built x outer inner l pc u Adapter Ok Site Inv OpenPath Account.
  apply BufferedSegment.provider.
  set (rep := BufferedBase.either w md os a how OutsideStep ge route outer).
  set (sites := BufferedBase.support w md os a route) in *.
  refine (ProviderLoan.transfer a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge lo outer
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (access_site true load_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (load_shape x e Test) as (p & donor & ptr & delta & side & n & rights & al & d & k & t & Supply & Good & Lines & Source).
    destruct (BufferedReadWindow.instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
      as (entry & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & Objects & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Block & Placed & Interior & [End Begin] & Site').
    pose proof (proj1 Site) as X. pose proof (proj1 (BufferedCut.program _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv)) as Valid.
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src & Size).
    destruct (interval_from true _ _ _ _ _ _ _ _ _ _ _ _ All Src ltac:(destruct k; exact I))
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q ptr side n rights al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      destruct delta; [right; apply in_or_app; right|]; now left. }
    set (raw := Let d k (RawLoad t 0) [Tmp q]). set (check := original_guard q ptr side n rights al prior).
    set (ins := prefix_code_from p donor ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
    assert (Pt : source g ++ extra ++ rest = lead ++ ins).
    { rewrite Code. unfold ins,check,raw. destruct delta; cbn [prefix_code_from app];
        repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    rewrite Pt in Active,Inv,OpenPath,Account |- *.
    pose proof Inv as [Facts _ _ Program Path Replay _ Anchor _ _ Roots _ _].
    pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
    pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
    pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Facts) as Inputs.
    pose proof (conj (BufferedBase.physical _ _ _ Ready) (proj1 (BufferedBase.limits _ _ _ Ready))) as Loan.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active))
      as [Bounds _]. pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & Thread & _).
    assert (Eq : emitted x = checked_lines_from (context x) p donor delta side n rights al (rraw_load (context x) t k d)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed,Begin,Site'.
    unfold load_ok in Good. cbn zeta in Good.
    destruct (SelectLoadLine.scalar_load t k) as [z|] eqn:Width; [|discriminate].
    destruct (base_ok (context x) p delta) eqn:Base; [|discriminate].
    destruct (has_location (context x) d) eqn:Dst; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    destruct (access_offset_ok x delta) eqn:Index; [|discriminate].
    rewrite !andb_true_iff, Z.leb_le in Good. destruct Good as [[[[[[[Frame Kind] Span] PI] PH] DI] DH] Fold].
    apply temp_member in PI,DI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    assert (F : folded pm p ptr delta).
    { destruct delta; [|now apply name_eqb_true in Fold]. apply andb_true_iff in Fold as [D H].
      apply temp_member in D. apply negb_true_iff in H. unfold kept in H. unfold folded. rewrite Inventory.
      split; [exact D|]. split; [intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J D)|].
      rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home. now rewrite H. }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge outer cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,DI,Q.
    destruct (donor_home x pm p donor ptr delta gap q side n rights al prior (locs ++ raw :: (trail ++ extra) ++ rest)
      (b_label b) (b_jump b) slotP Pm (or_intror Supply) F PI LP Slot)
      as (Use & DUse & Direct & MemberD & slotD & LDnr & SlotD).
    pose proof (BufferedLet.typed w md ge outer cur how Program Facts Reach p P Use PI) as Operand.
    destruct (donor_value pm st donor (BufferedLet.typed w md ge outer cur how Program Facts Reach donor P DUse MemberD))
      as (donorAddr & cap & Donor & Lower & Bits).
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_offset ge x pm st entry u delta c m Pm Body Index Bounds
      ltac:(intros sub name IsIndex; subst delta; apply (BufferedLet.typed w md ge outer cur how Program Facts Reach name L); destruct sub; first [now left | right; now left]))
      as (amount & AtIndex & Offset).
    { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
        cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
    destruct (read_base a c lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
      as (addr & addrCap & Input & _ & _ & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotD S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ donor P slotD Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact MemberD|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    pose proof Roots as (K & ro & arrays & Ret & _ & [Old _] & _). pose proof Program as (_ & Plain & Reads & Env).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (RootReadFacts.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env (proj1 Inputs) Initial Strip Old) as (_ & _ & Current).
    rewrite Inventory in MemberD. destruct (named_operand w md rt K m ro u (lc_frame cur) donor _ slotD Honest Current MemberD DUse Bits LDnr) as [Root Link].
    assert (H : retained_on w md c cur u K ro arrays) by (apply ProviderLoan.retained; destruct Ret; constructor; assumption).
    assert (HD : integer_destination pm (context x) c entry m u d).
    { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
      apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d k ofs Plan Ctx); cbn [SelectCopy.at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    refine (load_segment_by (result:=fun _ => BufferedBase.checked OutsideStep w ge outer) (fun _ _ _ _ h => h) os md x a mode ge _ w c entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p donor addr addrCap donorAddr slotD delta amount cap n rights al (start os x)
      ptr q d t k z K ro arrays side prior Built Labels X Frame Kind Plan Ctx Width HD DI (fun j => U _ _ j DI)
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost Size Span
      (Move _) Fits Offset SlotD Access Input Direct Donor Lower Root Link
      (conj Count (fun _ => ex_intro _ outer (conj Program (conj Inputs (conj Reach
        (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip))))))
      H Rep (report_at w md os a c inner entry _ u K m ro (lc_frame cur) donor _ slotD _ _ _ _
        Loan Thread Active Plan Ctx Body Current MemberD DUse Bits LDnr)
      Placed Interior _).
    intros next v More [_ [last ->]] State Effect (mid & PrefixRun & Mid & Mem & Step).
    rewrite End. apply as_tree, SelectRun.leaf. unfold ProviderLoan.next. rewrite End. apply RootSegment.local_leaf.
    pose proof (RootReadFacts.prefix _ _ _ _ _ _ _ _ _ Program (proj1 Inputs) Initial PrefixRun Step Effect eq_refl
      (eq_sym (declarations_from lead p donor ptr delta gap q side n rights al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I))) as Full.
    destruct (BufferedAdvance.advance OutsideStep w md os a ge (FixedAnchor.tail w md os a how) how outer inner Adapter sites entry _ u _ v _ _
      (SelectRuntime.linked_origins _ _ Honest) Inv OpenPath Active At ltac:(discriminate) State Full
      ltac:(split; [reflexivity|]; split; [exact Objects|]; split; [exact Neg|discriminate]) Begin) as [Now Later].
    split; [reflexivity|]. split; [now apply Site'|]. left. now exists inner.
Qed.
End File.
