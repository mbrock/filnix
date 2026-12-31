(** A program can test a pointer without loading or storing a value.
    The IR consumes the proof with a touch, but the processor goes
    straight from the [[check]] to the next instruction. We match that
    branch even when the program checks only one bound. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64Checks Amd64Survives
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep
  SelectDriver SelectScalar SelectInv SelectMoves SelectLayout SelectCopy SelectWindows SelectLocalWindow
  SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource SelectLoadForm SelectLoadResult SelectLoad
  SelectLet SelectFootprint SelectRetained.
From Backend Require Import SelectRouting.
From Backend Require Import SelectTouch RootAccessRun RootAccessPath.
From Backend Require LocatedCuts LocatedFrameDemand SelectRuntime ProviderLoan PacketTransfer RootSegment
  RootReadFacts BufferedOrigin BufferEntry OpenLocated Ledger BufferedBase BufferedSegment
  BufferedAdvance FixedPublic FixedAnchor BufferedFrame BufferedReadWindow BufferedLet.
Import ListNotations.
Local Open Scope Z_scope.

(** The successful path advances the IR past both the check and the touch. *)
Theorem touch {how : BufferedOrigin.binding} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  unique_labels (output_lines os) = true -> SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  forall x outer inner l pc u, BufferedOrigin.buffered outer = true -> fam_touch x = true -> site os md x l pc ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] outer inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge outer l -> Ledger.account w (call_memory outer) (lc_mem l) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route outer) outer false l pc u.
Proof.
  intros Labels Honest Built x outer inner l pc u Adapter Ok Site Inv OpenPath Account.
  apply BufferedSegment.provider.
  set (rep := BufferedBase.either w md os a how OutsideStep ge route outer).
  set (sites := BufferedBase.support w md os a route) in *.
  refine (ProviderLoan.transfer a route OutsideStep (BufferedBase.checked OutsideStep w ge) ge (layout_of md) outer
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (access_site true touch_item os md x Ok) as (ord & eb & k & e & Act & Test & Empty & Original).
  destruct (touch_shape _ _ Test) as (p & side & n & r & al & Good & Lines & Source).
  destruct (BufferedReadWindow.instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & Objects & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & [End Begin] & Next).
  destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (Source _ Chunk) as (q & old & Src & Size).
  destruct (access_interval true _ p p None q side n r al old (Touch q) All Src I)
    as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & _).
  set (tail := trail ++ extra). assert (Last : prepared_insts tail = []) by (unfold prepared_insts,tail in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := original_guard q p side n r al prior :: locs ++ Touch q :: tail ++ rest).
  assert (Eq : source g ++ extra ++ rest = lead ++ ins).
  { unfold ins,tail. rewrite Code. cbn [prefix_code]. rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc. }
  rewrite Eq in Active,Body,Inv,OpenPath,Account |- *.
  assert (Lines' : emitted x = checked_lines (context x) p None side n r al []) by (unfold emitted; rewrite Act; apply Lines).
  rewrite Lines' in Here,Inside,End,Begin,Next.
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof Inv as [Facts _ _ Program Path Replay _ Anchor _ _ Roots _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Facts) as Inputs.
  pose proof (conj (BufferedBase.physical _ _ _ Ready) (proj1 (BufferedBase.limits _ _ _ Ready))) as Loan.
  pose proof Program as (Valid & Plain & Reads & Env). pose proof (valid_function_temps _ _ Valid At) as Unique.
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
    apply in_flat_map. exists (original_guard q p side n r al prior). split; [|now left].
    rewrite Body. apply in_or_app. right. apply in_or_app. right. now left. }
  unfold touch_ok in Good. cbn zeta in Good. destruct (slot _ _) as [off|] eqn:Slot; [|discriminate].
  rewrite !andb_true_iff in Good. destruct Good as [[[[Base Frame] Kind] PI] PH].
  apply temp_member in PI. apply kind_member in Kind.
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
  assert (LP : pm_lower pm p = HSlot off).
  { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc. unfold kept in PH. now rewrite PH,Slot. }
  assert (Ghost : pm_home pm q = HGhost q false).
  { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
    exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
  set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
  assert (Use : In p (next_uses (lf_at (lc_frame cur)))) by
    exact (checked_use pm p p None gap q side n r al prior _ _ _ eq_refl).
  pose proof Roots as (K & ro & arrays & Ret & _ & [Old _] & _).
  destruct (RootReadFacts.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env (proj1 Inputs) Path Strip Old) as (_ & Reach & Current).
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active))
    as [Bounds _]. pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & Thread & _).
  assert (Earlier : RootAccessPath.reuse_at md ge cur side prior).
  { split; [exact Count|]. intros _. exists outer. split; [exact Program|]. split; [exact Inputs|].
    split; [exact Reach|exact (RootAccessPath.replay_local _ _ _ _ _ _ Program Inputs Replay Strip)]. }
  assert (Image : body pm (context x) s st u).
  { destruct Rep as (pl & rc & Plan' & Ctx' & Image). cbn [at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Image.
    rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. now injection Ctx' as <-. }
  rewrite <- Inventory in PI,Q.
  destruct (read_base a c lo x pm s st u p off None 0 Pm PH Base PI LP Image (BufferedLet.typed w md ge outer cur how Program Facts Reach p P Use PI) eq_refl Bounds)
    as (addr & cap & Input & Lower & Bits & Fits & Move).
  { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
      cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
  assert (Access : slot_access (context x) c s m u off S64 Read).
  { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Image))].
    eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P off Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact PI|now right]. }
  rewrite Inventory in PI. destruct (named_operand w md rt K m ro u (lc_frame cur) p _ off Honest Current PI Use Bits LP) as [Root Link].
  assert (U : forall k, In (q,k) (pm_temps pm) -> k = A).
  { rewrite Inventory in Q |- *. intros j J. exact (LocatedCuts.unique_class _ _ _ _ Unique J Q). }
  destruct (access_path ge md (fn x) st locals cs (b_label b) gap locs (Touch q :: tail ++ rest) (b_jump b) m fuel p p None 0 q addr cap
    side n r al prior K ro arrays u _ Earlier (retained_heap _ _ _ _ _ _ _ _ Ret) Root
    eq_refl Gap Skip eq_refl Input Lower Fits (proj1 (proj1 Size)) Q U Ghost Inventory) as [Half Check].
  set (answer := access_res m (raw_address addr 0) cap n r al).
  assert (Target : exists out code, let next := cursor (fn x) out locals cs (b_label b) code (b_jump b) m fuel in
    local_path ge lo [] cur next /\ (answer = Some ok -> code = rest /\ only_ghosts st out) /\
    (forall why, answer = Some (RTrap why) -> next = cur)).
  { destruct answer as [[[]|why|why]|] eqn:A; try (exists st,ins; split; [apply rt_refl|split; [discriminate|reflexivity]]).
    destruct (Check ok A) as (out & Run & Only & _). exists out,rest. split.
    - eapply rt_trans; [exact Run|exact (touch_step _ _ _ _ _ _ _ _ _ _ _ _ _ Last)].
    - split; [now split|discriminate]. }
  destruct Target as (out & code & Run & Pass & Fail).
  set (next := cursor (fn x) out locals cs (b_label b) code (b_jump b) m fuel).
  assert (Heap : retained_on w md c next u K ro arrays) by (apply ProviderLoan.retained; destruct Ret; constructor; assumption).
  pose proof (rt_trans _ _ _ _ _ Strip Run) as Steps.
  refine (checked_segment_by (result:=fun _ => BufferedBase.checked OutsideStep w ge outer) (fun _ _ _ _ h => h) os md x a mode ge lo _ w c s
    (at_inst (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) next u K ro arrays p addr off None 0 cap side n r al (start os x) []
    Built Labels X Frame Kind (report_at w md os a c inner s _ u K m ro (lc_frame cur) p _ off _ _ _ _ Loan Thread Active Plan Ctx Image Current PI Use Bits LP)
    Heap Root Link (Move _) Slot Access (local_run _ _ _ _ _ Steps) Half Size Here Inside _ _).
  - intros why Bad. fold next in Fail. rewrite (Fail why Bad). exact (Check _ Bad).
  - intros i t Ok' _ Len Bytes Map _ _ Keep _ _. destruct (Pass Ok') as [Done Only]. subst code.
    cbn [List.length] in Len. rewrite Nat.add_0_r in Len. subst i. rewrite End. apply as_tree, SelectRun.leaf. unfold ProviderLoan.next. rewrite End. apply RootSegment.local_leaf.
    assert (State : active md s next t).
    { exists (lowered x),(context x). split; [exact Plan|]. split; [exact Ctx|]. apply Keep. eapply ghost_body; eassumption. }
    assert (Effect : private_effect s (at_inst (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u next t).
    { split; [reflexivity|]. split; [reflexivity|]. split; [exact (proj1 Only)|]. split; [exact Map|]. split; [reflexivity|intros y _; now rewrite Bytes]. }
    assert (Step : private_step ge lo s (at_inst (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u next t).
    { split; [exact Effect|]. exists []. split; [exact Steps|]. split; [|now apply fixed_slots].
      split; [reflexivity|]. split; [|now apply unchanged_words]. symmetry.
      exact (access_declarations lead p p None gap q side n r al prior locs (Touch q) tail rest Lead Gap Skip Last I). }
    destruct (BufferedAdvance.advance OutsideStep w md os a ge (FixedAnchor.tail w md os a how) how outer inner Adapter sites s _ u next t _ _
      (SelectRuntime.linked_origins _ _ Honest) Inv OpenPath Active At ltac:(discriminate) State Step
      ltac:(split; [reflexivity|]; split; [exact Objects|]; split; [exact Neg|discriminate]) Begin) as [Now Later].
    split; [reflexivity|]. split; [now apply Next|]. left. now exists inner.
Qed.
