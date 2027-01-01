(** When the signatures differ, the caller sends a packet to the generic
    entry. A fixed function converts the arguments there. A variadic
    function copies them, so we record the copy in the caller's history. *)

From Backend Require ColdRequest PointerMode Rows.
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Amd64Flow SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack
  SelectCall SelectRuntime SelectInv SelectRetained SelectInvoke SelectMoves SelectFragment
  SelectAdapterFrame SelectImport SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews
  Text SelectAuxSlot SelectTrack SelectLayout SelectCopy SelectLiveness SelectFamilies LocatedTyped
  EmitInst SelectDirect Amd64AuditInterface Amd64AuditWorld Amd64Survives SelectEntry SelectInstall
  SelectHomes SelectWire SelectReservation SelectWindows SelectDriver.
From Backend Require SelectSuspended SelectMixed BufferedOrigin DirectManifest
  NextChoice JointFamilies JointInvariant LibraryOffer SelectDynamicForm SelectGenericSetup
  SelectIndirectRun SelectIndirectWords SelectDynamicWindow SelectFastPrefix
  SelectFastWindow SelectIndirectSetup SelectMixedWire SelectRoutes SelectFastForm
  SelectMemoryALU SelectTyped SelectScope SelectLocalStart LocatedCuts SelectBodyEntry SelectNamedTarget
  SelectLocalPrefix Amd64WordFile SelectFastStep SelectDynamicEntry SelectGenericStack JointItems.
From Backend Require PacketLocalPromoted PacketLocalOnlyShort PacketLocalMismatch SendCut.
From Backend Require PacketLocalTarget PacketLocalCases PacketPrefix BufferedBase BufferedInvoke FixedSender BufferedEntryFunction BufferedLet BufferedSaved BufferedFrame RootCallRow PacketShim BufferedScan RootRecovery PacketRoot SelectContext BufferEntry Ledger SelectReserved.
From Backend Require Import OpenLocated OpenReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context (how:BufferedOrigin.binding).
Variable evidence : @SendCut.evidence count.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := Rows.effect loader extra L.
Let sy := Abi.module_symbols md.

Theorem run : PacketLocalCases.residual (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D how evidence false.
Proof.
  unfold PacketLocalCases.residual. intros os a route
    c priv x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel s u
    Listing Policy Called Laws Built Unique X List Act At Dec On Track Ready Control State Machine
    n base g Pair Value Pin GlobalOk Own Found Find Facts Ok Words SlotLaw Hit.
  fold files A ge md w L E ptr pol in Listing,Policy,Called,Laws,Built,X,On,Track,State,Value,Pin,GlobalOk,Found,Find,Facts |- *.
  set (before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel) in *.
  destruct Track as [Inv [Actual Trace]].
  pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  destruct (PacketLocalTarget.target (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D how evidence os a route sig args n base g Listing Policy Words SlotLaw)
    as (GenericStay & Stay & FixedWords & OnlyWords & BodyWords).
  unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  pose proof Called as (_ & _ & _ & Honest & _).
  pose proof Inv as [Sender Outside Origin Program Path Replay Back Anchor _ Phase Roots LiveState Spare].
  pose proof (BufferedBase.public _ _ _ _ Ready) as PublicReady.
  pose proof (BufferedBase.member _ _ _ PublicReady) as PublicFn.
  pose proof (BufferedEntryFunction.same _ _ _ _ how _ _ _ PublicReady Anchor) as LimitLocals.
  pose proof (proj1 PublicReady) as TestBuffer.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & TLS0 & Lim0 & _).
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof Control as (_ & NoLocals & Neg & _). cbn [before lc_frame lf_locals lf_fn lc_fuel] in NoLocals,Neg.
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [Eligible Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual|] eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  assert (Choice : exists tag entry, (tag =? sig) = false /\
    (fast_object w n = Some (tag,entry) \/ (tag = 0 /\ fast_object w n = None /\ exists generic, generic_header w base generic))).
  { destruct Facts as [(sz & params & out & Obj & Positive & _)|(tag & sz & params & out & pl & Obj & _)].
    - destruct (OnlyWords _ _ _ Obj) as (None0 & j & _ & Header). exists 0,0. split; [apply Z.eqb_neq; lia|]. right. repeat split; eauto.
    - rewrite Obj in Hit. destruct (FixedWords _ _ _ _ Obj (proj1 (Z.eqb_neq _ _) Hit)) as (entry & j & Fast & _). exists tag,entry. split; [exact Hit|left; exact Fast]. }
  destruct Choice as (tag & entry & Miss & Row).
  pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built) as Checks.
  set (rel := BufferedBase.state w md os a how E ge route c []).
  set (post0 := PacketShim.post os md c rel (ptr i os x = true) (BufferedBase.either w md os a how E ge route c)).
  subst actual. destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  assert (Home : dynamic_home (placement_of x) (context x) d).
  { pose proof (import_destination_spec _ _ Dest) as H. destruct d as [|[|] dst|]; contradiction || exact H. }
  set (rc := context x) in *.
  destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
  unfold SelectFastWindow.invoke in Code. rewrite SelectIndirectSetup.split_send in Code.
  set (outgoing := reservation (Abi.fast_args args)) in *.
  set (invoke := SelectFastWindow.prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc (Abi.fast_args args)) in *.
  set (result := release outgoing ++ rfast_result rc Plan.Registers (channels_of d)) in *.
  set (done := local_label (rc_cx rc) (eb_label eb) (decimal idx) "done") in *.
  set (fastTail := ins0 "jmp" [sym done] :: middle ++ [label done]) in *.
  assert (Split : emitted x = invoke ++ result ++ fastTail).
  { unfold invoke,result,fastTail. rewrite Code. now rewrite <- !app_assoc. }
  clear Code. rename Split into Code.
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & Alloc0 & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail) as (lead & Src & Skip & Rest).
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. subst pt.
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := RawCall (binding_of rc d) (Tmp q) args) in *.
  set (check := Let q F CheckFunction [Tmp p]) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (check::call::rest) (b_jump b) m fuel Skip) as Loc.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & _).
  assert (Small : wrap S64 base = base).
  { destruct Pair as [Addr _]. destruct (nm_find _ _) in Addr.
    - rewrite Addr. apply wrap_wrap.
    - destruct Addr as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  destruct (SelectFastWindow.resume_points os md x invoke result fastTail Code Single) as [Return Returns].
  pose proof Placed as Full. rewrite Code in Full.
  pose proof (SelectFastWindow.jump_label _ _ invoke result done middle Unique Full) as Jump.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P' & R' & Body).
  change (Abi.lower_function sy (fn x) = Some pl') in P'. unfold sy in P'. rewrite Plan in P'. injection P' as <-.
  change (allocated_context sy (fn x) (lowered x) = Some rc') in R'. unfold sy in R'. rewrite Ctx in R'. injection R' as <-.
  assert (Both : In check (b_insts b) /\ In call (b_insts b)).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc.
    split; apply in_or_app; right; apply in_or_app; right; cbn [app]; [now left|right; now left]. }
  pose proof (nth_error_In _ _ B) as InBlock.
  destruct (SelectRuntime.linked_functions _ _ Honest _ _ Pin) as [Link Header].
  specialize (Header u m (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)).
  assert (Checked : function_check_res ge (mkPtr base (Fn n)) = Some ok).
  { unfold function_check_res. cbn [ptr_cap]. rewrite GlobalOk. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  rewrite <- Pm in Home,MemberQ,Ghost,Aux.
  assert (Temps : pm_temps (lo_place lo (fn x)) = function_temps (fn x)) by now rewrite Pm.
  destruct (SelectFastStep.function_binding ge lo (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel q p n base MemberQ
    ltac:(rewrite Temps in MemberQ; intros k InK; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) InK MemberQ))
    Temps Ghost Value Checked) as (last & Bind & Only & Q).
  pose proof (rt_trans _ _ _ _ _ Loc Bind) as Steps.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env PublicFn Path Steps) as [AtCall _].
  pose proof (BufferedInvoke.replay_steps _ _ _ _ _ Program PublicFn Replay Steps) as CallReplay.
  rewrite Rest in Real.
  destruct (call_window os md x ord eb b pre group post off op d invoke fastTail last locals cs outgoing Built X List Act B Alloc0 Align Prefix Pick Real
    Code (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed)
    as (Here & Inside & Suffix & Window & Site).
  rewrite <- Rest in Window,Site.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead ++ [check]),call,rest. split; [now apply nth_error_In in B|]. split; [|now split].
    rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  unfold invoke in Here,Inside,Suffix,Window,Site.
  rewrite length_app,Nat.add_assoc in Inside,Suffix,Window,Site.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Guard Invoke].
  set (lines := SelectIndirectSetup.fast_send rc (Abi.fast_args args)) in *.
  set (guard := SelectFastWindow.prefix rc (eb_label eb) idx p sig) in *.
  assert (Nonempty : (0 < List.length lines)%nat).
  { unfold lines,SelectIndirectSetup.fast_send.
    unfold EmitInst.entry_call. rewrite !length_app. cbn [List.length]. lia. }
  destruct (SelectDynamicWindow.slow_window os md x invoke result (eb_label eb) idx args d Built Unique X Slow Free Placed)
    as (Generic & Setup & TailAt & Bound & End & Open).
  set (dst := (start os x + List.length invoke + List.length result + 2)%nat) in *.
  set (ret := S (dst + List.length (SelectGenericSetup.setup rc args))) in *.
  set (tail := SelectDynamicForm.return_lines rc (eb_label eb) idx d) in *.
  fold rc ret tail in End,Bound,Setup,TailAt. rewrite End in Open.
  assert (Exit : SelectAdapterFrame.channel_exit md os (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b))) cs
    (ret + List.length tail)%nat).
  { rewrite <- End. destruct (call_successor os md x ord eb b pre group post off op X List Act B Alloc0 Align Prefix Pick Real) as [Next More].
    left. split; [exact Next|]. intros store mem ticks. apply More; [reflexivity|]. cbn. now rewrite Rest. }
  refine (PacketPrefix.fast_prefix w md os a ge route c priv s before
    (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) u (lowered x) rc aux p n base sig tag entry dst (start os x) (eb_label eb) idx
    _ Valid Plain Reads Env Honest Ready Anchor Path State Back Roots Steps eq_refl eq_refl eq_refl eq_refl
    (fun z => proj2 (proj2 (proj2 Control)) z None) _ Only Plan Ctx Body Aux Slot LiveState
    _ Pair Header Link Pin Row _ Guard _ Machine _).
  { intros; discriminate. }
  { symmetry. apply skip_declarations. exact Skip. }
  { intros _. split; [now split|]. split; [exact Generic|]. apply Open. unfold ret. lia. }
  { fold guard. intros. apply Inside. lia. }
  rewrite Miss. intros v Reached At Back' Live Cells AnchorV Word.
  set (saved := mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b))).
  assert (Finished : SelectLocalState.done_at saved).
  { apply orb_true_iff in Eligible as [NoneHere|Done].
    - unfold no_local_objects in NoneHere. destruct (local_objects (fn x)) eqn:No; [|discriminate].
      exact (SelectCallRoots.empty_done saved No (NoLocals eq_refl) Older).
    - apply andb_true_iff in Done as [_ Done]. split; [exact NoLocals|].
      unfold done_call in Done. rewrite Tail in Done.
      change (match SelectLocalPrefix.declarations rest with [] => true | _ => false end = true) in Done.
      change (SelectLocalPrefix.declarations rest = []). now destruct (SelectLocalPrefix.declarations rest). }
  assert (SavedLocal : saved_locals md priv saved cs).
  { split; [now apply SelectRest.complete|].
    intro Has. destruct (Cells Has) as (Kind & Outer & _). split; [|exact Kind].
      destruct Outer as [SameFn|N]; [|now right]. destruct LimitLocals as [No|Equal]; [exfalso; apply Has; now rewrite <- SameFn in No|left; rewrite Equal; exact SameFn]. }
  pose proof (fun _ : local_objects (fn x) <> [] => conj Cells Finished) as Alive.
  unfold dynamic_packet in Input. rewrite !andb_true_iff,Nat.leb_le,Z.leb_le in Input.
  destruct Input as [[Len Input] SpaceOut]. fold outgoing in SpaceOut.
  assert (Fits : 0 <= outgoing <= stack_slack - 16).
  { split; [exact (proj1 (proj2 (proj2 (proj2 (SelectMixedWire.wire_layout _)))))|lia]. }
  assert (KindsIn : SelectIndirectWords.supported args /\ forallb (mixed_argument x) args = true).
  { unfold SelectIndirectWords.supported. rewrite Forall_forall,forallb_forall. rewrite forallb_forall in Input.
    split; intros [k z] MemberZ; specialize (Input _ MemberZ); destruct k; try discriminate; simpl; auto. }
  destruct KindsIn as [Supported Mixed].
  destruct (RootCallRow.packet_at_call w md os a x c priv s last locals cs b [] call rest m fuel v args X (BufferedLet.typed _ _ _ _ _ _ Program Sender AtCall) At Mixed
    ltac:(intros z InZ; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  destruct (SelectAuxSlot.aux_slot_ok _ _ _ _ _ Aux (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as [Safe _].
  pose proof (SelectIndirectRun.saved_packet _ _ _ _ _ _ _ _ Supported Given) as Buffered.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as ValuesIn.
  destruct Facts as [(sz & params & out & Obj' & _ & Strong & Ok & Mode)|(t & bytes & ws & res & pl & Obj & Lower & Spec)].
  { destruct (OnlyWords _ _ _ Obj') as [_ OnlyHeader].
    destruct Mode as [(Few & FitsSize & Room)|(pl & ctx & im & Lower & Alloc & Empty & Var & Enough & Sep & Types & Ret & Room & Image)].
    2: { pose proof (BodyWords Var Enough) as BodyLink.
         pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Lower)) as Kind.
         replace (pl_object (entry_plan g pl)) with (pl_object pl) in Kind by
           (unfold entry_plan,share_param_lowers; destruct (shared_flights g); reflexivity).
         rewrite Obj' in Kind. injection Kind as Kind.
         destruct (SelectNamedTarget.target os md a w n g pl ctx sz params out Built Unique Find Ok BodyLink Lower Alloc ltac:(congruence))
           as (i0 & body & Y & Listed & Cell & Permit & ReadBody & InCode).
         destruct (entry_forms md true false i0 g pl ctx Entry (SelectScope.checked_on _ _ _ _ Checks Y eq_refl) (or_introl eq_refl)) as [Ordinary|CheckBody].
         { destruct (entry_spec _ _ _ Ordinary) as (_ & _ & _ & _ & _ & _ & _ & _ & NonVar & _). congruence. }
         destruct (SelectBodyEntry.body_spec _ _ _ CheckBody) as
           (first0 & bs & im' & rs & Blocks & _ & [_ PaidTarget] & _ & Image' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Installed & _).
         assert (Nested : local_objects g <> [] -> SelectRuntime.nested md).
         { intro Has. exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact InBlock|].
           split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. right. right. exists (Tmp q). exact (proj2 Both). }
         eapply settle_by with (before:=rep os md (BufferedInvoke.indexed (how:=how) w md os a ge priv E route)).
         { intros last0 j0 v0 _ [Site0 Inv0]. exists last0. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Site0|]. left. now exists priv. }
         refine (PacketLocalPromoted.invoke (OutsideStep:=E) c w md os a ge route priv s v dst
           (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x) rc d q n base aux args xs zs g first0 bs sz params out
           (eb_label eb) idx (Item i0 g pl ctx Entry) im' body Built Unique Spare PaidTarget
           Program Honest Ready Sender AnchorV Outside Origin Reached AtCall CallReplay (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps))) Trace Back' Live
           At Neg Member Older Plan Ctx Framed Depth SavedLocal Alive Home Q GlobalOk Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small Pin OnlyHeader
           Ok Find Obj' Blocks Types Ret Nested Var Sep Enough Room Y eq_refl eq_refl Listed Image' Lower Alloc Installed Cell Permit ReadBody
           InCode Setup Bound TailAt _ Exit GenericStay (fun t => Stay t (start os (Item i0 g pl ctx Entry)))).
         intros i' I. apply Open. split; [unfold ret in *; lia|exact (proj2 I)]. }
    refine (PacketLocalOnlyShort.only_short (OutsideStep:=E) c w md os a ge route priv s v dst (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x)
      rc (binding_of rc d) q n base aux args xs zs _ g sz params out _
      Built Unique Honest Env Ready AnchorV Reached Back' Live At Plan Ctx Framed Depth Q Checked Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small
      Pin OnlyHeader GenericStay Ok Find Obj' Len Few FitsSize Room Setup Bound _).
    intros j0 I. apply Open. unfold ret. lia. }
  rewrite Obj in Hit. rewrite Hit in Spec.
  destruct (FixedWords _ _ _ _ Obj (proj1 (Z.eqb_neq _ _) Hit)) as (entry0 & j0 & Fast0 & Label0 & Word0).
  assert (Header0 := ex_intro (fun j => label_pc (output_lines os) (".L" ++ name_text n ++ "..generic")%string = Some j /\ ObjectWords.header w base (Some entry0) (address_of a j) t) j0 (conj Label0 Word0)).
  clear Row Miss tag entry. rename t into tag. rename entry0 into entry.
  destruct Spec as (ctx & Alloc & Paid & Ok & Kinds & Result & Fit0 & _).
  set (pop := stack_bytes (stack_words g)) in *.
  assert (CheckInputs : (List.length (fn_params g) <= List.length args)%nat -> SelectDynamicForm.private_inputs md g pl ctx = true) by (destruct Fit0 as [Short|(_ & _ & Inputs)]; [lia|auto]).
  assert (Fit : ((List.length args < List.length (fn_params g))%nat /\ 8 * Z.of_nat (List.length (fn_params g)) < 2147483648) \/ ((List.length (fn_params g) <= 32)%nat /\ pop + 32 + Z.max 0 (SelectRep.depth ctx) <= stack_slack)) by tauto.
  destruct (SelectDynamicEntry.body_target os md _ _ _ _ _ _ _ _ Built Unique Find Ok Obj Lower Alloc Kinds Result)
    as (Types & Ret & NoStack & index' & Y & Listed & TargetLabel & Boundary).
  rename i into srcFile. rename index' into i. rename first into original. rename L into links0. rename A into file0.
  pose (rt := SelectCrossEdge.rt file0).
  set (body := Item i g pl ctx SelectDriver.Entry) in *.
  set (target := impl_symbol tag (name_text n)) in *.
  assert (InCode : (start os body < List.length (output_lines os))%nat).
  { destruct Listed as [suffix File]. unfold head,allocated_head in File. rewrite File.
    cbn [body start index fn lowered context action]. rewrite !length_app. unfold rentry_lines. cbn [app List.length]. lia. }
  assert (NonVar : variadic_func g = false).
  { unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func g); [discriminate|reflexivity]. }
  destruct (entry_spec _ _ _ (checked_entry md true false _ _ _ _ _ (SelectScope.checked_on _ _ _ _ Checks Y eq_refl) (or_introl eq_refl) NonVar)) as (first & bs & im & Blocks & _ & _ & Protocol & _ & Fixed & _ & _ & _ & _ & Image & Saves & TargetOrigin & TargetSlots & Inputs).
  set (image := match direct_image g pl ctx with Some actual => actual | None => im end).
  assert (CheckedImage : (List.length (fn_params g) <= List.length args)%nat ->
    direct_image g pl ctx = Some image /\ direct_check md g pl ctx image = true).
  { intros Enough. pose proof (CheckInputs Enough) as Check.
    unfold SelectDynamicForm.private_inputs in Check.
    destruct ((0 <? SelectHomes.stack_words g) && has_private_entry (entry_plan g pl)) eqn:Loads.
    - unfold image. destruct (direct_image _ _ _); [now split|discriminate].
    - assert (Same : direct_args md g = args_of g /\ shim_regs g Original (shim g pl ctx) = Some Original).
      { destruct (has_private_entry (entry_plan g pl)) eqn:H.
        + rewrite andb_true_r,Z.ltb_ge in Loads. specialize (NoStack Loads). split; [now apply register_args|].
          now rewrite (register_shim _ _ _ _ Fixed NoStack Lower H).
        + split; [|unfold shim; now rewrite H]. unfold direct_args,direct_mode,args_of. rewrite Lower,H.
          f_equal. rewrite <- (map_id (inputs g)) at 2. apply map_ext. intros []; reflexivity. }
      unfold final_image in Image. rewrite (proj2 Same) in Image. change (direct_image g pl ctx = Some im) in Image.
      unfold image. rewrite Image. split; [reflexivity|]. exact (unchanged_inputs md g pl ctx im (proj1 Same) Saves TargetOrigin TargetSlots Inputs). }
  set (inner := fun ys machine' => mkFunctionCall target g ys m machine').
  set (init := fun ys t => SelectHomes.seed rt (inner ys t) image (allocated_placement g pl ctx) (direct_args md g) (bindings g ys)).
  assert (Load : (List.length (fn_params g) <= List.length args)%nat -> forall ys machine',
    SelectCall.packet_at g ys (direct_args md g) machine' -> loaded (lo_place lo g) (bindings g ys) (init ys machine')).
  { intros Enough ys machine' Args. set (env := World machine' m (fun _ => false) (fun _ => CNone)).
    pose proof (Args env eq_refl) as Fields.
    change (loaded (function_placement sy g) (bindings g ys) (init ys machine')).
    unfold function_placement,sy. rewrite Lower,Alloc. destruct (CheckedImage Enough) as [_ Check].
    unfold direct_check in Check. rewrite !andb_true_iff in Check.
    exact (seed_loaded rt (inner ys machine') image _ _ _ env (CallBounds (SelectRep.depth ctx + 24) (RSI :: RAX :: incoming_registers pl))
      eq_refl _ Fields (proj2 (proj2 (proj2 Check)))). }
  enough (Arrive : (List.length (fn_params g) <= List.length args)%nat -> forall ys pre' addr' pd,
    let t := push_address (SelectGenericStack.preload md g pre') addr' in
    let callers := (mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b)),pd)::cs in
    let next := entry_state g (init ys t) first callers m fuel in
    List.length ys = List.length (fn_params g) ->
    lstep ge lo (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) next ->
    FixedSender.backed c t -> SelectRetained.resident w md c next t -> BufferedBase.anchor w md os a how c priv t -> incoming_frame w md os a priv (inner ys t) callers fuel ->
    SelectCall.packet_at g ys (direct_args md g) t -> 8 <= stack (SelectGenericStack.preload md g pre') ->
    limit (call_machine c) - stack_slack <= stack t -> (0 < stack_words g -> stack t + 24 <= stack (call_machine c)) ->
    post0 c next (start os body) (push_address pre' addr')).
  { assert (Reserve : (List.length (fn_params g) <= List.length args)%nat ->
        forall plan r, Abi.lower_function sy g = Some plan -> allocated_context sy g plan = Some r ->
        pop + 32 + Z.max 0 (SelectRep.depth r) <= stack_slack).
      { intros Enough plan r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
        destruct Fit as [Short|[_ Room]]; [lia|exact Room]. }
      refine (PacketLocalMismatch.local_call (OutsideStep:=E) c w md os a ge route priv s v dst (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x)
    rc d q n base aux args xs zs g first bs init (start os body) tag entry bytes ws res (eb_label eb) idx (post0)
    Built Unique Valid Honest Plain Reads Env Ready AnchorV Reached AtCall Back' Live At Neg Member Older Plan Ctx Framed Depth SavedLocal Alive Home
    Q Checked Buffered ValuesIn Slot (slot_range _ _ _ _ Safe) Word Small Pin Header0 GenericStay (fun t => Stay t (start os body)) Fast0 Ok Find Obj (fixed_paid md g pl ctx Lower Alloc Paid) Blocks Types Ret Len _ Reserve Load
    TargetLabel InCode Boundary Setup Bound TailAt Open Exit _).
      + destruct Fit as [Short|[CountG Room]]; [now left|right; split; [exact CountG|lia]].
      + intros Enough ys pre' addr' t next Size Step Change Back'' Roots' Incoming Args PushLow PacketLow PacketTop.
        refine (Arrive Enough ys pre' addr' _ Size Step Back'' Roots' (BufferedBase.carry _ _ _ _ _ _ _ _ _ TestBuffer Sender AnchorV (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Change))) Incoming Args PushLow _ _); fold t; lia. }
  intros Enough ys pre' addr' pd t callers next Size Step Back'' Roots' AnchorT Incoming Args PushLow PacketLow PacketTop.
  assert (Public : site os md body next (start os body)).
  { split; [exact Y|]. split; [reflexivity|]. split; [exact Listed|]. split; [reflexivity|now exists first,bs]. }
  assert (EnterAt : forall act z, let y := Item i g pl ctx act in In y (items md) ->
    before_setup rt (inner ys t) Original z ->
    (act = PrivateEntry \/ (act = Entry /\ z = t /\ (has_private_entry (entry_plan g pl) = true -> stack_words g <= 0))) ->
    rel next (start os y) z).
  { intros act z y MemberY Agree Kind. exists priv. split. 2: { split; [|exact Trace]. eapply extend_run; [exact Actual|]. eapply rt_trans; [exact (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps))|apply rt_step; now apply located_core]. }
    constructor; try assumption.
    - destruct AtCall as (ticks & start & initial & Negative & First & Path'). exists ticks,start,initial.
      split; [exact Negative|]. split; [exact First|eapply append_core; [exact Path'|now apply rt_step]].
    - eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Reads|exact Env|exact PublicFn|exact CallReplay|now apply located_core|apply Identity.persists_same; reflexivity|exact (proj1 CallReplay)|exact (proj1 (proj2 CallReplay))].
    - intros p' L. rewrite (proj1 (proj2 (proj1 Agree))). now apply Back''.
    - eapply BufferedFrame.carry; [exact AnchorT|]. intros p' Hit0. rewrite (proj1 (proj1 Agree)). exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ AnchorT)))))) p' Hit0).
    - intros Bad. discriminate.
    - left. split; [now exists y|].
      set (fr := Semantics.mkFrame g (bindings g ys) (SelectLocalStart.pending g) None (Enter (b_label first) None)).
      unfold next,entry_state. refine (arriving w md os a priv (inner ys t) fr (init ys t) _ _ _ _ _ (Load Enough ys t Args) _ Incoming _).
      * exact (SelectCall.packet_frame_at _ _ _ _ Size Blocks Fixed).
      * destruct (CheckedImage Enough) as [Direct Check]. exists pl,ctx,image. split; [exact Lower|]. split; [exact Alloc|]. split; [exact Direct|now split].
      * exists y. split; [exact MemberY|]. split; [reflexivity|]. unfold y. destruct Kind as [->|[-> [-> Tiny]]]; [exact Agree|].
        split; [reflexivity|]. intros H. right. split; [discriminate|exact (register_shim _ _ _ _ Fixed (NoStack (Tiny H)) Lower H)].
    - pose proof Agree as [(B0 & M0 & _ & BP & _) _]. eapply RootRecovery.register_roots; [exact (BufferedBase.preserve _ _ _ PublicReady)|exact Roots'| |exact B0|exact M0|exact BP].
      intros _ _; right. intros K' ro' _. apply (proj2 (SelectGenericStack.setup_roots rt (inner ys t) z w md K' _ ro' _ Agree)).
    - intro Has. assert (Nested : SelectRuntime.nested md).
      { exists (fn x),b,g,(binding_of rc d),args. split; [exact Member|]. split; [exact InBlock|].
        split; [exact (Steps.find_direct_in _ _ _ Find)|]. split; [exact Has|]. right. right. exists (Tmp q). exact (proj2 Both). }
      split; [intros _; exact (fixed_nested md g pl ctx Lower Alloc Paid Has Nested)|].
      split; [now right|discriminate].
    - apply SelectReserved.extend. exact Spare. }
  destruct ((0 <? stack_words g) && direct_mode md g) eqn:Loads.
  2: { left. split; [reflexivity|]. split; [now exists body|]. left. assert (Eq : push_address pre' addr' = t) by (unfold t,SelectGenericStack.preload; now rewrite Loads).
       rewrite Eq. apply (EnterAt Entry t Y); [repeat split; reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|].
       intro H. unfold direct_mode in Loads. now rewrite Lower,H,andb_true_r,Z.ltb_ge in Loads. }
  right. split; [exact On|]. split; [reflexivity|]. apply andb_true_iff in Loads as [Positive Mode]. apply Z.ltb_lt in Positive. specialize (PacketTop Positive).
  assert (Private : has_private_entry (entry_plan g pl) = true) by (unfold direct_mode in Mode; now rewrite Lower in Mode).
  destruct (item_facts _ _ Y) as (Index & Simple & _). cbn [body index fn] in Index,Simple.
  set (y := Item i g pl ctx PrivateEntry).
  assert (MemberY : In y (items md)).
  { apply item_origin. exists i,g,pl,ctx. repeat split; try assumption. right. apply in_or_app. left. rewrite Private. now left. }
  pose proof (SelectGenericStack.preload_fields md g pre') as (B0 & M0 & Other).
  assert (SP : stack (SelectGenericStack.preload md g pre') = stack pre') by (apply Other; discriminate).
  rewrite SP in PushLow. exists i,g,pl,ctx. split; [exact Public|]. split; [discriminate|]. split; [exact Fixed|].
  split; [exact Private|]. split; [exact Positive|]. split.
  { exact Types. }
  split.
  - intros off' Offset. assert (Equal : stack (push_address pre' addr') = stack t).
    { unfold t. rewrite !SelectStack.pushed_stack; lia. }
    assert (Map : FixedSender.backed c (push_address pre' addr')).
    { intros p' L. change (mapped pre' p' = mapped (call_machine c) p'). rewrite <- M0. exact (Back'' p' L). }
    split; [lia|]. eapply BufferedScan.stack_word; [exact PublicReady|exact Map|lia|lia].
  - split; [split; [exact MemberY|]; split; [reflexivity|]; split; [exact Listed|]; split; [reflexivity|now exists first,bs]|].
    apply (EnterAt PrivateEntry _ MemberY); [exact (SelectGenericStack.shim_setup rt md g pre' addr' target ys m PushLow Positive Mode)|now left].
Qed.
End Run.
