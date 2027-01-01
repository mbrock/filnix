(** A matching tag can send a call to a function in the same file. The caller preserves its history whether
    execution reaches the public entry or continues into the private shim. *)

From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectStack SelectCall
  SelectRuntime SelectInv SelectRetained SelectInvoke SelectMoves SelectResult SelectPacket
  SelectFragment SelectImport SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews Text
  SelectAuxSlot SelectFastCall SelectTrack SelectLayout SelectCopy SelectLiveness SelectFamilies
  SelectWindows LocatedTyped EmitInst SelectDirect SelectReservation Amd64AuditInterface Amd64AuditOperand
  Amd64AuditWorld Amd64Survives SelectRep SelectEntry SelectInstall SelectHomes SelectWire SelectDriver.
From Backend Require SelectSuspended BufferedOrigin SelectRun DirectManifest NextChoice JointFamilies
  JointInvariant LibraryOffer SelectDynamicForm SelectIndirectWords SelectFastPrefix SelectFastWindow
  SelectIndirectSetup SelectMixedWire SelectRoutes Sites SelectFastForm SelectMemoryALU SelectTyped
  PointerLocal SelectScope SelectLocalStart LocatedCuts SelectLocalPrefix SelectDirectPacket
  SelectFastTarget SelectFastStep SelectFunctionGet SelectDynamicEntry SelectGenericStack SelectGenericRead
  JointItems AdapterRows.
From Backend Require PacketLocalCases PacketLocalInvoke PacketPrefix BufferedBase BufferedInvoke FixedSender BufferedEntryFunction BufferedLet BufferedSaved BufferedFrame RootCallRow PacketShim BufferedScan RootRecovery PacketRoot SelectContext BufferEntry Ledger SelectReserved.
From Backend Require Import OpenLocated OpenReplay.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context (how:BufferedOrigin.binding).
Let pol := policy_of (JointInvariant.mode (extra:=extra) ptr raw locate units relocate V providers root first Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := LinkedIR.E_link_roots extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Let sy := Abi.module_symbols md.
Theorem run : PacketLocalCases.residual (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D how true.
Proof.
  unfold PacketLocalCases.residual. intros os a route
    c priv x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel s u
    Listing Policy Called Laws Built Unique X List Act At Dec On Track Ready Control State Machine
    n base g Pair Value Pin GlobalOk Own Found Find Facts Hit.
  fold files A ge md w L E ptr pol in Listing,Policy,Called,Laws,Built,X,On,Track,State,Value,Pin,GlobalOk,Found,Find,Facts |- *.
  set (before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel) in *.
  destruct Track as [Inv [Actual Trace]].
  pose proof Gates as (All & _ & _ & _ & _ & _ & _ & ((Pass & _) & _ & _ & _ & Need) & _).
  destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x On)))) as (T & _ & [Coherent EnvT] & LowT & LoadT & FullT).
  pose proof (proj1 (FullT i os x On)) as TestSite. pose proof TestSite as Ok.
  unfold Sites.full,Sites.check,Sites.site_ok in Ok. do 5 apply andb_true_iff in Ok as [Ok _].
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
  assert (Good : function_check_res ge (mkPtr base (Fn n)) = Some ok).
  { unfold function_check_res. cbn [ptr_cap]. rewrite GlobalOk. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
  destruct (Sites.covered raw V providers locate marks T _ i os x Coherent (EnvT i) TestSite base _ Good)
    as [(name & EqN & InNames & _ & _ & _)|[Bad _]]; [|discriminate]. injection EqN as <-.
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & Channel). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [Eligible Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual|] eqn:Signature; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  pose proof TestSite as Rows. unfold Sites.full,Sites.check,Sites.site_ok in Rows.
  do 2 apply andb_true_iff in Rows as [Rows _]. apply andb_true_iff in Rows as [_ Rows].
  rewrite Act,Dec in Rows. cbv zeta in Rows. rewrite Signature in Rows. apply andb_true_iff in Rows as [_ Rows].
  apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  destruct (PointerLocal.resolve raw locate V providers marks T ptr i os x _ args sig n base g D (All i)
    (conj Built (conj X (conj On TestSite))) LoadT Rows ltac:(rewrite <- LowT; exact Pin) Own Found)
    as (_ & _ & [(tag & bytes & ws & res & pos & Obj & Label & Row & _)|(sz & params & out & dst & Obj & _)]);
    rewrite Obj in Hit; [|discriminate].
  set (entry := address_of (addr A) pos) in *.
  destruct Facts as [(sz & params & out & Other & _)|(tag' & sz & params & out & pl & Other & Lower & Spec)]; [congruence|].
  rewrite Obj in Other. injection Other as <- _ _ _.
  pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built) as Checks.
  assert (Stay : forall v dst, line_at a (word_at v (get_reg S64 RSI v)) = Some dst -> stays route indirect_line v).
  { intros v dst Local. change (SelectRun.leaves (policy_of route) indirect_line v = false).
    refine (eq_trans (f_equal (fun policy => SelectRun.leaves policy indirect_line v) Policy) _).
    apply (AdapterRows.local_body files locate relocate i v dst).
    change (line_at (addr A) (word_at v (get_reg S64 RSI v)) = Some dst). rewrite Listing. exact Local. }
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
  set (tail := ins0 "jmp" [sym done] :: middle ++ [label done]) in *.
  assert (Split : emitted x = invoke ++ result ++ tail).
  { unfold invoke,result,tail. rewrite Code. now rewrite <- !app_assoc. }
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
  destruct (SelectFastWindow.resume_points os md x invoke result tail Code Single) as [Return Returns].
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
  destruct (call_window os md x ord eb b pre group post off op d invoke tail last locals cs outgoing Built X List Act B Alloc0 Align Prefix Pick Real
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
  refine (PacketPrefix.fast_prefix w md os a ge route c priv s before
    (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) u (lowered x) rc aux p n base sig tag entry 0%nat (start os x) (eb_label eb) idx
    _ Valid Plain Reads Env Honest Ready Anchor Path State Back Roots Steps eq_refl eq_refl eq_refl eq_refl
    (fun z => proj2 (proj2 (proj2 Control)) z None) _ Only Plan Ctx Body Aux Slot LiveState
    _ Pair Header Link Pin (or_introl Row) _ Guard _ Machine _).
  { intros; discriminate. }
  { symmetry. apply skip_declarations. exact Skip. }
  { intro Diff. exact (False_rect _ (Diff (proj1 (Z.eqb_eq _ _) Hit))). }
  { fold guard. intros. apply Inside. lia. }
  rewrite Hit. intros v Reached At Back' Live Cells AnchorV Word.
  set (saved := mkLFrame (fn x) last locals None (Exec (b_label b) rest (b_jump b))).
  assert (SavedLocal : saved_locals md priv saved cs).
  { split.
    - apply orb_true_iff in Eligible as [NoneHere|Done].
      + unfold no_local_objects in NoneHere. destruct (local_objects (fn x)) eqn:No; [|discriminate].
        exact (SelectCallRoots.empty_done saved No (NoLocals eq_refl) Older).
      + apply andb_true_iff in Done as [_ Done]. split; [exact NoLocals|].
        unfold done_call in Done. rewrite Tail in Done.
        change (match SelectLocalPrefix.declarations rest with [] => true | _ => false end = true) in Done.
        change (SelectLocalPrefix.declarations rest = []). now destruct (SelectLocalPrefix.declarations rest).
    - intro Has. destruct (Cells Has) as (Kind & Outer & _). split; [|exact Kind].
      destruct Outer as [SameFn|N]; [|now right]. destruct LimitLocals as [No|Equal]; [exfalso; apply Has; now rewrite <- SameFn in No|left; rewrite Equal; exact SameFn]. }
  pose proof (fun _ : local_objects (fn x) <> [] => conj Cells (proj1 SavedLocal)) as Alive.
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
  set (pop := stack_bytes (stack_words g)).
  assert (Common : exists ctx, allocated_context (Abi.module_symbols md) g pl = Some ctx /\ fixed_target g ctx = true /\
    SelectFunctionGet.function_ok md n = true /\
    SelectDynamicForm.generic_inputs g = true /\
    (match fn_ret g with RVoid | RClass (W | Syntax.L | P | Double) => true | _ => false end) = true /\
    ((List.length (fn_params g) <= List.length args)%nat -> SelectDynamicForm.private_inputs md g pl ctx = true) /\
    (if tag =? sig then fn_name g = n /\ List.length (fn_params g) = List.length args /\
      SelectResult.compatible_result (fn_ret g) (type_of rc d) /\
      pop = outgoing /\ (outgoing = 0 \/ outgoing + 16 + Z.max 0 (depth ctx) <= stack_slack) /\
      exists ys, indirect_call_conv g (binding_of rc d) args xs = Some (Converted ys None) /\
        Semantics.same_words (map fst (fn_params g)) (map SelectPacket.arg_class args) = true /\
        SelectGenericRead.adapted (fun lw cap => forall K ro,
          SelectRetained.active_demands w md c (at_inst (fn x) last locals cs (b_label b) (call::rest) (b_jump b) m fuel) v K ro ->
          SelectRuntime.home_lower w K m ro v lw cap) (fn_params g) ys zs
     else ((List.length args < List.length (fn_params g))%nat /\ 8 * Z.of_nat (List.length (fn_params g)) < 2147483648) \/
          ((List.length (fn_params g) <= 32)%nat /\ pop + 32 + Z.max 0 (depth ctx) <= stack_slack))).
  { rewrite Hit in Spec |- *.
    replace (Abi.result_ret (binding_of rc d)) with (type_of rc d) in Spec by (destruct d as [[[z|]|z]|p' z|]; reflexivity).
    destruct Spec as [Test Fit].
    destruct (SelectFastForm.callee_spec same_words os md ge _ _ _ _ (proj1 Env) Built Unique Test)
      as (g' & pl' & ctx & index' & _ & Name & Find' & _ & _ & Empty & Lower' & Alloc & Params & Ret & _).
    rewrite Found in Find'. injection Find' as <-. rewrite Lower in Lower'. injection Lower' as <-.
    exists ctx. split; [exact Alloc|]. split; [exact Empty|]. split; [exact (proj1 (proj1 (andb_true_iff _ _) Test))|].
    assert (Enough : List.length (fn_params g) = List.length args).
    { pose proof (Forall2_length (SelectIndirectWords.kinds _ _ Params)) as Size. now rewrite !length_map in Size. }
    assert (Allowed : In (fn_ret g) [RVoid; RClass W; RClass Syntax.L; RClass P; RClass Syntax.Single; RClass Double]).
    { clear -Ret Home. destruct Ret as [->|[[-> _]|[-> _]]]; try solve [cbn; auto 8].
      destruct d as [[[z|]|z]|[|] z|]; try contradiction; cbn [type_of lane_class SelectResult.result_type SelectCall.destination_type]; try destruct (temp_is_w rc z); cbn; auto 8. }
    assert (Compatible : SelectImport.compatible_result (fn_ret g) (Abi.result_ret (binding_of rc d))).
    { replace (Abi.result_ret (binding_of rc d)) with (type_of rc d).
      - exact Ret.
      - destruct d as [[[z|]|z]|p' z|]; reflexivity. }
    destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ g (binding_of rc d) Given Supported Allowed Compatible Params)
      as (ys & Conv & Sent).
    assert (Same : pop = outgoing) by exact (proj1 (SelectIndirectWords.matching_layout _ _ Params)).
    split.
    - unfold SelectDynamicForm.generic_inputs. clear -Sent. generalize dependent (fn_params g). intros ps Adapt. induction Adapt; cbn; auto.
      destruct H as [<-|[<-|[<-|[]]]]; exact IHAdapt.
    - split.
      + destruct Ret as [->|[[-> _]|[-> _]]]; try reflexivity.
        destruct d as [[[z|]|z]|[|] z|]; try contradiction; cbn [type_of lane_class SelectResult.result_type SelectCall.destination_type]; try destruct (temp_is_w rc z); reflexivity.
      + assert (More : SelectDynamicForm.private_inputs md g pl ctx = true /\
          (outgoing = 0 \/ outgoing + 16 + Z.max 0 (depth ctx) <= stack_slack)).
        { destruct Fit as [Short|(ctx' & Alloc' & Room & Check)].
          - pose proof (SelectDirectPacket.short_packet _ Short) as Zero. fold outgoing in Zero.
            split; [|now left]. unfold SelectDynamicForm.private_inputs.
            assert (Few : stack_words g <= 0).
            { unfold pop,stack_bytes,sixteen in Same. destruct (Z_le_gt_dec (stack_words g) 0); [assumption|].
              assert (1 <= (stack_words g+1)/2) by (apply Z.div_le_lower_bound; lia). lia. }
            now rewrite (proj2 (Z.ltb_ge _ _) Few).
          - rewrite Alloc in Alloc'. injection Alloc' as <-. split; [exact Check|now right]. }
        split; [intros; exact (proj1 More)|]. refine (conj Name (conj Enough (conj Ret (conj Same (conj (proj2 More) _))))).
        exists ys. now repeat split. }
  destruct Common as (ctx & Alloc & Paid & Ok & Kinds & Result & CheckInputs & Fit).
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
    exact (seed_loaded rt (inner ys machine') image _ _ _ env (CallBounds (depth ctx + 24) (RSI :: RAX :: incoming_registers pl))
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
  { rewrite Hit in Fit. destruct Fit as (Name & Enough & ReturnType & Same & Room & ys & Conv & Match & Sent).
      assert (FitsArgs : (List.length (fn_params g) <= List.length args)%nat) by now rewrite Enough.
      refine (PacketLocalInvoke.invoke (OutsideStep:=E) w md os a ge route c priv s v
        (start os x + List.length guard)%nat (fn x) last locals (b_label b) rest (b_jump b) cs m fuel (lowered x) rc d q n base aux args xs ys zs
        g first bs (init ys) (start os body) target (post0) Valid Honest Plain Reads Env Ready AnchorV AtCall Back' Live At Neg
        Member Older Plan Ctx Framed Depth SavedLocal Alive Home Given Fits Q Checked Slot (slot_range _ _ _ _ Safe) Word Small Link _ Found ReturnType
        Conv Match Sent Blocks Fixed (fixed_paid md g pl ctx Lower Alloc Paid) _ (Load FitsArgs ys) TargetLabel Boundary Suffix Window (fun mem t => ex_intro _ x (Site mem t)) Invoke
        _ Reached (fun v => Stay v _) _).
      + intros machine' Hist. destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (base' & generic & Pin' & _ & _ & Read').
        change (function_lower w n = Some base') in Pin'. rewrite Pin in Pin'. injection Pin' as <-. split; [exact (proj1 (Read' _ _ Hist))|].
        exact (proj2 (proj2 (SelectFastTarget.fast_target os a w ge n base tag entry i g pl ctx machine' m Honest Hist Pin GlobalOk Found Name Row Listed TargetLabel))).
      + intros plan r L A. unfold sy in L,A. rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
        fold outgoing. destruct Room as [Zero|Space].
        * destruct (item_facts _ _ Y) as (Index & Simple & _). cbn [body index fn] in Index,Simple. apply nth_error_In in Index.
        assert (SpaceAt : forall h spec, In (IFunc h) md -> function_interface (Abi.module_symbols md) h = Some spec -> Amd64AuditWorld.stack_depth (bounds spec) <= limit (call_machine c)).
        { destruct (BufferedBase.cases _ _ _ PublicReady) as [G|(h & _ & site & words0 & (_ & _ & _ & _ & _ & Link0 & _) & _)].
          - destruct (PacketRoot.Generic.initial_call _ _ _ G) as (_ & _ & _ & _ & _ & _ & _ & Space & _). exact Space.
          - exact (SelectContext.depths _ _ _ _ Link0). }
        pose proof (SpaceAt g (from_plan pl (rc_cx ctx)) Index ltac:(unfold function_interface,selected_emitter; now rewrite Lower,Protocol,Alloc)) as Space.
          change (depth ctx + 8 + 16 <= limit (call_machine c)) in Space. lia.
        * pose proof (proj1 (BufferedBase.limits _ _ _ PublicReady)). lia.
      + intros j J. fold guard lines in J. apply Inside. lia.
      + intros pre' addr' t next Step Back'' Roots' Change Incoming Args PushLow PacketLow PacketTop.
        refine (Arrive FitsArgs ys pre' addr' _ _ Step Back'' Roots' (BufferedBase.carry _ _ _ _ _ _ _ _ _ TestBuffer Sender AnchorV (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Change))) Incoming Args PushLow ltac:(fold t; lia) _).
        * clear -Sent. induction Sent; cbn; congruence.
        * intros Positive. assert (1 <= (stack_words g+1)/2) by (apply Z.div_le_lower_bound; lia).
          fold t. fold outgoing in PacketTop. unfold pop,stack_bytes,sixteen in Same. lia. }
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
