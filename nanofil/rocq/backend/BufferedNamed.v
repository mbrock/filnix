(** A caller running under an adapter can reach another file or a library through the
    same named call. We recover the arguments once and use the linker's
    decision to follow the emitted call or its [[thunk]]. *)
From Backend Require BufferedBase BufferedSegment BufferedOrigin BufferedThunk BufferedSend
  BufferedPacket BufferedRedirect BufferedCompiled BufferedTarget BufferedSplitSetup BufferedRestart
  BufferedItems BufferedLet CallerCut BufferedBridge LibraryMixed SelectCopy SelectImportSegment Abi
  SelectImportPacket ImageViews SelectRuntime SelectCall SelectOutsideForm SelectStubGetter
  SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge FunctionImage ImageLibraryLines
  LinkedIR SelectLibrary NextChoice DirectManifest RootCallRow Joint JointFamilies JointInvariant
  LiveRows SelectLocalState SelectFragment SelectRetained SelectMixed LibraryOffer JointGetter
  AdapterSend RootLocalReturn SelectForwardKeep Redirect PacketChoice.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SendCut JointPolicy JointReceipt ColdRequest ColdLinked ColdReply PushPlan NativeEntry ChosenCall ColdCarry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Hypothesis Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Let destination := policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)).
Let request getter_source := JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
  (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers root first getter_source i D).
Variable effect : OpenIR.effect.
Hypothesis ChosenPath : chosen = true -> effect = ColdLinked.framed extra L.
Hypothesis Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L).
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) effect.
Hypothesis Exit : SendCut.ordinary_by raw V providers effect evidence.
Hypothesis Promote : forall origin p line u accept, request evidence origin p line u accept ->
  SelectRun.request destination origin p line u accept.
Variable getter_source : @SendCut.evidence count.
Hypothesis Get : forall p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  request getter_source c p line u accept -> SelectRun.request destination c p line u accept.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Return : JointFamilies.packet_return_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first effect.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Offer : JointGetter.offers_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate root first chosen getter_source.
Hypothesis Runtime : JointFamilies.Generic (extra:=extra) raw locate units relocate V providers library marks root first Linker Services (JointFamilies.ptr arms).
Hypothesis Redirects : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.
Hypothesis DirectReturn : JointReceipt.report_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first effect.
Hypothesis Thunks : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library marks root first Linker Services (JointFamilies.ptr arms).
Hypothesis Replies : forall kind, kind = Joint.thunk \/ kind = Joint.redirect -> forall x,
  In x (items md) ->
  Joint.choose_route raw units V providers locate relocate library marks i x = kind ->
  effect = LinkedIR.E_link_roots extra L \/ ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how kind x.
Hypothesis Children : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L root first i D c how ->
  BufferedOrigin.fixed_buffer c = true ->
  JointFamilies.DirectRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how /\
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c how.
Theorem row_with : JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  BufferedOrigin.fixed_buffer c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = destination ->
    BufferedItems.row effect w md os a ge mode how c
      (BufferedRestart.named (extra:=extra) raw locate units relocate V providers library marks i D c how os).
Proof.
  intros Entry Fixed os a mode Built Listing Policy x l pc u base (X & Fn & List & Match) Cut Machine AtStart Now Actual Account
    (Passed & NoResume & Grant & Choice).
  destruct (Children (proj1 Entry) Fixed) as [DirectChild PacketChild].
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [B _]. unfold BufferedOrigin.buffered. now rewrite B,orb_true_r. }
  fold provider files A md ge w in X,Fn,List,Match,Cut,Machine,AtStart,Now,Actual,Account,Passed,NoResume.
  pose proof (conj Now (conj Actual Account)) as Inv.
  pose proof Gates as (All & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & Load & _).
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof (All i) as Good. fold provider files A in Good.
  destruct Good as (Valid & [PlainCode ReadsOk] & (_ & _ & _ & Unique) & Environment).
  rename Passed into Ok. unfold Joint.outside,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate].
  rename tag into sig.
  assert (Request : PacketChoice.packet_request x = Some (name,sig,binding_of (context x) d,args)).
  { unfold PacketChoice.packet_request. now rewrite Act,Dec. }
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  apply andb_true_iff in Ok as [_ Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectLibrarySpan.symbol_for name sig) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  pose proof Now as [Facts _ _ Program Path Replay Back Anchor _ Phase Roots Live Bank].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (SelectFamilies.fresh_cut md os Built y Y). }
  pose proof (BufferedBase.member w md c (conj Test (ex_intro _ how Facts))) as Public.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. exact (False_rect _ (SelectFamilies.fresh_cut md os Built _ Y Resume)). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite Index in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & insn & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst insn.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Public Path Loc) as (AtCall & SameFn & Keep).
  set (atcall := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State2 : active_frame w md os a base s atcall u) by (destruct State; constructor; assumption).
  destruct (RootCallRow.packet_at_call w md os a x c base s st locals cs b [] call rest m fuel u args X
    (BufferedLet.typed _ _ _ _ _ _ Program Facts AtCall) State2 Input (incl_refl _) (fun K ro Active => Active))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in Index.
  assert (SourceAt : b_insts b = (flat_map source pre ++ lead) ++ call::rest).
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  assert (InCall : In call (b_insts b)) by (rewrite SourceAt; apply in_or_app; right; now left).
  unfold invoke in Code. clear invoke. rewrite SelectMixedCaller.invoke_lines,<- app_assoc in Code.
  set (invoke := SelectMixedCaller.invoke rc (Abi.fast_args args) target) in *.
  destruct (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Linked) as (_ & q & Slot & _).
  pose proof (position_lines _ _ _ _ _ List _ _ _ Pos) as Placed.
  rewrite Rest in Real.
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  assert (Span : Abi.call_symbol_signature res args = Some sig /\
    SelectStubGetter.external md (output_lines os) RefStrong name = true /\
    SelectLibrarySpan.check_for os md name sig args rc d = true /\ exists entry,
    label_pc (output_lines os) target = Some entry /\ (entry < List.length (output_lines os))%nat /\
    (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target])) = false).
  { destruct sig as [z|r k].
    - destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
      destruct Check as [[[Safe Eq] Thunk] Generic]. subst actual.
      destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & _ & Setup & _).
      split.
      { unfold Abi.call_symbol_signature. rewrite Sig. cbn in Safe. apply negb_true_iff in Safe. now rewrite Safe. }
      split; [exact Getter|]. split; [exact Generic|]. exists entry. split; [exact Target|]. split; [|exact NoEntry].
      pose proof (proj1 Setup O _ eq_refl) as First. rewrite Nat.add_0_r in First. apply nth_error_Some. congruence.
    - rewrite Built in Check.
      destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Check) as (Symbol & _ & Capable & Generic & Getter & entry & Target & NoEntry).
      split; [exact Symbol|]. split; [exact Getter|]. split; [exact Generic|]. exists entry. split; [exact Target|]. split; [|exact NoEntry].
      destruct (SelectLibrarySpan.checked os md name (SigNever r k) args rc d Capable Generic) as
        (dest & start & send0 & exit & adapter & srcs & _ & _ & _ & Label0 & Setup & _).
      rewrite Target in Label0. injection Label0 as <-.
      pose proof (proj1 Setup O _ eq_refl) as First. rewrite Nat.add_0_r in First. apply nth_error_Some. congruence. }
  destruct Span as (CallSymbol & Getter & Generic & entry & Target & InRange & NoEntry).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & GetName & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  assert (Straight : SelectImportSegment.straight md os (start os x + List.length invoke)%nat
    (release (SelectImportPacket.import_pop args) ++ rfast_result rc Plan.Registers (channels_of d))).
  { split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. lia. }
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  set (site0 := mkCallSite (b_label b) res name args rest (b_jump b)).
  assert (Alive : SelectLocalState.live w md c atcall u).
  { unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *. cbn [lc_frame lf_at SelectLocalState.remaining] in Live.
    rewrite (SelectFragment.skip_declarations _ _ Skip) in Live. exact Live. }
  assert (Waiting : exists K ro, SelectRetained.caller_demands w md c atcall u K ro).
  { destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _). now exists K,ro. }
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Reached.
  assert (LinkedPath : open_reached (LinkedIR.E_link_roots extra L) md ge c atcall).
  { destruct Reached as (fuel0 & initial & first0 & Neg0 & Start0 & Steps). exists fuel0,initial,first0.
    split; [exact Neg0|]. split; [exact Start0|]. clear -Steps Erase. induction Steps.
    - apply rt_step. destruct H; [now apply located_core|].
      eapply located_import; [eassumption|eassumption|eassumption|apply Erase; eassumption|eassumption..].
    - apply rt_refl.
    - eapply rt_trans; eassumption. }
  pose proof (LiveRows.caller (extra:=extra) raw locate units relocate V providers library provide marks i D c atcall site0 xs u Pass Program Public
    AtCall LinkedPath Waiting Alive Bank eq_refl (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)) as Caller.
  assert (BoundCaller : CallerCut.cut (extra:=extra) raw V providers i D how c atcall site0 xs).
  { destruct how as [|ys raw0]; [exact Caller|].
    destruct Facts as [_ (_ & site1 & ys1 & (_ & Nonvar & _) & -> & _)].
    destruct Caller as [(ini & (fr & seed & z & Neg0 & Start0 & Load0 & Eq0) & Path0) Rest0].
    split; [|exact Rest0]. exists ini. split; [|exact Path0]. exists fr,seed,z.
    split; [exact Neg0|]. split; [|now split]. cbn [BufferedOrigin.entry_frame] in Start0 |- *.
    unfold call_frame,packet_frame in *. now rewrite Nonvar in Start0 |- *. }
  clear Caller. rename BoundCaller into Caller.
  assert (Sent : find_fn ge name = None -> external_target ge name = true -> is_free_name name = false ->
    ChosenCall.sent extra chosen raw V providers i how c site0 xs (lc_mem atcall)).
  { intros Find Global Free On. exists atcall. split.
    - rewrite (ChosenPath On) in Reached.
      pose proof (ColdCarry.ordinary extra raw V providers i c atcall Reached) as Run.
      destruct how as [|ys words]; [exact Run|].
      destruct Facts as [_ (_ & site1 & args1 & (_ & Nonvar & _) & -> & _)].
      destruct Run as (ini & (fr & seed & z & Neg0 & Init & Load0 & Eq0) & Walk).
      exists ini. split; [|exact Walk]. exists fr,seed,z. split; [exact Neg0|]. split; [|now split].
      cbn [BufferedOrigin.entry_frame] in Init |- *. unfold call_frame,packet_frame in *. now rewrite Nonvar in Init |- *.
    - split; [left; exact (conj eq_refl (conj eq_refl (conj Find (conj Global Free))))|].
      exact (conj (proj1 (proj2 (proj2 Caller))) eq_refl). }
  assert (Outside : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. apply negb_true_iff in Kind. exact (conj Direct (conj Alias (conj GetName (conj Data Kind)))). }
  set (rel := BufferedBase.either w md os a how effect ge mode c).
  apply (BufferedSegment.provider mode effect w ge).
  assert (Mixed : SelectMixed.mixed rc s u (view (lo_place lo (fn x)) st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c
      (SelectCopy.at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel) u K ro ->
      SelectRuntime.home_lower w K m ro u lw cap) args xs zs).
  { eapply transfer_mixed; [exact Given|]. intros lw cap H K ro Active. apply H.
    intros n ptr Class Need Free Read z Slot0. destruct (Keep n Need Class Free z Slot0) as [Prev Same].
    exact (Active n ptr Class Prev Free Read z Slot0). }
  destruct Choice as [Choice|(n & z & out & params & Req & Cases)].
  { clear Grant.
  assert (At : label_pc (code A) target = Some entry) by (rewrite Listing; exact Target).
  destruct (BufferedTarget.resolve (extra:=extra) raw locate units relocate V providers library marks i D c how x (b_label b) res name args rest (b_jump b) sig entry
    All Linker (Load i site0 sig) Test Choice Request At ltac:(fold provider files A; rewrite Listing; exact InRange))
    as (imports & binding & obj & dst & Row & Object & Pin & Header & Miss & Ret & Find & Global & Free & Capable & NoOverride & NoBound & Route).
  change (SelectLibrarySpan.capable sig res args = true) in Capable.
  assert (LocalCall : stays_on mode invoke).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
  fold provider files A in Miss. rewrite Listing in Miss,Unique.
  set (B := File md (output_lines os) (rt A) a ge (table A)).
  set (result := BufferedBase.checked effect w ge).
  refine (BufferedPacket.library_effect (how:=how) effect w md os a ge imports c base Test mode
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs binding obj dst
    Honest Unique LocalCall _ _ Inv State Neg Skip Member Older Plan Ctx Linked Depth Local Home Mixed _ Row Outside Find Global Free Ret _
    Object Pin Header Miss Capable Generic Len Here _ _ _ _).
    - intros e send Label Send gpc v Line Size Quiet0 Limit Mem Page Range Floor Aligned Import Next0.
      destruct Route as [[_ Checked]|(r & key & g & _ & _ & _ & _ & _ & Symbol & Away & _)].
      + apply as_tree. rewrite Policy.
        refine (JointGetter.visit_chosen (extra:=extra) (pointer:=JointFamilies.ptr arms) raw units V providers locate relocate effect i D site0 sig e send All Checked
          ltac:(fold provider files A; rewrite Listing; exact Label) ltac:(fold provider files A; rewrite Listing; exact Send)
          root first Linker Services c how result (cuts os md) rel route chosen getter_source Offer B atcall v obj (Get _ name v) Listing Outside Import Pin
          Line Size Quiet0 Limit Mem Page Range Floor _).
        intros y Pair. specialize (Next0 y Pair). apply as_tree in Next0. now rewrite Policy in Next0.
      + refine (AdapterSend.local_getter a mode effect w ge lo c (cuts os md) rel result name obj atcall _ v Honest Pin NoGetter _ Line Quiet0 Mem Page Range Floor Aligned Import Next0).
        unfold stays. rewrite Policy. refine (getter_here files locate i units relocate name g v Linker _ Symbol Away). fold A. rewrite Listing. exact NoGetter.
    - intros e send Label Send pc0 k0 t F thread childD Ask Page Range Floor Next0. apply as_tree. rewrite Policy.
      destruct Route as [[-> Checked]|(r & key & g & -> & -> & Spec & Ext & NoneAt & _ & _ & Grant & _)].
      + refine (BufferedSend.transfer_chosen (extra:=extra) raw units V providers locate relocate i D site0 sig e send root first evidence Linker Services c how result
          (cuts os md) rel chosen route Promote effect Erase Exit library provide marks Gates Return Pop B atcall t binding xs F thread childD obj dst PacketChild Listing Entry Checked Label Send
          Caller (Sent Find Global Free) Member (conj Find (conj Global Free)) Honest Ret Pin Header Ask Page Range Floor _).
        intros y Reply. specialize (Next0 y Reply). apply as_tree in Next0. now rewrite Policy in Next0.
      + fold provider files A in Ext. rewrite Listing in Ext.
        refine (BufferedSend.library_call_with (extra:=extra) raw units V providers locate relocate i D site0 send root first Linker Services c how result (cuts os md)
          rel route effect Leaf library provide marks Gates Runtime B x atcall t binding xs F thread childD r obj key Listing Entry Grant Spec Ext Caller Member NoneAt
          (conj Find (conj Global Free)) Honest Pin Header Ask Range Floor _).
        intros y Reply. specialize (Next0 y Reply). apply as_tree in Next0. now rewrite Policy in Next0.
    - exists b. auto.
    - exact CallSymbol.
    - intros; apply Quiet; lia.
    - rewrite Len. exact Straight.
    - rewrite Len; exact Done.
    - rewrite Len. intros; apply Next; reflexivity. }
  pose proof Req as Numeric. rewrite PacketChoice.numeric,Request in Req. destruct sig as [sig|]; [|discriminate].
  injection Req as <- <- <- <-. clear Request. rename Numeric into Request.
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[_ Eq] Thunk] _]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (_ & e & exit & Label & _ & Out & Setup & Fast & End).
  change (label_pc (output_lines os) target = Some e) in Label. rewrite Target in Label. injection Label as <-.
  destruct Cases as [(Route & Owner & Run)|Branch].
  { refine (BufferedThunk.segment_with (extra:=extra) raw locate units relocate V providers i D c how library provide marks root first Linker Services route effect Leaf (Replies _ (or_introl eq_refl)) Gates Entry os a mode Listing Policy Thunks base x X
      s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs entry exit
      Honest Test (conj Route (conj Grant (ex_intro _ sig Request))) Owner Run Caller Outside Inv State Neg Skip Member Older Plan Ctx Linked Depth Local Home Mixed Room
      NoGetter Target Out Setup Fast End Len Here _ _ _ _).
    - intros; apply Quiet; lia.
    - rewrite Len. exact Straight.
    - rewrite Len; exact Done.
    - rewrite Len. intros; apply Next; reflexivity. }
  assert (Residents : SelectRetained.resident w md c atcall u).
  { destruct Roots as (K & ro & arrays & Heap & Homes & Current & Older' & Slots & Lock).
    destruct (SelectForwardKeep.follow_body_member w md ge c _ atcall K ro u Valid Plain Reads Env Public Path Loc Current) as [_ LiveNow].
    exists K,ro,arrays. split; [destruct Heap; constructor; assumption|]. split; [destruct Homes; split; assumption|].
    exact (conj LiveNow (conj Older' (conj Slots Lock))). }
  pose proof (RootLocalReturn.replay_steps md ge c _ atcall Program Public Replay Loc) as Again.
  assert (ReadyAt : frame_ready atcall) by (split; [reflexivity|split; [exact Local|split; [exact Neg|intros; discriminate]]]).
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & Address & FoundPC).
  refine (BufferedSplitSetup.setup_access (OutsideStep:=effect) w md os a ge c base rel mode (BufferedBase.local effect w ge)
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Program (BufferedAccess.prepared _ _ _ _ (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor)) Back
    (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) FoundPC)) State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. exact Moves.
  - intros p v Resume Range Space Prepared Bound Line Open.
    assert (Label : label_pc (output_lines os) target <> None) by congruence.
    destruct Branch as [[Route Extra]|(Packet & j & pair & Owner & Fast0)].
    + refine (BufferedRedirect.cross_with (extra:=extra) raw locate units relocate V providers i D c how library provide marks root first Linker Services route effect Leaf (Replies _ (or_intror eq_refl))
          Gates Redirects Entry (BufferedBase.local effect w ge) os a mode Listing Policy x X sig base atcall site0 (lowered x) rc s u
          (start os x) v p xs zs d _ Route Grant Request Extra Caller Test Now Reached Account AtCall Again Residents Alive Range Honest State2 ReadyAt
          Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open _ _ _).
      all: rewrite <- Resume,Len; cbn [site0 site_args].
      * exact Straight.
      * exact Done.
      * intros; apply Next; reflexivity.
    + refine (BufferedCompiled.cross_with (extra:=extra) raw locate units relocate V providers i D c how library provide marks root first evidence Linker Services effect Erase Exit chosen route Promote
          Gates DirectReturn DirectChild Pop Entry (BufferedBase.local effect w ge) os a mode Listing Policy x sig j pair base atcall site0 (lowered x) rc s u
          (start os x) v p xs zs d _ Request Packet Owner Fast0 Outside Sig Caller Sent Test Now Reached Account AtCall Again Residents Alive Range Honest State2 ReadyAt
          Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open _ _ _).
      all: rewrite <- Resume,Len; cbn [site0 site_args].
      * exact Straight.
      * exact Done.
      * intros; apply Next; reflexivity.
Qed.
End Loaded.
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D.
Definition row Get Gates Return Pop Offer Runtime Redirects DirectReturn Thunks
    (Children : BufferedBridge.children (extra:=extra) raw locate units relocate V providers root first) :=
  @row_with None false route (LinkedIR.E_link_roots extra L) (fun Bad : false = true => ltac:(discriminate Bad)) (fun _ _ _ _ _ _ h => h) (ColdLinked.linked extra L)
    (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) (fun _ _ _ _ _ ask => ask)
    (PushPlan.actual (extra:=extra) raw V providers) Get Gates Return Pop Offer Runtime Redirects DirectReturn Thunks
    (fun _ _ _ _ _ => or_introl eq_refl) (Children i D c how).
End Image.
End PrivateRoots.
