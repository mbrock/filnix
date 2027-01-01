(** A variadic caller can reach another file or a library through the
    same named call. We recover the arguments once and use the linker's
    decision to follow the emitted call or its [[thunk]]. *)
From Backend Require AdapterThunk ColdLinked JointPacketReceipt JointReceipt JointStaying JointCallProof.
From Backend Require LibraryMixed SelectCopy SelectImportSegment.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Abi Amd64AuditInterface Amd64AuditWorld SelectPacket SelectImportPacket
  ImageViews ImageRedirectCall ImageRedirectSetup ImageRoutes ImageBinding.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SelectTyped SelectRuntime SelectScope SelectFileExit SelectCall SelectPollPath SelectLibrarySpan
  SelectImport SelectOutsideForm SelectStubGetter SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge
  FunctionImage ImagePolicy ImageLibraryLines ImageSelection LinkedIR SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
From Backend Require SelectCrossProtect LinkedRows InitialCaps Marked FileCuts.
From Backend Require Lift ReturnCut BufferEntry SelectLibrary NextChoice NextBranch BufferedOrigin DirectManifest.
From Backend Require AdapterSplit AdapterCases AdapterExit RootCallRow RootReturn RootSaved RootCarry PacketRoot
  Joint JointFamilies JointInvariant LiveRows SelectLocalState SelectFragment SelectRetained SelectMixed LibraryOffer.
From Backend Require SendCut PortableChildren JointGetter AdapterSend BufferedSend AdapterPacket AdapterTarget.
From Backend Require SplitSetup AdapterRedirect AdapterCompiled.
From Backend Require RootLocalReturn SelectForwardKeep Redirect PacketChoice.
From Backend Require ChosenCall ColdCarry ColdRequest JointPolicy PushPlan.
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
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Definition getter evidence := forall p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  JointInvariant.request (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first i D BufferedOrigin.ordinary c p line u accept ->
  SelectRun.request (policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first evidence Linker Services i D BufferedOrigin.ordinary)) c p line u accept.
Variable original : @SendCut.evidence count.
Hypothesis OrdinaryExit : SendCut.ordinary (extra:=extra) raw V providers original.
Hypothesis OriginalGetter : getter original.
Hypothesis Gates : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Return : JointFamilies.PReturn (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis Offer : JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Runtime : JointFamilies.Generic (extra:=extra) raw locate units relocate V providers library marks root first Linker Services (JointFamilies.ptr arms).
Hypothesis Redirects : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks.
Hypothesis DirectReturn : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
Hypothesis Thunks : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library marks root first Linker Services (JointFamilies.ptr arms).
Let linked := LinkedIR.E_link_roots extra L.
Let packet := AdapterTarget.choice (extra:=extra) raw locate units relocate V providers library marks i D c.
Let named := AdapterSplit.named (extra:=extra) raw locate units relocate V providers library marks i D c.

Lemma project effect (Erase : LinkedIR.includes effect linked) l :
  open_reached effect md ge c l -> open_reached linked md ge c l.
Proof.
  intros (fuel & initial & first0 & Neg & Start & Steps). exists fuel,initial,first0.
  split; [exact Neg|]. split; [exact Start|]. clear Start. induction Steps.
  - apply rt_step. destruct H; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Erase; eassumption|eassumption..].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Definition thunk x := Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk /\
  (exists n sig d args, ImageRedirect.request x = Some (n,sig,d,args) /\ provider n = None) /\
  AdapterThunk.reply (extra:=extra) raw locate units relocate V providers i D c library marks x.

Definition compiled x := Joint.choose_route raw units V providers locate relocate library marks i x = Joint.compiled.

(** The linker chooses whether the caller enters a thunk or calls the
    helper directly. Only the selected library route owes a framed reply. *)
Definition replies x :=
  let route := Joint.choose_route raw units V providers locate relocate library marks i x in
  let reply := AdapterThunk.reply_for (extra:=extra) raw locate units relocate V providers i D c library marks in
  (route = Joint.thunk -> reply Joint.thunk x) /\ (route = Joint.redirect -> reply Joint.redirect x).

Section Selected.
Context {loader : option ColdRequest.snapshot}.
Variable chosen : bool.
Variable evidence : @SendCut.evidence count.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Let source_policy reason := ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers root first reason i D.
Let ask := JointPolicy.request (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary.
Hypothesis Promote : forall call pc line u accept, ask (source_policy evidence) call pc line u accept -> ask route call pc line u accept.
Variable reason : @SendCut.evidence count.
Hypothesis Give : JointGetter.offers_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate root first chosen reason.
Hypothesis SendGetter : forall p n u accept, let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  ask (source_policy reason) c p line u accept -> ask route c p line u accept.
Hypothesis NamedGates : SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V providers locate units relocate library provide marks root first.

Theorem row_by effect (Erase : LinkedIR.includes effect linked)
    (Leaf : LinkedIR.includes (ColdLinked.framed extra L) effect)
    (ChosenPath : chosen = true -> effect = ColdLinked.framed extra L)
    (RedirectStep : JointFamilies.Redirect (extra:=extra) raw locate units relocate V providers library marks)
    (ThunkStep : JointFamilies.Thunk (extra:=extra) raw locate units relocate V providers library marks root first Linker Services (JointFamilies.ptr arms))
    (Exit : SendCut.ordinary_by raw V providers effect evidence)
    (FastReturn : JointReceipt.report_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first effect)
    (Report : JointFamilies.packet_return_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first effect) :
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary route Linker (Services i)) ->
    AdapterSplit.with_effect raw V providers i D c os a mode effect
      (fun x => named os x /\ (packet x \/ effect = linked \/ replies x)).
Proof.
  intros Entry Test os a mode Built Listing Policy x l pc u base (X & Fn & List & Match) Cut Machine AtStart Now Actual Account
    [(Passed & NoResume & Grant & Choice) Allowed].
  fold provider files A md ge w in X,Fn,List,Match,Cut,Machine,AtStart,Now,Actual,Account,Passed,NoResume.
  pose proof (conj Now (conj Actual Account)) as Inv.
  pose proof NamedGates as (All & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & Load & _).
  assert (PublicAdapter : BufferedOrigin.fixed_buffer c = false) by (unfold BufferedOrigin.fixed_buffer; now rewrite Test,andb_false_r).
  destruct (PortableChildren.ordinary_with raw locate units relocate V providers library provide marks root first NamedGates i D c PublicAdapter)
    as [DirectChild PacketChild].
  pose proof Entry as (_ & _ & _ & Honest & _).
  pose proof (All i) as Good. fold provider files A in Good.
  destruct Good as (Valid & [Ordinary ReadsOk] & (_ & _ & _ & Unique) & Environment).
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
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Facts Anchor) as RootSetup.
  pose proof (RootSaved.ready _ _ _ _ RootSetup) as Ready.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)) as Public.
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
    (RootReturn.typed _ _ _ _ _ Program Ready AtCall) State2 Input (incl_refl _) (fun K ro Active => Active))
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
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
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
  pose proof (LiveRows.caller (extra:=extra) raw locate units relocate V providers library provide marks i D c atcall site0 xs u Pass Program Public
    AtCall (project _ Erase _ Reached) Waiting Alive Bank eq_refl (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)) as Caller.
  assert (Sent : find_fn ge name = None -> external_target ge name = true -> is_free_name name = false ->
    ChosenCall.sent extra chosen raw V providers i BufferedOrigin.ordinary c site0 xs (lc_mem atcall)).
  { intros Find Global Free On. exists atcall. split.
    - apply ColdCarry.ordinary. now rewrite (ChosenPath On) in Reached.
    - split; [left; exact (conj eq_refl (conj eq_refl (conj Find (conj Global Free))))|].
      exact (conj (proj1 (proj2 (proj2 Caller))) eq_refl). }
  assert (Outside : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. apply negb_true_iff in Kind. exact (conj Direct (conj Alias (conj Get (conj Data Kind)))). }
  set (rel := AdapterCases.either effect w md os a ge mode c).
  apply (AdapterExit.provider mode effect w ge).
  assert (Mixed : SelectMixed.mixed rc s u (view (lo_place lo (fn x)) st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c
      (SelectCopy.at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel) u K ro ->
      SelectRuntime.home_lower w K m ro u lw cap) args xs zs).
  { eapply transfer_mixed; [exact Given|]. intros lw cap H K ro Active. apply H.
    intros n ptr Class Need Free Read z Slot0. destruct (Keep n Need Class Free z Slot0) as [Prev Same].
    exact (Active n ptr Class Prev Free Read z Slot0). }
  assert (Combine : forall P Q R : Prop, P \/ Q -> P \/ R -> P \/ Q /\ R) by (clear; tauto).
  pose proof (Combine _ _ _ Allowed Choice) as Routes. clear Choice Allowed Combine.
  destruct Routes as [Choice|[Allowed (n & z & out & params & Req & Cases)]].
  { clear Grant.
  assert (At : label_pc (code A) target = Some entry) by (rewrite Listing; exact Target).
  destruct (AdapterTarget.resolve (extra:=extra) raw locate units relocate V providers library marks i D c x (b_label b) res name args rest (b_jump b) sig entry
    All Linker (Load i site0 sig) Test Choice Request At ltac:(fold provider files A; rewrite Listing; exact InRange))
    as (imports & binding & obj & dst & Row & Object & Pin & Header & Miss & Ret & Find & Global & Free & Capable & NoOverride & NoBound & Route).
  change (SelectLibrarySpan.capable sig res args = true) in Capable.
  assert (LocalCall : stays_on mode invoke).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
  fold provider files A in Miss. rewrite Listing in Miss,Unique.
  set (B := File md (output_lines os) (rt A) a ge (table A)).
  set (result := AdapterExit.checked effect w ge).
  refine (AdapterPacket.library_segment effect w md os a ge imports c base Test mode
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs binding obj dst
    Honest Unique LocalCall _ _ Inv State Neg Skip Member Older Plan Ctx Linked Depth Local Home Mixed _ Row Outside Find Global Free Ret _
    Object Pin Header Miss Capable Generic Len Here _ _ _ _).
    - intros e send Label Send gpc v Line Size Quiet0 Limit Mem Page Range Floor Aligned Import Next0.
      destruct Route as [[_ Checked]|(r & key & g & _ & _ & _ & _ & _ & Symbol & Away & _)].
      + apply as_tree. rewrite Policy.
        refine (JointGetter.visit_chosen (extra:=extra) (pointer:=JointFamilies.ptr arms) raw units V providers locate relocate effect i D site0 sig e send All Checked
          ltac:(fold provider files A; rewrite Listing; exact Label) ltac:(fold provider files A; rewrite Listing; exact Send)
          root first Linker Services c BufferedOrigin.ordinary result (cuts os md) rel route chosen reason Give B atcall v obj (SendGetter _ name v) Listing Outside Import Pin
          Line Size Quiet0 Limit Mem Page Range Floor _).
        intros y Pair. specialize (Next0 y Pair). apply as_tree in Next0. now rewrite Policy in Next0.
      + refine (AdapterSend.local_getter a mode effect w ge lo c (cuts os md) rel result name obj atcall _ v Honest Pin NoGetter _ Line Quiet0 Mem Page Range Floor Aligned Import Next0).
        unfold stays. rewrite Policy. refine (getter_here files locate i units relocate name g v Linker _ Symbol Away). fold A. rewrite Listing. exact NoGetter.
    - intros e send Label Send pc0 k0 t F thread childD Ask Page Range Floor Next0. apply as_tree. rewrite Policy.
      destruct Route as [[-> Checked]|(r & key & g & -> & -> & Spec & Ext & NoneAt & _ & _ & Grant & _)].
      + refine (BufferedSend.transfer_chosen (extra:=extra) raw units V providers locate relocate i D site0 sig e send root first evidence Linker Services c BufferedOrigin.ordinary result
          (cuts os md) rel chosen route Promote effect Erase Exit library provide marks NamedGates Report Pop B atcall t binding xs F thread childD obj dst PacketChild Listing Entry Checked Label Send
          Caller (Sent Find Global Free) Member (conj Find (conj Global Free)) Honest Ret Pin Header Ask Page Range Floor _).
        intros y Reply. specialize (Next0 y Reply). apply as_tree in Next0. now rewrite Policy in Next0.
      + fold provider files A in Ext. rewrite Listing in Ext.
        refine (BufferedSend.library_call_with (extra:=extra) raw units V providers locate relocate i D site0 send root first Linker Services c BufferedOrigin.ordinary result (cuts os md)
          rel route effect Leaf library provide marks NamedGates Runtime B x atcall t binding xs F thread childD r obj key Listing Entry Grant Spec Ext Caller Member NoneAt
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
  { refine (AdapterThunk.segment_by (extra:=extra) raw locate units relocate V providers i D c library provide marks root first Linker Services route NamedGates Entry os a mode Listing Policy ThunkStep base effect Leaf x _
      s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs entry exit
      Honest Test (conj Route (conj Grant (ex_intro _ sig Request))) Owner Run Caller Outside Inv State Neg Skip Member Older Plan Ctx Linked Depth Local Home Mixed Room
      NoGetter Target Out Setup Fast End Len Here _ _ _ _).
    - destruct Allowed as [Eq|[Reply _]]; [now left|right; exact (Reply Route)].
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
  refine (SplitSetup.setup_with_locals (OutsideStep:=effect) w md os a ge c base Test rel mode (AdapterExit.local effect w ge)
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Now State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. exact Moves.
  - intros p v Resume Range Space Prepared Bound Line Open.
    assert (Label : label_pc (output_lines os) target <> None) by congruence.
    destruct Branch as [[Route Extra]|(Packet & j & pair & Owner & Fast0)].
    + refine (AdapterRedirect.cross (extra:=extra) raw locate units relocate V providers i D c library provide marks root first Linker Services
          route effect Leaf NamedGates RedirectStep Entry (AdapterExit.local effect w ge) os a mode Listing Policy x _ sig base atcall site0 (lowered x) rc s u
          (start os x) v p xs zs d _ Route Grant Request Extra Caller Test Now Reached Account AtCall Again Residents Alive Range Honest State2 ReadyAt
          Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open _ _ _).
      { destruct Allowed as [Eq|[_ Reply]]; [now left|right; exact (Reply Route)]. }
      all: rewrite <- Resume,Len; cbn [site0 site_args].
      * exact Straight.
      * exact Done.
      * intros; apply Next; reflexivity.
    + refine (AdapterCompiled.cross (extra:=extra) raw locate units relocate V providers i D c library provide marks root first Linker Services
          effect Erase evidence Exit chosen route (Promote c) NamedGates DirectChild FastReturn Pop Entry (AdapterExit.local effect w ge) os a mode Listing Policy x sig j pair base atcall site0 (lowered x) rc s u
          (start os x) v p xs zs d _ Request Packet Owner Fast0 Outside Sig Caller Sent Test Now Reached Account AtCall Again Residents Alive Range Honest State2 ReadyAt
          Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open _ _ _).
      all: rewrite <- Resume,Len; cbn [site0 site_args].
      * exact Straight.
      * exact Done.
      * intros; apply Next; reflexivity.
Qed.

End Selected.

Let previous := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first.
Let legacy := PushPlan.actual (extra:=extra) raw V providers.

Corollary row : JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first original Linker Services i D BufferedOrigin.ordinary) ->
    AdapterSplit.row (extra:=extra) raw V providers i D c os a mode (named os).
Proof.
  intros Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book Call.
  exact (row_by (loader:=None) false original (previous original i D) (fun _ _ _ _ _ h => h) legacy Offer OriginalGetter Gates
    linked (fun _ _ _ _ _ _ h => h) (ColdLinked.linked extra L) ltac:(discriminate) Redirects Thunks
    (SendCut.ordinary_return (extra:=extra) raw V providers original OrdinaryExit) DirectReturn Return Entry Test os a mode Built Listing Policy
    x l p u inner Site Cut Reach Start Now Path Book (conj Call (or_intror (or_introl eq_refl)))).
Qed.

Let framed := ColdLinked.framed extra L.
Let actual := SendCut.actual_by raw V providers framed.
Corollary framed_routes :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first actual Linker Services i D BufferedOrigin.ordinary) ->
    AdapterSplit.with_effect raw V providers i D c os a mode framed (fun x => named os x /\ (packet x \/ replies x)).
Proof.
  intros Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book [Call Hit].
  pose proof Gates as (Files & _ & _ & _ & _ & _ & _ & Pass & _).
  assert (Visit : getter actual).
  { intros pc n v accept. exact (SendCut.request_actual (extra:=extra) raw V providers framed (ColdLinked.linked extra L)
      (JointFamilies.ptr arms) locate units relocate root first Linker Services i D BufferedOrigin.ordinary c pc _ v accept). }
  refine (row_by (loader:=None) false actual (previous actual i D) (fun _ _ _ _ _ h => h) legacy Offer Visit Gates
    _ (ColdLinked.linked extra L) (fun _ _ _ _ _ _ h => h) ltac:(discriminate)
    (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks)
    (JointStaying.Thunk (extra:=extra) raw locate units relocate V providers library marks root first Linker Services)
    (SendCut.ordinary_actual raw V providers framed)
    (JointReceipt.framed_direct (extra:=extra) raw locate units relocate V providers root first)
    (JointPacketReceipt.framed_packet (extra:=extra) raw locate units relocate V providers library provide marks root first Files Pass)
    Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book (conj Call _)).
  destruct Hit; [now left|right; now right].
Qed.

Corollary framed_named :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first actual Linker Services i D BufferedOrigin.ordinary) ->
    AdapterSplit.with_effect raw V providers i D c os a mode framed (fun x => named os x /\ (packet x \/ thunk x \/ compiled x)).
Proof.
  intros Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book [Call Hit].
  refine (framed_routes Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book (conj Call _)).
  destruct Hit as [P|[(Route & _ & Reply)|Route]]; [now left| |unfold compiled in Route].
  - right. split; [intros; exact Reply|congruence].
  - right. split; congruence.
Qed.

Corollary framed_cases :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first actual Linker Services i D BufferedOrigin.ordinary) ->
    AdapterSplit.with_effect raw V providers i D c os a mode framed (fun x => named os x /\ (packet x \/ thunk x)).
Proof.
  intros Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book [Call Hit].
  refine (framed_named Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book (conj Call _)).
  destruct Hit; [now left|right; now left].
Qed.

Corollary framed_row :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (SendCut.mode (extra:=extra) raw V providers (JointFamilies.ptr arms) locate units relocate root first actual Linker Services i D BufferedOrigin.ordinary) ->
    AdapterSplit.with_effect raw V providers i D c os a mode framed (fun x => named os x /\ packet x).
Proof.
  intros Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book [Call Hit].
  exact (framed_cases Entry Test os a mode Built Listing Policy x l p u inner Site Cut Reach Start Now Path Book (conj Call (or_introl Hit))).
Qed.
End Image.
End PrivateRoots.
