(** A fixed child of a converted variadic call can invoke a compiled
    function in another file. After the return, the child resumes at
    its own stack level with the same chain of suspended callers. *)
From Backend Require RemoteExternal BufferedChildDirect FixedActivation RemoteThunk ConvertedInvoke
  ConvertedScalar BufferedSplitReturn BufferedSplitDelivery FastOffer SelectForwardKeep Ledger.
From Backend Require BufferedAccess BufferedCompiled BufferedSplitSetup BufferedRegister BufferedOrigin
  RemoteReturn RemoteReplay RemoteSnapshot ConvertedChild ConvertedCut ConvertedLive ConvertedDelivery MissEntry
  PacketTransfer PacketRoot FixedSender BufferEntry CallerCut SelectCopy SelectImportSegment Abi
  SelectImportPacket ImageViews SelectRuntime SelectCall SelectOutsideForm SelectStubGetter
  SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge FunctionImage ImageLibraryLines
  LinkedIR SelectLibrary NextChoice DirectManifest RootCallRow Joint JointFamilies JointInvariant SelectLocalState SelectFragment SelectRetained SelectMixed LibraryOffer PacketChoice LiveReturn.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
From Backend Require SendCut OpenIR ColdLinked ColdRequest JointPolicy JointReceipt ChosenCall SelectRun.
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
Variable ys : list Values.word.
Variable incoming : call_site.
Let how := BufferedOrigin.packet ys (call_arguments c).
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Variable library : id -> LibraryOffer.manifest.
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Hypothesis Ordinary : SendCut.ordinary (extra:=extra) raw V providers evidence.
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Targets : BufferedChildDirect.targets raw V providers first i.
Hypothesis Pop : JointFamilies.Pop (extra:=extra) raw V providers.
Hypothesis DirectReturn : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable effect : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L).
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers effect evidence.
Variable chosen : bool.
Hypothesis Framed : chosen = true -> effect = ColdLinked.framed extra L.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Hypothesis Promote : forall origin pc line u accept,
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (ChosenCall.policy_with (extra:=extra) (loader:=loader) chosen (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D) origin pc line u accept ->
  SelectRun.request (policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i))) origin pc line u accept.
Hypothesis Facts : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Receipt : JointReceipt.report_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first effect.
Let result := ConvertedDelivery.returned effect w ge incoming.
Theorem row_with K0 flags words ctx :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  FixedActivation.admission (ImageViews.at_file V root) (files root) first ->
  MissEntry.entry w md c K0 flags incoming ys words ctx ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)) ->
    forall x l pc u, site os md x l pc -> ConvertedInvoke.nested effect w md os a ge c ys c l pc u ->
    RemoteExternal.accepts raw locate units relocate V providers i library x = true ->
    run_by mode (OutsideStep:=effect) BufferEntry.owned result ge lo (cuts os md)
      (ConvertedChild.combined effect w md os a mode ge c ys incoming) c false l pc u.
Proof.
  intros Entry Initial Miss os a mode Built Listing Policy x l pc u (X & Fn & List & Match)
    (_ & CS & Actual & Replay & Account & Bank & Back & Roots & Live & Start & base & Anchor & Phase & Path0)
    Passed.
  unfold RemoteExternal.accepts in Passed. fold provider files A md in Passed. apply andb_true_iff in Passed as [Passed Packet].
  destruct (ImageRedirect.request x) as [[[[n z] out] params]|] eqn:Req; [|discriminate].
  destruct (provider n) as [j|] eqn:Owner; [|discriminate].
  destruct (SelectRuntime.fast_object (ImageViews.shared_world V) n) as [pair|] eqn:Fast0; [|discriminate].
  pose proof (RemoteExternal.bounded_with (extra:=extra) raw locate units relocate V providers i D c ys root first Entry) as Bounded.
  pose proof (SendCut.named_image_with (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first Facts) as Gates.
  pose proof Gates as (Good & Place & _ & _ & Laws & Runtime & _).
  assert (Adapter : PacketRoot.adapter c = true).
  { destruct Anchor as (pl & addr & resume & _ & _ & _ & _ & Return & _). exact (proj1 Return). }
  pose proof (BufferedChildDirect.converted_with (extra:=extra) raw locate units relocate V providers root first
    Good Place Laws Runtime i D c K0 flags incoming ys words ctx Targets Initial Adapter Miss) as DirectChild.
  destruct (Good i) as (Vld & [Plain0 Reads0] & _ & Env0).
  assert (Program : program_ok md ge) by exact (conj Vld (conj Plain0 (conj Reads0 (environment_base _ _ _ Env0)))).
  pose proof (proj1 (proj1 Miss)) as Public.
  destruct (ConvertedChild.setup _ _ _ a _ _ _ _ _ _ _ _ _ Miss Anchor) as [Setup (apc & Address & FoundPC)].
  pose proof (ConvertedChild.local_exit effect w ge incoming) as Exit.
  pose proof Entry as (_ & _ & _ & Honest & _).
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
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Begin|l pc u caller dest Resume _ _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct Start as (y & Y & Eq). rewrite Eq in Resume. exact (False_rect _ (SelectFamilies.fresh_cut md os Built _ Y Resume)). }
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
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Replay Loc) as AtCall.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Actual Loc) as Reached.
  set (atcall := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State2 : active_frame w md os a base s atcall u) by (destruct State; constructor; assumption).
  pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Miss Replay)) as Body.
  destruct (SelectLiveness.carry_path_body _ _ _ _ _ Valid Plain Reads Env Body Loc) as (_ & _ & Keep).
  destruct (RootCallRow.packet_at_call w md os a x c base s st locals cs b [] call rest m fuel u args X
    (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Miss AtCall)) State2 Input (incl_refl _) (fun K ro Active => Active))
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
  pose proof Req as Numeric. rewrite PacketChoice.numeric,Request in Req. destruct sig as [sig|]; [|discriminate].
  injection Req as <- <- <- <-. clear Request. rename Numeric into Request.
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[_ Eq] Thunk] _]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & _).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & GetName & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  change (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target]) = false) in NoEntry. change (label_pc (output_lines os) target = Some entry) in Target. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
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
  assert (Caller : CallerCut.cut (extra:=extra) raw V providers i D how c atcall site0 xs).
  { split.
    - exact (RemoteThunk.linked_path (extra:=extra) raw V providers i c ys effect Erase atcall Reached).
    - split; [reflexivity|]. split; [exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)|].
      split; [exact Bank|]. exact (RemoteThunk.slots raw V providers i D c ys incoming _ _ _ _ atcall u site0 _ _ base Program Miss AtCall Path0 Alive eq_refl Plan Ctx). }
  assert (Sent : find_fn ge name = None -> external_target ge name = true -> is_free_name name = false ->
    ChosenCall.sent extra chosen raw V providers i how c site0 xs (lc_mem atcall)).
  { intros Find Global Free On. exists atcall. split.
    - rewrite (Framed On) in Reached.
      destruct (RemoteReplay.path _ _ _ _ _ _ Reached) as (z0 & fr & seed & Neg0 & Frame & Load & Path).
      eexists. split; [exists fr,seed,z0; exact (conj Neg0 (conj Frame (conj Load eq_refl)))|exact Path].
    - split; [left; exact (conj eq_refl (conj eq_refl (conj Find (conj Global Free))))|].
      exact (conj (proj1 (proj2 (proj2 Caller))) eq_refl). }
  assert (Outside : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. apply negb_true_iff in Kind. exact (conj Direct (conj Alias (conj GetName (conj Data Kind)))). }
  assert (Residents : SelectRetained.resident w md c atcall u).
  { destruct Roots as (K & ro & arrays & Heap & Homes & [Active [Forward Places]] & Wait & Slots & Lock).
    exists K,ro,arrays. split; [destruct Heap; constructor; assumption|]. split; [destruct Homes; split; assumption|].
    split; [|exact (conj Wait (conj Slots Lock))]. split.
    - intros tmp ptr Class Need Free Read offset Home0. destruct (Keep tmp Need Class Free offset Home0) as [Prev Same].
      exact (Active tmp ptr Class Prev Free Read offset Home0).
    - refine (SelectForwardKeep.keep_body w md ge _ atcall [] K ro u K u Valid Plain Reads Env Body Loc
        (fun _ H => H) Active Forward Places _). intros. left. split; [simpl; tauto|reflexivity]. }
  set (rel := ConvertedChild.combined effect w md os a mode ge c ys incoming).
  set (nested := ConvertedInvoke.nested effect w md os a ge c ys).
  assert (ReadyAt : frame_ready atcall) by (split; [reflexivity|split; [exact Local|split; [exact Neg|intros; discriminate]]]).
  refine (BufferedSplitSetup.setup_access (OutsideStep:=effect) w md os a ge c base rel mode Exit
    s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Program Setup Back
    (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) FoundPC)) State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. exact Moves.
  - intros p v Resume Range Space Prepared Bound Line Open.
    assert (Label : label_pc (output_lines os) target <> None) by congruence.
    rewrite <- Len,Resume in Straight,Done,Next.
    pose proof (FastOffer.named_clear_with (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first Facts i atcall) as Clear.
    refine (BufferedCompiled.cross_by_with (extra:=extra) (arms:=arms) (result:=result) raw locate units relocate V providers i D c how library root first evidence Linker Services
      effect Erase OrdinaryExit chosen route Promote Receipt DirectChild Pop Entry os a mode Listing Policy nested rel x sig j pair base atcall site0 (lowered x) rc s u v p xs zs d
      Request Packet Owner Fast0 Outside Sig Caller Sent Gates Clear (fun _ _ _ H => or_intror (or_introl H)) _ Residents Alive Range Honest State2 ReadyAt
      Member Older Plan Ctx Linked Depth Home eq_refl eq_refl Given Space Prepared Bound Line Label Open Straight Done _).
    + intros binding inner Site Ret Params Amount Even.
      destruct (RemoteReturn.history _ _ _ _ _ _ _ _ _ _ _ Program Miss AtCall) as [History Canon].
      pose proof Anchor as (pl0 & addr & resume & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
      refine (BufferedSplitReturn.push_by (result:=result) (how:=how) (E:=effect) _ nested w md os a ge mode c base atcall site0 binding (lowered x) rc s u v (S p) xs zs d
        Program (proj1 Miss) Setup Survive Bounded Back History Canon _ Residents Alive (proj2 Range) Honest State2 ReadyAt Member Older Plan Ctx Linked Depth Home
        eq_refl Site (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given) Ret Params Given Amount Space Even Prepared Bound Straight Done _).
      2: { intros; apply Next; reflexivity. }
      intros r o m' Safe Paid Same Delivered.
      refine (BufferedSplitDelivery.resume_by Exit w md os a ge c base mode s rc (SelectImportPacket.import_pop args) (S p) atcall site0 r u m' (call_machine inner) d _ nested
        (BufferedAccess.private_root _ _ _ _ Setup) (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) FoundPC)) _ Same Straight Done _ Delivered).
      2: { intros; apply Next; reflexivity. }
      intros st' z' next Start' Positioned Step' After Ready Bank' Map Current Roots' Live' Bytes.
      destruct (proj2 Safe (conj (proj1 AtCall) (proj1 (proj2 AtCall)))) as [_ _ [Fit Empty] Persist _].
      pose proof (ConvertedScalar.level md s atcall u (here _ _ _ _ _ _ _ _ State2) ltac:(intros; discriminate)) as Before.
      pose proof (ConvertedScalar.level md s next z' (here _ _ _ _ _ _ _ _ Current) ltac:(intros; discriminate)) as Level.
      split; [reflexivity|]. split; [exact CS|].
      split; [exact (RemoteReplay.advance _ _ _ _ _ _ _ Program Public Reached Step' Persist Fit Empty)|].
      split; [exact After|]. split; [exact (Ledger.advance _ _ _ _ Account Paid)|].
      split; [exact Bank'|]. split; [exact Map|]. split; [exact Roots'|]. split; [exact Live'|]. split; [exact Start'|].
      exists base. split; [exact (ConvertedChild.keep _ _ _ _ _ _ _ _ _ Anchor Bytes)|].
      split; [apply running; eauto|]. unfold ConvertedInvoke.direct. rewrite Level,<- Before. exact Path0.
    + intros; apply Next; reflexivity.
Qed.
End Loaded.
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D.
Definition row := @row_with None _ (fun _ _ _ _ _ _ h => h)
  (SendCut.ordinary_return (extra:=extra) raw V providers evidence Ordinary) false
  (fun Bad => ltac:(discriminate Bad)) route (fun _ _ _ _ _ ask => ask) Named DirectReturn.
End Image.
End PrivateRoots.
