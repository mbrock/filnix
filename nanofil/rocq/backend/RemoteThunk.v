(** A fixed child can call a library through a [[thunk]] while its
    parent holds a converted packet. The linker grants the call to
    the parent, and the child supplies the arguments and live slots. *)
From Backend Require BufferedThunk BufferedLibraryTransmit RemoteThunkReturn RemoteExternal JointStaying RemoteWide
  ConvertedInvoke DirectStack DirectInventory LiveRows PacketRun LibraryMixed SelectImportRoots.
From Backend Require Import SelectLifetime Amd64StaticUsesLines.
From Backend Require BufferedAccess BufferedRegister BufferedOrigin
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
From Backend Require SendCut OpenIR JointPolicy ColdLinked ColdReply ColdRequest.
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
Variable Linker : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Hypothesis Gates : SendCut.image_facts (extra:=extra) raw V providers locate units relocate root first.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks root first.
Hypothesis Inventory : DirectInventory.check (ImageViews.at_file V i) md (call_machine first) = true.
Let Runtime := JointStaying.Thunk (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers library marks root first Linker Services.

Definition accepts x := Joint.outside md x &&
  match Joint.choose_route raw units V providers locate relocate library marks i x with
  | Joint.thunk => true | _ => false end.

(** The path excludes local objects in each suspended caller. The IR
    replay tells us that each binding names a declared object, so only
    the active child's storage map can contribute slots at this call. *)
Lemma slots K flags words ctx l u site pl rc inner :
  program_ok md ge -> MissEntry.entry w md c K flags incoming ys words ctx ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  ConvertedInvoke.direct md c inner l u ->
  SelectLocalState.live w md c l u -> SelectImportRoots.call_at l site ->
  Abi.lower_function sy (lf_fn (lc_frame l)) = Some pl -> allocated_context sy (lf_fn (lc_frame l)) pl = Some rc ->
  SelectReserved.local_rows w (lc_mem l) (LiveReturn.waiting l).
Proof.
  intros (Vld & Plain & Reads & Env) ((Member & _) & _) Replay Direct Live Call Plan Ctx.
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & _ & Frame & Load & Path).
  destruct (PacketRun.packet_run _ _ Vld Plain Reads ge _ (ys,call_arguments c) _ _ _ _ (proj1 Env) Member Frame Load l Path)
    as (state & Run & Link & _).
  assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
  { unfold BufferedOrigin.entry_frame,packet_frame in Frame. destruct (_ <? _)%nat in Frame; [discriminate|].
    destruct (fn_blocks _) in Frame; [discriminate|].
    injection Frame as <-. split; [apply bindings_start|constructor]. }
  destruct (names_run _ _ _ Run Start) as [[Current _] Prior].
  assert (Names : named (lf_fn (lc_frame l)) (lf_locals (lc_frame l))) by (destruct Link; exact Current).
  assert (Empty : flat_map (fun p => lf_locals (fst p)) (lc_callers l) = []).
  { destruct Link as [f e st0 ls why pt cs ds m ticks defs M Stack].
    pose proof (LocatedLive.callers_match _ _ _ _ _ Stack) as Match.
    unfold ConvertedInvoke.direct in Direct. cbn [lc_frame lf_fn lc_callers] in Direct |- *.
    cbn [c_callers] in Prior.
    remember (BufferedAccess.level (mkLConfig (mkLFrame f st0 ls why pt) ds m ticks) u) as level in Direct.
    clear - Match Prior Direct. revert f level Prior Direct.
    induction Match as [|fr0 [lf pd] xs ds [[F [Eq _]] _] More IH]; [reflexivity|].
    intros f level Prior Direct. inversion Prior as [|p ps [Old _] Rest]; subst.
    destruct Direct as (plan & ctx0 & top & _ & _ & _ & [No _] & _ & Tail).
    cbn [fst] in F,Eq. rewrite F,Eq in Old.
    assert (Nil : lf_locals lf = []).
    { destruct (lf_locals lf) as [|[x v] rest]; [reflexivity|].
      destruct (Old x v (or_introl eq_refl)) as (n & Decl & _). rewrite No in Decl. contradiction. }
    cbn [flat_map fst]. rewrite Nil. exact (IH _ _ Rest Tail). }
  unfold LiveReturn.waiting. rewrite Empty,app_nil_r.
  refine (LiveRows.installed _ _ _ _ Names _). intros x n obj Decl Read.
  destruct (Live ltac:(intro Nil; rewrite Nil in Decl; contradiction)) as (_ & _ & Body).
  unfold SelectImportRoots.call_at in Call. rewrite Call in Body. destruct Body as (_ & _ & Low & [_ Bound] & High & _ & Get).
  destruct (Get pl rc Plan Ctx x n Decl) as [Layout Data].
  destruct (existsb _ _) in Data; [rewrite Read in Data; destruct Data as [Bad _]; discriminate|].
  destruct Data as (base & Read' & Data). rewrite Read in Read'. injection Read' as <-.
  do 4 eexists. split; [exact Layout|]. exact (SelectLocalState.widen _ _ _ _ _ _ _ _ _ _ Low (Z.le_trans _ _ _ Bound High) Data).
Qed.

Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable route : JointPolicy.policy raw locate relocate V providers i.
Variable effect : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes effect (LinkedIR.E_link_roots extra L).
Hypothesis Leaf : LinkedIR.includes (ColdLinked.framed extra L) effect.
Hypothesis Replies : forall x, In x (items md) -> Joint.choose_route raw units V providers locate relocate library marks i x = Joint.thunk ->
  effect = LinkedIR.E_link_roots extra L \/ ColdReply.reply (extra:=extra) raw locate units relocate V providers library marks i D c how Joint.thunk x.
Hypothesis Facts : SendCut.image_with (loader:=loader) (extra:=extra) raw V providers locate units relocate root first.
Hypothesis Available : Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library provide marks root first.
Let result := ConvertedDelivery.returned effect w ge incoming.

(** The caller's cut needs only the linked execution. Forgetting the
    extra conditions on imports preserves every step of the packet replay. *)
Lemma linked_path l : RemoteReplay.replay effect md ge c ys l ->
  JointPolicy.path (private:=extra) raw V providers i how (JointInvariant.initial raw V providers i c) l.
Proof.
  intros Replay. destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (z & fr & seed & Neg & Frame & Load & Path).
  eexists. split; [exists fr,seed,z; exact (conj Neg (conj Frame (conj Load eq_refl)))|].
  clear -Path Erase. induction Path.
  - apply rt_step. destruct H; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Erase; eassumption|eassumption..].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Theorem row_with K0 flags words ctx :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  MissEntry.entry w md c K0 flags incoming ys words ctx ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)) ->
    forall x l pc u, site os md x l pc -> ConvertedInvoke.nested effect w md os a ge c ys c l pc u ->
    accepts x = true -> run_by mode (OutsideStep:=effect) BufferEntry.owned result ge lo (cuts os md)
      (ConvertedChild.combined effect w md os a mode ge c ys incoming) c false l pc u.
Proof.
  intros Entry Miss os a mode Built Listing Policy x l pc u (X & Fn & List & Match)
    (_ & CS & Actual & Replay & Account & Bank & Back & Roots & Live & Start & base & Anchor & Phase & DirectChild) Accepted.
  unfold accepts in Accepted. apply andb_true_iff in Accepted as [Passed Route].
  destruct (Joint.choose_route _ _ _ _ _ _ _ _ _ _) eqn:Way; try discriminate.
  pose proof Entry as (Called & _ & [Source0 _] & _ & _ & _ & Frame0 & _).
  pose proof (proj2 (proj2 (Available i D c how Called Frame0 Source0)) x X) as Grant.
  pose proof Way as Checked. unfold Joint.choose_route in Checked. cbv zeta in Checked. fold provider files A md in Checked.
  destruct (_ && fam_free _ _) in Checked; [discriminate|]. rewrite Passed in Checked.
  destruct (ImageRedirect.request x) as [[[[n z] out] params]|] eqn:Req; [|discriminate].
  destruct (PacketChoice.route _ _ _ _ _ _ _ _ _) in Checked; [|destruct (Redirect.extra _ _ _ _ _ _ _ _); discriminate].
  destruct (provider n) eqn:Owner; [destruct (Joint.edges _ _ _ _ _ _ _ _ _); discriminate|].
  destruct (LibraryMixed.runtime _ _ _ _ _ _ _ _ _ _ _) eqn:Run; [|discriminate].
  pose proof (proj1 Facts) as Good.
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
  destruct (RootCallRow.packet_at_call w md os a x c base s st locals cs b lead call rest m fuel u args X
    (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Miss AtCall)) State Input (incl_refl _)
    ltac:(intros K ro Active tmp ptr Class Need Free Read offset Slot;
      destruct (Keep tmp Need Class Free offset Slot) as [Prev Same];
      exact (Active tmp ptr Class Prev Free Read offset Slot)))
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
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & Out & SetupLines & Fast & End).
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
  assert (Caller : CallerCut.cut (extra:=extra) raw V providers i D how c atcall site0 xs).
  { split.
    - exact (linked_path atcall Reached).
    - split; [reflexivity|]. split; [exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ _ Given)|].
      split; [exact Bank|]. refine (slots _ _ _ _ _ u site0 _ _ base Program Miss AtCall DirectChild _ eq_refl Plan Ctx).
      unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *. cbn [lc_frame lf_at SelectLocalState.remaining] in Live.
      rewrite (SelectFragment.skip_declarations _ _ Skip) in Live. exact Live. }
  assert (Outside : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. apply negb_true_iff in Kind. exact (conj Direct (conj Alias (conj GetName (conj Data Kind)))). }
  pose proof (DirectInventory.imports _ _ first Inventory name Outside) as Imports.
  pose proof (RemoteExternal.bounded_with (extra:=extra) raw locate units relocate V providers i D c ys root first Entry) as Bounded.
  pose proof Anchor as (pl0 & addr & resume & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
  set (initial := mkLConfig (mkLFrame (fn x) st locals None (Exec (b_label b) (lead ++ call::rest) (b_jump b))) cs m fuel).
  set (current := fun l p v => l = initial /\ p = start os x /\ v = u).
  set (replay := RemoteReplay.replay LinkedIR.E_boundary md ge c ys).
  assert (Trace : BufferedLibraryTransmit.history w md os a ge c base current (RemoteReplay.replay effect md ge c ys) replay).
  { intros l p v (-> & -> & ->). refine (conj Program (conj Setup (conj (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) FoundPC))
      (conj Back (conj Roots (conj Body _)))))).
    intros next Steps. exact (conj (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Actual Steps)
      (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Replay Steps)). }
  refine (BufferedThunk.segment_at (extra:=extra) (arms:=arms) raw locate units relocate V providers i D c how library marks root first Linker Services
    route effect Leaf
    Entry os a mode Listing Policy Runtime base result Exit (ConvertedChild.combined effect w md os a mode ge c ys incoming)
    _ _ replay current Trace Facts x (Replies x X) s u (start os x) (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs entry exit
    Honest Bounded Survive (conj Way (conj Grant (ex_intro _ sig Request))) Owner Run Caller Imports
    (conj eq_refl (conj eq_refl eq_refl)) Live State Neg Skip Member Older Plan Ctx Linked Depth Local Home Given Room
    NoGetter Target Out SetupLines Fast End Len Here _ _ _ _ _ _).
  - intros; apply Quiet; lia.
  - rewrite Len. exact Straight.
  - rewrite Len. exact Done.
  - rewrite Len. intros; apply Next; reflexivity.
  - intros _ R. exact (RemoteReturn.history _ _ _ _ _ _ _ _ _ _ _ Program Miss R).
  - intros sent child y o t Safe Paid Same Low Range Address0 Receipt.
    refine (RemoteThunkReturn.leave effect w md os a mode ge c ys incoming K0 flags words ctx base s rc d _ _ atcall site0 exit y u t sent child xs o
      Program Miss Anchor CS DirectChild State2 ltac:(intros; discriminate) Reached AtCall Account Safe Paid Same _ _ _ End Low Range Address0 Receipt).
    + rewrite Len. exact Straight.
    + rewrite Len. exact Done.
    + rewrite Len. intros; apply Next; reflexivity.
Qed.

(** The remaining callback sees neither an ordinary child instruction
    nor a library call that uses the fast entry of a thunk. *)
Theorem remaining_with K flags words ctx os (a : addresses (rt A) (output_lines os)) (mode : routing a) :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  MissEntry.entry w md c K flags incoming ys words ctx ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  A = File md (output_lines os) (rt A) a ge (table A) ->
  policy_of mode = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how route Linker (Services i)) ->
  (forall x l p u, site os md x l p -> reaches mode c p u -> cuts os md p = true ->
    ConvertedInvoke.nested effect w md os a ge c ys c l p u -> RemoteWide.child_with_stores x = false ->
    accepts x = false -> run_by mode (OutsideStep:=effect) BufferEntry.owned result ge lo (cuts os md)
      (ConvertedChild.combined effect w md os a mode ge c ys incoming) c false l p u) ->
  RemoteWide.remaining_with_stores effect w md os a mode ge c ys incoming.
Proof.
  intros Entry Miss Built Listing Policy Other x l p u Site Reach Cut Child Case.
  destruct (accepts x) eqn:Test.
  - exact (row_with K flags words ctx Entry Miss os a mode Built Listing Policy x l p u Site Child Test).
  - exact (Other x l p u Site Reach Cut Child Case Test).
Qed.
End Loaded.
Let route := JointInvariant.policy_by (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers root first evidence i D.
Definition row := @row_with None route _ (fun _ _ _ _ _ _ h => h) (ColdLinked.linked extra L) (fun _ _ _ => or_introl eq_refl) Gates Supply.
Definition remaining := @remaining_with None route _ (fun _ _ _ _ _ _ h => h) (ColdLinked.linked extra L) (fun _ _ _ => or_introl eq_refl) Gates Supply.
End Image.
End PrivateRoots.
