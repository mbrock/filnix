(** A fixed caller can reach a variadic definition in another file.
    We recover the call from the selected instruction and check where
    the linker sends its [[thunk]] before following the argument copies. *)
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
From Backend Require PacketManifest PacketChoice PacketSegment PacketAccessChange.
Section Image.
Context {count : nat}.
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
Hypothesis Envs : LinkedRows.environments L.
Hypothesis StackSpace : SelectCrossProtect.stack_space w (BufferedOrigin.lender c).
Let effect := LinkedIR.E_link L.
Theorem row : (forall j, built (files j)) -> image_linked files locate units relocate ->
  (forall site sig, NextChoice.loader files provider locate relocate V i site sig) -> SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = PacketManifest.policy (extra:=nil) raw units V providers locate relocate i D ->
    forall x l pc u, thunk_for true false false md x = true -> resumes os md x = [] ->
    PacketChoice.packet_path raw locate relocate V providers i x ->
    site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
    let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=nil) w L (inv_by w md os a ge true mode)) in
    state c l pc u -> run_by mode (OutsideStep:=effect) BufferEntry.owned (ReturnCut.result (extra:=nil) L w ge) ge lo
      (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros All Linker Load Honest Fixed os a mode Built Listing Policy x l pc u Passed NoResume
    Choice
    (X & Fn & List & Match) Cut Machine Empty tracked [[Before Inv] [_ Actual]].
  apply as_tree. apply (proj1 (PacketAccessChange.fixed _ _ _ _ _ _ _ _ _ _ _ Fixed _ _ _ _)). apply as_tree.
  pose proof (All i) as Good. fold A in Good.
  destruct Good as (Valid & [Ordinary ReadsOk] & (_ & _ & _ & Unique) & Environment).
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d here Ok (fuel & init & first & Neg & Start & Reach). destruct Environment as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Ordinary ReadsOk (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Env Ok Neg Start) here Reach). }
  rename Passed into Ok. unfold thunk_family,thunk_for,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate]. destruct (local_objects _) eqn:Objects; [|discriminate].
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
  pose proof Inv as [Ready Outside Origin Path Replay Back Phase Roots Program _ Bank].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct (lf_at (lc_frame l)) as [| |]; try contradiction. destruct Match as [[-> _]|[Bad _]].
       - exact (False_rect _ (SelectFamilies.fresh_cut md os Built _ X Resume)).
       - rewrite NoResume in Bad. contradiction. }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom. specialize (Local Objects). subst locals.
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
  pose proof (local_locations ge lo [] (fn x) st [] cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  set (atcall := mkLConfig (mkLFrame (fn x) st [] None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel).
  assert (State' : active_frame w md os a c s atcall u).
  { eapply keep_frame_local; [exact Ready|exact State|exact (here _ _ _ _ _ _ _ _ State)|reflexivity|reflexivity|reflexivity|intros p Away; reflexivity]. }
  destruct (packet_at_call w md os a ge false false Typed x c s st [] cs b [] call rest m fuel u args true X Ready State' AtCall Input (incl_refl _)
    (fun _ _ H => H))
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
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st [] None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  assert (Span : SelectStubGetter.external md (output_lines os) RefStrong name = true /\
    SelectLibrarySpan.check_for os md name sig args rc d = true /\ exists entry,
    label_pc (output_lines os) target = Some entry /\
    (entry_at os md entry || variadic_thunk md (ins0 "call" [sym target])) = false).
  { destruct sig as [z|r k].
    - destruct (Abi.call_signature _ _) as [actual|]; [|discriminate]. rewrite Built,!andb_true_iff in Check.
      destruct Check as [[[_ _] Thunk] Generic].
      destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & _).
      exact (conj Getter (conj Generic (ex_intro _ entry (conj Target NoEntry)))).
    - rewrite Built in Check.
      destruct (SelectLibrarySpan.long_spec _ _ _ _ _ _ _ _ Check) as (_ & _ & _ & Span & Getter & Entry).
      exact (conj Getter (conj Span Entry)). }
  destruct Span as (Getter & Generic & entry & Target & NoEntry).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  destruct Choice as (other & tag & r & params & Req & Checked). rewrite Request in Req. injection Req as <- <- <- <-.
  set (site0 := mkCallSite (b_label b) res name args rest (b_jump b)).
  specialize (Checked (b_label b) rest (b_jump b)). fold res site0 in Checked.
  destruct (NextBranch.positions raw provider locate relocate V i site0 sig Checked) as (e & send & Label & Send).
  assert (At : label_pc (code A) target = Some entry) by (rewrite Listing; exact Target).
  change (label_pc (code A) target = Some e) in Label. rewrite At in Label. injection Label as <-.
  destruct (NextBranch.static raw provider locate relocate V i site0 sig entry send All Checked At Send)
    as (j & binding & point & getter & obj & Row & Object & Pin & Owner & Miss & _ & _ & _ &
      (_ & _ & Found & Name & Pc) & _ & _ & _ & Shape & _ & Find & Global & Free & _ & _ & _ & Rel & Symbol).
  rewrite Name in Pc. destruct (Load site0 sig Checked j obj _ point Owner Pin Found Pc) as [Header _].
  unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
  destruct Shape as [[[[[[_ _] Pre] Eligible] _] _] _].
  destruct (NextChoice.prefix_sound _ _ Pre) as [Ret _].
  change (Abi.call_symbol_signature res args = Some sig) in Symbol.
  assert (Capable : SelectLibrarySpan.capable sig res args = true).
  { change (SelectLibrary.generic_capable res args || SelectLibrary.long_capable res args = true) in Eligible.
    destruct sig; cbn [SelectLibrarySpan.capable]; unfold SelectLibrary.generic_capable,SelectLibrary.long_capable in *;
      rewrite Symbol in Eligible |- *; now rewrite ?orb_false_r in Eligible. }
  change (relocate i target = Some (address_of (addr A) entry)) in Rel.
  assert (InRange : (entry < List.length (output_lines os))%nat).
  { destruct (SelectLibrarySpan.checked _ _ _ _ _ _ _ Capable Generic) as
      (dest & start & send0 & exit & adapter & srcs & _ & _ & _ & Label0 & Setup & _).
    fold target in Label0. rewrite Target in Label0. injection Label0 as <-.
    pose proof (proj1 Setup O _ eq_refl) as First. rewrite Nat.add_0_r in First. apply nth_error_Some. congruence. }
  assert (NoOverride : forall k r, ~ overrides files units i target k r).
  { intros k r Over. pose proof (proj1 Over) as Ne.
    destruct (proj1 Linker i target) as [(j' & q' & _ & [_ Apart] & Rel' & Only)|[[No _]|(z & h & key & _ & No & _)]].
    - destruct (Only k r Over) as [<- <-]. rewrite Rel in Rel'. injection Rel' as Same.
      change (address_of (addr A) entry = address_of (addr (files k)) r) in Same.
      assert (Size : (entry < List.length (code A))%nat) by (rewrite Listing; exact InRange).
      destruct (Amd64File.covers _ _ (addr A) entry Size) as (dst & Line & _).
      rewrite Same in Line. unfold A in Line. rewrite (Apart i (not_eq_sym Ne)) in Line. discriminate.
    - now apply (No k r).
    - now apply (No k r). }
  assert (NoBound : forall z, ~ bound_outside files locate units relocate i target z).
  { intros z (h & key & (_ & _ & Target') & _ & Rel' & Diff & _).
    fold A in Target',Diff. rewrite At in Target'. injection Target' as <-. congruence. }
  assert (LocalCall : stays_on mode invoke).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
  fold files A in Miss. rewrite Listing in Miss,Unique.
  refine (PacketSegment.segment raw units V providers locate relocate i D All Linker Envs os a c Listing StackSpace mode
    s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name sig args xs zs binding obj _
    Honest Policy Unique Checked (Load site0 sig) Before
    (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalCall
    Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth (fun _ => eq_refl) Objects Empty Home _ _ _ Row Find Global Free Ret _
    Object Pin Header Miss Capable Generic Len Here _ _ _ _).
    - eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
      exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))).
    - exists b. auto.
    - split; [exists (fn x),b,res,args; auto|]. exact (conj Direct (conj Alias (conj Get (conj Data Free)))).
    - exact Symbol.
    - intros; apply Quiet; lia.
    - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
      unfold SelectCall.continuation in Len. lia.
    - rewrite Len; exact Done.
    - rewrite Len. intros; apply Next; reflexivity.
Qed.
End Image.
