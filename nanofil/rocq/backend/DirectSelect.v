(** An external call can reach a compiled definition or a library
    [[thunk]]. Both paths start with the same argument moves and
    resume the caller at the same instruction. We follow those moves
    once and use the linker to decide which path proves the return. *)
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
From Backend Require Lift ReturnCut Dispatch ExitHistory PacketRoot DirectFrame DirectMachine.
From Backend Require DirectCall DirectPolicy ImageLocalBindings SelectLifetime SelectReserved.
From Backend Require DirectGetter.
From Backend Require LibraryOffer LibraryReceipt LibrarySegment LibraryTransmit SelectProjection
  LibraryBuffer LibraryPacket SelectLibrary.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i j : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let B := files j.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Hypothesis Envs : LinkedRows.environments L.
Hypothesis StackSpace : SelectCrossProtect.stack_space w c.
Let effect := LinkedIR.E_link L.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition buffer_path n r args dst :=
  exists lib b obj, SelectLibrary.library_imports w md (addr A) ge lib (OpenIR.E_roots extra) c /\
    lib n = Some b /\ find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
    fn_ret (SelectImport.callee b) = Abi.result_ret r /\ SelectRuntime.fast_object w n = None /\
    SelectRuntime.function_lower w n = Some obj /\ SelectImport.generic_header w obj dst /\
    SelectImport.entry_for (addr A) dst (SelectImport.symbol_name b) /\ SelectLibrary.generic_capable r args = true.
(** The runtime must answer for this specific function. The linker
    must leave the call at its local thunk and place both the getter
    and the implementation outside the compiled image. *)
Definition library_path n sig r args := let target := SelectOutsideForm.target n sig in
  exists dst g, L ge n = None /\
    locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text n)) = Some g /\ locate g = None /\
    (forall k q, ~ overrides files units i target k q) /\
    (forall z, ~ bound_outside files locate units relocate i target z) /\
    ((exists lib, LibraryOffer.contract (extra:=extra) w (addr A) ge lib md c /\
      forall label rest jump, LibrarySegment.row w (addr A) ge lib (mkCallSite label r n args rest jump) sig dst) \/
     buffer_path n r args dst).
End PrivateRoots.
Definition path x := exists n sig r args, request x = Some (n,sig,r,args) /\
  ((exists k dst q, SelectRuntime.fast_object w n = Some (sig,dst) /\
    overrides files units i (SelectOutsideForm.target n sig) k q /\ DirectPolicy.rows_for files i w n) \/
   library_path (extra:=nil) n sig r args).
Definition release := free_at files locate units relocate i /\ ge_free ge = free_res /\ SelectFree.free_links w (addr A) md ge.
Theorem row_by (builtin : bool) : built A -> image_linked files locate units relocate ->
  DirectPolicy.routes files units V L i D c -> SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = DirectPolicy.policy files locate units relocate V L i D ->
    forall x l pc u, thunk_family builtin false md x = true -> resumes os md x = [] ->
    (if builtin then release else path x) ->
    site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
    let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=nil) w L (inv_by w md os a ge true mode)) in
    state c l pc u -> run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result (extra:=nil) L w ge) ge lo
      (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Good Linker Resolve Honest Fixed os a mode Built Listing Policy x l pc u Passed NoResume
    Choice
    (X & Fn & List & Match) Cut Machine Empty tracked [[Before Inv] [_ Actual]].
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
  destruct tag as [sig|r k]; [|rewrite andb_false_r in Ok; discriminate].
  assert (Request : request x = Some (name,sig,binding_of (context x) d,args)).
  { unfold request. now rewrite Act,Dec. }
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  apply andb_true_iff in Ok as [_ Ok]. rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] Room] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectOutsideForm.target name sig) in *.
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
  destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate]. rewrite Built,!andb_true_iff,Z.eqb_eq in Check.
  destruct Check as [[[Safe Eq] Thunk] Generic]. subst actual.
  destruct (SelectOutsideForm.thunk_spec _ _ _ _ _ Thunk) as (Getter & entry & exit & Target & NoEntry & Out & Setup & Fast & End).
  destruct (SelectStubGetter.external_spec _ _ _ _ Getter) as (_ & NoGetter & Direct & Alias & Get & Data).
  destruct (scalar_resume os md x rc false target _ d q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
  fold target in NoEntry. rewrite NoEntry in Returns. fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len.
  rewrite Code in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Here Moves].
  pose proof (SelectFamilies.straight md os Built _ _ X Code Returns) as Quiet. rewrite length_app in Quiet.
  destruct (call_successor os md x ord eb b pre group post off op X List Act Index E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  assert (Paths : (exists other dst point, SelectRuntime.fast_object w name = Some (sig,dst) /\
    overrides files units i target other point /\ DirectPolicy.rows_for files i w name /\ SelectRuntime.outside_name md name) \/
    exists dst g, ((exists lib, SelectRuntime.fast_object w name = Some (sig,dst) /\
      LibrarySegment.route (extra:=nil) L w md os a ge lib c atcall (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst d) \/
      (builtin = false /\ L ge name = None /\ SelectRuntime.outside_name md name /\ buffer_path (extra:=nil) name res args dst)) /\
      locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text name)) = Some g /\ locate g = None /\
      (forall k q, ~ overrides files units i target k q) /\ (forall z, ~ bound_outside files locate units relocate i target z)).
  { destruct builtin.
    - right. destruct Choice as (Away & FreeOp & Lib).
      destruct d as [[[dst|]|dst]|p dst| ],args as [|[cls src] tail]; try discriminate.
      destruct cls,tail; try discriminate. apply andb_true_iff in Kind as [Name Arg]. apply term_eqb_eq in Name. subst name.
      assert (Required : SelectFree.required md).
      { split; [exact Direct|]. split; [exact Alias|]. split; [exact Get|]. split; [exact Data|].
        exists (fn x),b,src. auto. }
      change (Some 1065 = Some sig) in Sig. injection Sig as <-.
      destruct (Away Required) as ((g & Symbol & OutsideGetter) & (y & AddressOf & Gone) & NoOverride & NoBound).
      specialize (Lib Required). unfold ge in Lib. rewrite Listing in Lib.
      pose proof Lib as (_ & _ & _ & _ & _ & (dst & Object & _ & Key) & _).
      pose proof (proj1 (external_linked _ _ a _ _ Key)) as At. fold A in AddressOf.
      exists dst,g. split.
      + left. exists (fun _ => None). split; [exact Object|]. right.
        split; [reflexivity|]. split; [reflexivity|]. split; [now exists src|]. exact (conj Objects (conj FreeOp Lib)).
      + split; [congruence|]. auto 7.
    - apply negb_true_iff in Kind.
      assert (External : SelectRuntime.outside_name md name).
      { split; [exists (fn x),b,res,args; auto|]. auto 6. }
      destruct Choice as (n & number & result & actuals & Req & Either). rewrite Request in Req. injection Req as <- <- <- <-.
      destruct Either as [(j' & dst & point & Object & Route & Rows)|(dst & g & Miss & Gone & Symbol & GetterAway & NoOverride & NoBound & Branch)].
      + left. exists j',dst,point. auto.
      + right. exists dst,g. split; [|auto 6]. destruct Branch as [(lib & Imports & Rows)|Buffer]; [left|right; auto].
        pose proof (Rows (b_label b) rest (b_jump b)) as Named.
        unfold ge,md in Imports,Named. rewrite Listing in Imports,Named.
        pose proof Named as (r & _ & _ & _ & _ & _ & _ & _ & _ & Object & _).
        exists lib. split; [exact Object|]. left. split; [assumption|]. split; [exact Named|]. split; [exact (Imports (mkCallSite (b_label b) res name args rest (b_jump b)))|exact Miss]. }
  destruct Paths as [(other & dst & point & Object & Route & Rows & External)|Library].
  { destruct (Rows _ _ res args sig dst External Member InBlock InCall Object)
    as (binding & Row & Find & Global & NotFree & Named & Ret & Params & Impl).
  refine (DirectCall.setup (OutsideStep:=effect) w md os a ge c (rep os md tracked) mode (ReturnCut.local (extra:=nil) L w ge)
    s u (start os x) (fn x) st (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs
    Inv State Skip Member Plan Ctx Linked Depth Room Given Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros p v Resume Range Space Packet Bound Line Open.
  refine (DirectCall.cross (extra:=nil) files i other V D L md os a ge (table A) c mode Envs StackSpace atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) binding xs zs s u (lowered x) rc d sig target p v _ _
    Listing _ Honest Inv (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) Before Objects Empty Bank AtCall
    (replay_local w md ge c _ _ [] Program Ready Replay Loc) _ _ (fun _ _ H => H) _ State' eq_refl Member Older Plan Ctx Linked Depth Home eq_refl
    _ Row External Named Ret Params Sig eq_refl Impl Given _ eq_refl Range (fun _ _ H => H) Space Packet Bound Line _ Open _ _ _).
  - intros F thread D' Ask. assert (Push : FileCuts.pushable files i p v).
    { unfold FileCuts.pushable. fold A. rewrite Listing. destruct Packet as (_ & _ & _ & _ & _ & _ & _ & _ & Low & Page & _). auto. }
    destruct (Resolve _ _ _ _ _ _ _ _ _ _ _ _ Ask Route) as [[Hit [Dst _]] Found].
    rewrite Policy. split; [now rewrite Dst|]. split; [now rewrite Dst|]. split.
    + cbn [DirectPolicy.policy SelectRun.leaves]. unfold ImagePolicy.leaves.
      now rewrite (ImageRoutes.redirect files locate units relocate i Linker (ins0 "call" [sym target]) v target other point eq_refl Route).
    + assert (ProofAt : DirectPolicy.picked w L A c (mkCallSite (b_label b) res name args rest (b_jump b)) xs m).
      { assert (Reached : open_reached effect md ge c atcall) by
          exact (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))).
        split; [exact (DirectPolicy.selected w L md ge c atcall Program Ready Reached eq_refl Empty Bank)|].
        exists atcall. split; [exact Reached|]. split; [reflexivity|]. split.
        - left. exact (conj eq_refl (conj eq_refl (conj Find (conj Global NotFree)))).
        - exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given). }
      pose proof (DirectPolicy.public files locate units relocate V L i D c p _ _ _ _ _ _ _ _ _ _ _ Route Push Ask ProofAt) as Offer.
      unfold DirectPolicy.answer in Offer. fold A in Offer. rewrite Listing in Offer. exact Offer.
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - intros Bad. exact (False_rect _ (Bad Objects)).
  - intros Bad. exact (False_rect _ (Bad Objects)).
  - repeat split; assumption.
  - intros K ro Active. exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
  - unfold target; congruence.
  - rewrite <- Resume,Len. split; [exact Moves|]. intros k H. apply Quiet. cbn [site_args] in H.
    unfold SelectImportPacket.import_pop in H. unfold SelectCall.continuation in Len. lia.
  - rewrite <- Resume,Len; exact Done.
  - rewrite <- Resume,Len. intros; apply Next; reflexivity. }
  destruct Library as (dst & g & Branch & OutOfImage & Symbol & OutsideGetter & NoOverride & NoBound).
  assert (InRange : (entry < List.length (output_lines os))%nat).
  { pose proof (proj1 Setup O _ eq_refl) as At. rewrite Nat.add_0_r in At. apply nth_error_Some. congruence. }
  assert (LocalCall : stays_on mode invoke).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
  assert (LocalSetup : stays_on mode (SelectOutsideForm.setup name sig args)).
  { apply ImageLibraryLines.setup_here. intro v. unfold stays. rewrite Policy.
    refine (getter_here files locate i units relocate name g v Linker _ Symbol OutsideGetter). fold A; rewrite Listing; exact NoGetter. }
  destruct Branch as [(lib & Object & Route)|(OrdinaryCall & Miss & External & lib & binding & obj & Imports & Row & Find & Global & Free & Ret & Object & Pin & Header & Entry & Capable)].
  2: { rewrite OrdinaryCall in Generic. cbn [orb] in Generic.
    unfold ge,md in Imports. rewrite Listing in Imports,Entry,Unique.
    refine (LibraryBuffer.library_segment (extra:=nil) L w md os a ge lib c mode s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel
      (lowered x) rc d name sig args xs zs binding obj dst Honest Imports Unique Miss Before
      (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalCall LocalSetup _
      Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth (fun _ => eq_refl) _ Home _ _ Row External Find Global Free Ret _
      Object Pin Header Entry NoGetter Capable Generic Len Here _ _ _ _).
    - intros v Word. unfold stays. rewrite Policy. exact (LibraryPacket.here files locate i relocate v dst Word OutOfImage).
    - split; [|contradiction]. intros key Found. exact (False_rect _ (SelectProjection.no_saved _ Empty key Found)).
    - eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
      exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))).
    - exists b. auto.
    - fold res. unfold SelectLibrary.generic_capable in Capable. unfold Abi.call_symbol_signature in Capable |- *.
      rewrite Sig in Capable |- *. cbn iota in Capable |- *. destruct (sig =? Abi.never_signature); [|reflexivity].
      destruct (Abi.word_codes _ _); discriminate.
    - intros; apply Quiet; lia.
    - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. unfold SelectImportPacket.import_pop in J.
      unfold SelectCall.continuation in Len. lia.
    - rewrite Len; exact Done.
    - rewrite Len. intros; apply Next; reflexivity. }
  assert (LocalFast : forall v, SelectRuntime.word_at v (get_reg S64 RSI v) = dst -> stays mode SelectImport.fast_line v).
  { intros v Word. unfold stays. rewrite Policy. exact (fast_here files locate i relocate v dst Word OutOfImage). }
  refine (LibraryTransmit.transmit_segment_by (extra:=nil) L w md os a ge c mode (ReturnCut.local (extra:=nil) L w ge)
    s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs entry
    LocalCall Honest Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Room _ Target Len Here _ _ _).
  { eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
    exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))). }
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  clear State'.
  intros ls child K ro arrays links _ Reach History Address NZ Sep State' Saved SP Base Range Aligned Map Bytes Live Homes Active Packet Heap' New Slots Scan Lock Child Parents Connected Frames All.
  refine (LibrarySegment.thunk_segment_by (extra:=nil) L w md os a ge lib c mode atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst entry exit
    (SelectCall.continuation false (start os x + List.length (SelectMixedCaller.setup rc (Abi.fast_args args)))%nat) (lowered x) rc d s u ls child xs zs K ro arrays _ _
    Honest Object Route Before (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalSetup LocalFast Inv Bank
    Reach History _ Live Homes _ eq_refl Sig NoGetter Setup Fast Out End _ _ _
    Address Plan Ctx Linked NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned Room _ _ eq_refl Active _ Packet Heap' New Scan Lock Child Parents Connected Frames All).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - split; [|contradiction]. intros key Found. exact (False_rect _ (SelectProjection.no_saved _ Empty key Found)).
  - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. cbn [site_args] in J. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. lia.
  - rewrite Len; exact Done.
  - rewrite Len. intros; apply Next; reflexivity.
  - change (limit (call_machine c) <= stack child + 8 + SelectImportPacket.import_pop args <= stack (call_machine c)). lia.
  - unfold backed. now rewrite Map.
  - eapply transfer_mixed; [exact Given|]. intros lw cap Root. apply Root.
    exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))).
  - intros J Small. eapply transfer_mixed; [exact Given|]. intros lw cap Root. apply Root.
    exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ J m ro u Valid Plain Reads Env Ready Path Loc Small))).
Qed.
Theorem straight_row : built A -> image_linked files locate units relocate ->
  DirectPolicy.links files units V L i D c -> SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of mode = DirectPolicy.policy files locate units relocate V L i D ->
    forall x l pc u, fam_outside md x = true -> resumes os md x = [] ->
    (exists n sig r args dst q, request x = Some (n,sig,r,args) /\ SelectRuntime.fast_object w n = Some (sig,dst) /\
      overrides files units i (SelectOutsideForm.target n sig) j q) ->
    site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
    let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=nil) w L (inv_by w md os a ge true mode)) in
    state c l pc u -> run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result (extra:=nil) L w ge) ge lo
      (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Good Linker (Rows & _ & Resolve) Honest Fixed os a mode Built Listing Policy x l pc u Passed NoResume
    (n & sig & r & args & dst & q & Request & Object & Route).
  refine (row_by false Good Linker Resolve Honest Fixed os a mode Built Listing Policy x l pc u Passed NoResume _).
  exists n,sig,r,args. split; [exact Request|left]. exists j,dst,q. auto.
Qed.
End Image.

Definition starts_here E result md ge rt lines (a:addresses rt lines) (mode:routing a) c p :=
  let branch := SelectRun.tree a E (policy_of mode) FileCall.owned result ge (layout_of md) c in
  exists cut rep l,
  (forall l p u, reaches mode c p u -> branch cut rep (cut p) l p u -> branch cut rep false l p u) /\
  open_reached E md ge c l /\ branch cut rep false l p (call_machine c).
Lemma listing_start E result A (mode:routing (addr A)) c p os w :
  code A = output_lines os -> returns_outside (addr A) c -> services mode w (program A) c ->
  (forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of mode ->
    returns_outside a c -> services m w (program A) c -> starts_here E result (program A) (env A) _ _ a m c p) ->
  starts_here E result (program A) (env A) _ _ (addr A) mode c p.
Proof. destruct A as [md lines rt a ge tbl]. cbn. intros -> O S Run. exact (Run a mode eq_refl eq_refl O S). Qed.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let lo := layout_of md.

(** The ordinary rules handle most instructions. At a return we also
    record the final memory. At an external call we require the direct
    path with no local continuation through a [[thunk]]. A [[getter]]
    can run locally or ask the library for the imported pointer. *)
Definition selected_by enabled provide os prog x := fam_silent x || Dispatch.handles prog x ||
  (SelectFamilies.fam_return x && ImageLibraryLines.ordinary (emitted x)) ||
  ((enabled && fam_free prog x || fam_outside prog x) && match resumes os prog x with [] => true | _ => false end) ||
  DirectGetter.accepts provide os prog x.
Definition selected := selected_by false.
Definition resolved x := exists j n sig r args dst q, request x = Some (n,sig,r,args) /\
  SelectRuntime.fast_object w n = Some (sig,dst) /\ overrides files units i (SelectOutsideForm.target n sig) j q.
(** A file may keep local objects if it never suspends a caller in
    that file. Otherwise we check that each local call stays in the
    file and that no suspended function can own local objects. *)
Definition mixed_by enabled provide os prog x := selected_by enabled provide os prog x || fam_call prog x.
Definition mixed := mixed_by false.

Lemma empty_names f ls : local_objects f = [] -> SelectLifetime.named f ls -> ls = [].
Proof.
  intros Empty Names. destruct ls as [|[n value] rest]; [reflexivity|].
  destruct (Names n value (or_introl eq_refl)) as (len & Decl & _). rewrite Empty in Decl. contradiction.
Qed.

Lemma local_call x : fam_call md x = true -> fam_call_for true md x = true.
Proof.
  unfold fam_call_for,fam_call,no_local_objects. destruct (action x) as [| |idx_block eb off op| |]; try discriminate.
  destruct (decode_scalar op) as [[[[[idx d] name] sig] args]|]; try discriminate.
  destruct (nth_error (fn_blocks (fn x)) idx_block); try discriminate.
  destruct (local_objects (fn x)); [auto|discriminate].
Qed.

(** A suspended caller has an IR call immediately before its saved
    continuation. A leaf can therefore allocate locals without lending
    any of them to another function. *)
Definition leaf f := forallb (fun b => forallb (fun op => match op with
  | Call _ _ _ | RawCall _ _ _ => false | _ => true end) (b_insts b)) (fn_blocks f).
Definition nested f := no_local_objects f || leaf f.

Lemma suspended_empty lf : nested (lf_fn lf) = true -> SelectSuspended.call_suffix lf -> local_objects (lf_fn lf) = [].
Proof.
  unfold nested,no_local_objects,leaf. destruct (local_objects _); [reflexivity|].
  intros Check (b & pre & op & rest & Member & Block & Call & _).
  apply forallb_forall with (x:=b) in Check; [|exact Member].
  apply forallb_forall with (x:=op) in Check; [destruct op; contradiction || discriminate|].
  rewrite Block. apply in_or_app. right. now left.
Qed.

Definition cases_by enabled provide s os := (DirectFrame.flat md s = true /\ SelectScope.all_on (selected_by enabled provide os) md s = true) \/
   (SelectScope.closed_calls md s = true /\ (forall f, s f = true -> nested f = true) /\
    ImageLocalBindings.checked md (code A) s = true /\ SelectScope.all_on (mixed_by enabled provide os) md s = true).
Definition cases := cases_by false (DirectGetter.library files V i).
Definition checks s os := SelectScope.all_on (family_with true false) md s = true /\ cases s os /\
  forall x, In x (items md) -> s (fn x) = true -> fam_outside md x = true -> resolved x.
Let E := LinkedIR.E_link L.
Let result := ReturnCut.result (extra:=nil) L w ge.
(** Local calls can leave a caller waiting for a pointer result. Both
    kinds of outside calls use the same cursor, including its pending
    pointer state and its rule for a local [[getter]]. *)
Theorem start_by enabled provide s os p : DirectGetter.supply files locate relocate V i D c provide ->
  (forall j, built (files j)) -> image_linked files locate units relocate ->
  PacketRoot.stack_space w c -> DirectPolicy.routes files units V L i D c ->
  services_at files locate V i -> LinkedRows.environments L ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  SelectScope.all_on (family_with true false) md s = true -> cases_by enabled provide s os ->
  (forall x, In x (items md) -> s (fn x) = true -> enabled = true -> fam_free md x = true -> release files locate units relocate V i D) ->
  (forall x, In x (items md) -> s (fn x) = true -> fam_outside md x = true -> path files locate units relocate V L i D c x) ->
  s (call_function c) = true ->
  SelectRuntime.honest w (rt A) -> returns_outside (addr A) c -> ImagePolicy.selected_sites files locate relocate w i c ->
  SelectRuntime.ready w md c -> label_pc (code A) (call_label c) = Some p ->
  DirectMachine.cursor files locate units relocate V L i D c p (call_machine c).
Proof.
  intros Supply All Linker Space Routes Services Envs Built Family Cases Release Resolve Admit Honest Outside Sites Ready At.
  pose proof (All i) as Good. fold A in Good. destruct Good as (Valid & [Plain Reads] & (out & Build & Listing & Unique) & Env).
  fold md in Build. rewrite Built in Build. injection Build as <-.
  pose proof (proj1 (DirectPolicy.extends files locate units relocate V L i D) c p At) as Pre.
  split; [exact Pre|].
  set (mode := DirectPolicy.mode files locate units relocate V L i D Linker Services).
  refine (listing_start E result A mode c p os w Listing Outside Sites _).
  intros a m Eq Policy O Service. rewrite Listing in At,Unique.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d l Ok (fuel & init & first & Neg & Start & Reach). destruct Env as [Base _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Base Ok Neg Start) l Reach). }
  pose proof (environment_base _ _ _ Env) as Base.
  destruct (DirectFrame.seeded (extra:=nil) L w md os a ge m E s false Valid Plain Reads Built Unique Honest Typed Family Base) as [Seed Run].
  set (normal := inv_by w md os a ge true m).
  set (pending := fun d => inv_at_by w md os a ge true m [d]).
  set (track := fun inv => tracking E md ge (fun _ => True) (Lift.recorded (extra:=nil) w L inv)).
  set (state := fun d l j v => track normal d l j v \/ exists dest, track (pending dest) d l j v).
  set (settled := fun d l j v => (track normal d l j v /\ exists y, site os md y l j /\ fam_silent y = false) \/
    exists dest, track (pending dest) d l j v).
  set (step := fun inv => run_by m (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (rep os md inv) c false).
  assert (Embed : forall inv l pc u, (forall last j v, track inv c last j v -> state c last j v) ->
    step (track inv) l pc u -> step settled l pc u).
  { intros inv l pc u Into Tree. unfold step in *. eapply settle_by; [|exact Tree].
    intros last j v _ [Y S]. destruct (Into _ _ _ S) as [N|P].
    - destruct (DirectFrame.settle (extra:=nil) L w md os a ge m E Built Typed Valid (SelectRuntime.linked_origins _ _ Honest)
        c last j v (conj Y N)) as (next & Steps & End & y & Site & Active).
      exists next. split; [exact Steps|]. split; [now exists y|]. left. split; [exact End|now exists y].
    - exists last. split; [apply rt_refl|exact (conj Y (or_intror P))]. }
  assert (Carry : forall inv l pc u, (forall last j v, track inv c last j v -> state c last j v) ->
    forall mem, ExitHistory.trace w E (call_memory c) mem -> open_reached E md ge c l ->
    run_by m (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (region_post mem (rep os md inv)) c false l pc u -> step settled l pc u).
  { intros inv l pc u Into mem H Actual Tree. apply (Embed inv _ _ _ Into).
    exact (track_by a m ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h)
      (Lift.from_memory (extra:=nil) m E _ result ge lo _ os md inv c l pc u w L mem Tree H) I Actual). }
  set (branch := SelectRun.tree a E (policy_of m) FileCall.owned result ge lo c (cuts os md) (rep os md settled)).
  assert (Restart : forall l pc u, reaches m c pc u -> branch (cuts os md pc) l pc u -> branch false l pc u).
  { intros l pc u Prefix Tree. destruct (cuts os md pc) eqn:Cut; [|exact Tree].
    inversion Tree as [l' p' u' [_ State]| | |]; subst.
    apply as_tree. destruct State as [[State [x [Site Active]]]|[dest [[Trace Pend] [_ Actual]]]].
    2: { apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
         exact (finish_pointer_by w md os a ge true m c l pc u dest (SelectRuntime.linked_origins _ _ Honest) Pend). }
    pose proof State as [[Trace Inv] [_ Actual]]. pose proof Inv as [_ _ _ Path].
    assert (Entry : forall d, d = c -> In (IFunc (call_function d)) md /\ s (call_function d) = true).
    { intros d ->. exact (conj (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Admit). }
    assert (Class : s (fn x) = true /\
      (forall p, In p (lc_callers l) -> SelectSuspended.call_suffix (fst p) ->
        local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) /\
      (selected_by enabled provide os md x = true \/ (fam_call md x = true /\ SelectScope.outgoing md s (fn x) /\ stays_on m (emitted x)))).
    { destruct Cases as [[Flat Rows]|(Closed & Nil & Bind & Rows)].
      - destruct (DirectFrame.reached_inside E md ge _ s (proj1 Base) Flat Entry c l eq_refl Actual) as [Here Empty].
        rewrite (proj1 (proj2 Site)) in Here. rewrite Empty. split; [exact Here|].
        split; [intros pair Bad; contradiction|]. left. exact (SelectScope.checked_on _ _ _ _ Rows (proj1 Site) Here).
      - destruct (SelectScope.reached_inside E md ge _ s (proj1 Base) Closed Entry c l eq_refl Actual) as [Here Older].
        split; [now rewrite <- (proj1 (proj2 Site))|]. split.
        + pose proof (SelectReserved.older_names w md ge c l Valid Plain Reads Base Ready Path) as Names.
          rewrite Forall_forall in Older, Names. intros pair Hit Suffix. specialize (Names pair Hit).
          pose proof (suspended_empty _ (Nil _ (Older pair Hit)) Suffix) as Empty. exact (conj Empty (empty_names _ _ Empty Names)).
        + rewrite (proj1 (proj2 Site)) in Here.
          pose proof (SelectScope.checked_on _ _ _ _ Rows (proj1 Site) Here) as Test.
          apply orb_true_iff in Test as [Ok|Call]; [now left|]. right. split; [exact Call|].
          split; [exact (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) Here)|].
          pose proof (proj1 (ImageLocalBindings.bindings files locate units relocate i V D s Bind)) as Bindings.
          intros line Hit v. destruct (Bindings x (proj1 Site) (proj2 (andb_true_iff _ _) (conj Here Call)) line Hit)
            as [(op & suf & args & -> & Other)|(name & -> & q & Label & Size & Local & Inside)].
          * now apply ordinary_here.
          * unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name q v Linker Local Inside Label Size). }
    destruct Class as (Here & Older & [Test|(LocalCall & Calls & Stay)]).
    2: { apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
         exact (call_preserving (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true false Built Unique Typed Valid s Family
           (ReturnCut.local (extra:=nil) L w ge) m Honest x c l pc u Calls (local_call _ LocalCall) Site Cut Prefix Inv Stay). }
    unfold selected_by in Test. rewrite Active,orb_false_l in Test. rewrite !orb_true_iff,!andb_true_iff in Test.
    destruct Test as [[[Ok|[Ret Local]]|[Call NoneLeft]]|Get].
    - exact (Embed normal _ _ _ (fun _ _ _ h => or_introl h) (Run x c l pc u Ok Site Cut Prefix State)).
    - pose proof (return_preserving (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true false Built Unique Typed m
        (SelectRuntime.linked_origins _ _ Honest) Valid Plain Reads Base x c l pc u Ret Site Cut Prefix Inv Actual
        (ImageLibraryLines.plain m _ Local) result (ReturnCut.local (extra:=nil) L w ge)
        (fun why v o Done => ex_intro _ _ (conj Done (fun k _ => ExitHistory.account _ _ _ _ Trace)))) as Back.
      destruct (lc_callers l); [apply Back|]. destruct Back as (after & Pop & Next).
      pose proof (ExitHistory.popped _ _ _ _ _ _ Trace Pop) as After. destruct Next as [Next|[d Next]].
      + exact (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ After Actual Next).
      + exact (Carry (pending d) _ _ _ (fun _ _ _ h => or_intror (ex_intro _ d h)) _ After Actual Next).
    - apply (Embed normal _ _ _ (fun _ _ _ h => or_introl h)).
      pose proof (SelectRuntime.initial_call _ _ _ Ready) as [[_ (spec & u0 & _ & _ & _ & _ & _ & Fixed)] _].
      unfold PacketRoot.stack_space,PacketRoot.stack_end,PacketRoot.adapter in Space. rewrite Fixed in Space.
      assert (NoneHere : resumes os md x = []) by now destruct (resumes os md x).
      assert (Empty : Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l)).
      { destruct Site as (X & Fn & List & Match). unfold matches in Match.
        unfold fam_free,fam_outside,thunk_family,thunk_for,thunk_with in Call.
        destruct (action x) as [| |ord eb off op| |]; try (rewrite andb_false_r in Call; discriminate).
        destruct Inv as [_ _ _ _ _ _ Phase].
        destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u _ [s0 Frame] _|l pc u caller dest Resume _ _|].
        - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
          injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
        - destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & _ & Saved).
          clear -Saved Older. induction Saved; constructor.
          + apply Older; [now left|exact (proj1 (proj2 H))].
          + apply IHSaved. intros pair Hit. apply Older. now right.
        - destruct (lf_at (lc_frame l)) as [| |]; try contradiction. destruct Match as [[-> _]|[Bad _]].
          + exact (False_rect _ (SelectFamilies.fresh_cut md os Built _ X Resume)).
          + rewrite NoneHere in Bad. contradiction.
        - contradiction. }
      rewrite orb_true_iff,andb_true_iff in Call. destruct Call as [[Enabled Builtin]|Call].
      + exact (row_by files locate units relocate V L i D c Envs Space true
          (All i) Linker Routes Honest Ready os a m Built Eq Policy x l pc u Builtin NoneHere
          (Release x (proj1 Site) Here Enabled Builtin) Site Cut Prefix Empty State).
      + exact (row_by files locate units relocate V L i D c Envs Space false
          (All i) Linker Routes Honest Ready os a m Built Eq Policy x l pc u Call NoneHere (Resolve x (proj1 Site) Here Call) Site Cut Prefix Empty State).
    - apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
      refine (DirectGetter.run files locate units relocate V i D L provide os a m c x l pc u Linker Services
        Valid Built Listing Unique Env Honest Ready Policy Supply Get Site Cut Prefix Inv). }
  destruct (Seed c p (conj Ready Admit) (conj O Service) At) as (fr & st & fuel & Frame & _ & _ & Cut & Init).
  exists (cuts os md),(rep os md settled), (mkLConfig (Located.placed fr st) [] (call_memory c) fuel).
  split; [exact Restart|]. split; [exact (proj2 (proj2 (proj2 Init)))|].
  apply Restart; [unfold reaches; rewrite Policy; exact Pre|]. rewrite Cut. apply SelectRun.leaf.
  split; [exact (proj1 Init)|]. left. split; [exact (proj2 Init)|].
  destruct (proj1 Init) as [x Site]. exists x. split; [exact Site|now apply (DirectFrame.entry md os c fr st fuel x p)].
Qed.
Theorem start s os p : (forall j, built (files j)) -> image_linked files locate units relocate ->
  DirectPolicy.links files units V L i D c ->
  services_at files locate V i -> LinkedRows.environments L ->
  force_pieces (Regs.module_code_allocated md) = Some os -> checks s os -> s (call_function c) = true ->
  SelectRuntime.honest w (rt A) -> returns_outside (addr A) c -> ImagePolicy.selected_sites files locate relocate w i c ->
  SelectRuntime.ready w md c -> label_pc (code A) (call_label c) = Some p ->
  DirectMachine.cursor files locate units relocate V L i D c p (call_machine c).
Proof.
  intros All Linker (Rows & Space & Routes) Services Envs Built (Family & Cases & Resolve).
  refine (start_by false (DirectGetter.library files V i) s os p (fun n H => or_introl H) All Linker Space Routes Services Envs Built Family Cases ltac:(discriminate) _).
  intros x X Here Call. destruct (Resolve x X Here Call) as (j & n & sig & r & args & dst & q & Request & Object & Route).
  exists n,sig,r,args. split; [exact Request|left]. exists j,dst,q. auto.
Qed.
End Image.
