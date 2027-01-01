(** A fixed function can call free while its callers still own local
    objects. The registered free operation preserves their storage
    without requiring a library contract for an unrelated call. *)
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
From Backend Require LibrarySegment.
From Backend Require LibraryMixed.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable effect leaf : OpenIR.effect.
Hypothesis LinkReply : LibraryMixed.bridge (extra:=extra) L leaf effect.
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
Definition release := free_at files locate units relocate i /\ ge_free ge = free_res /\ SelectFree.free_links w (addr A) md ge.
Theorem row_effect : built A -> image_linked files locate units relocate ->
  SelectRuntime.honest w (rt A) ->
  SelectRuntime.ready w (program A) c ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
    forall x l pc u, fam_free md x = true -> resumes os md x = [] -> release ->
    site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    let state := tracking effect md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode)) in
    state c l pc u -> run_by mode (OutsideStep:=effect) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs effect) w ge) ge lo
      (cuts os md) (rep os md state) c false l pc u.
Proof.
  intros Good Linker Honest Fixed os a mode Built Listing Policy x l pc u Passed NoResume
    Choice
    (X & Fn & List & Match) Cut Machine tracked [[Before Inv] [_ Actual]].
  destruct Good as (Valid & [Ordinary ReadsOk] & (_ & _ & _ & Unique) & Environment).
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d here Ok (fuel & init & first & Neg & Start & Reach). destruct Environment as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Ordinary ReadsOk (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Env Ok Neg Start) here Reach). }
  rename Passed into Ok. unfold fam_free,thunk_family,thunk_for,thunk_with in Ok.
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
  assert (Library : exists dst g lib, SelectRuntime.fast_object w name = Some (sig,dst) /\
    LibrarySegment.route_by L leaf w md os a ge lib c atcall (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst d /\
    is_free_name name = true /\ locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text name)) = Some g /\ locate g = None /\
    (forall k q, ~ overrides files units i target k q) /\ (forall z, ~ bound_outside files locate units relocate i target z)).
  { destruct Choice as (Away & FreeOp & Lib).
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
      exists dst,g,(fun _ => None). split; [exact Object|]. split.
      + right.
        split; [reflexivity|]. split; [reflexivity|]. split; [now exists src|]. exact (conj Objects (conj FreeOp Lib)).
      + split; [reflexivity|]. split; [congruence|]. auto 7. }
  destruct Library as (dst & g & lib & Object & Route & Free & OutOfImage & Symbol & OutsideGetter & NoOverride & NoBound).
  assert (InRange : (entry < List.length (output_lines os))%nat).
  { pose proof (proj1 Setup O _ eq_refl) as At. rewrite Nat.add_0_r in At. apply nth_error_Some. congruence. }
  assert (LocalCall : stays_on mode invoke).
  { apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    refine (direct_here files locate i units relocate target entry v Linker NoOverride NoBound _ _); fold A; rewrite Listing; [exact Target|exact InRange]. }
  assert (LocalSetup : stays_on mode (SelectOutsideForm.setup name sig args)).
  { apply ImageLibraryLines.setup_here. intro v. unfold stays. rewrite Policy.
    refine (getter_here files locate i units relocate name g v Linker _ Symbol OutsideGetter). fold A; rewrite Listing; exact NoGetter. }
  assert (LocalFast : forall v, SelectRuntime.word_at v (get_reg S64 RSI v) = dst -> stays mode SelectImport.fast_line v).
  { intros v Word. unfold stays. rewrite Policy. exact (fast_here files locate i relocate v dst Word OutOfImage). }
  refine (LibraryTransmit.transmit_effect (extra:=extra) L effect w md os a ge c mode (ReturnCut.local_by (Gimso.ir_runs effect) w ge)
    s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs entry
    LocalCall Honest Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Room _ Target Len Here _ _ _).
  { eapply transfer_mixed; [exact Given|]. intros lw cap Root K ro H. apply Root.
    exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc H))). }
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  clear State'.
  intros ls child K ro arrays links _ Reach History Address NZ Sep State' Saved SP Base Range Aligned Map Bytes Live Homes Active Packet Heap' New Slots Scan Lock Child Parents Connected Frames All.
  refine (LibrarySegment.thunk_when_effect (extra:=extra) L effect leaf LinkReply w md os a ge lib c mode atcall
    (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst entry exit
    (SelectCall.continuation false (start os x + List.length (SelectMixedCaller.setup rc (Abi.fast_args args)))%nat) (lowered x) rc d s u ls child xs zs K ro arrays _ _
    Honest Object Route Before (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) LocalSetup LocalFast Inv Bank
    Reach History _ Live Homes _ eq_refl Sig NoGetter Setup Fast Out End _ _ _
    Address Plan Ctx Linked NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned Room _ _ eq_refl Active _ Packet Heap' New Scan Lock Child Parents Connected Frames All).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - cbn [site_name]. congruence.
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
End Image.
Definition row_by {count} (files : Fin.t count -> file) locate units relocate V L :=
  row_effect files locate units relocate V L _ _ (LibraryMixed.ordinary (extra:=extra) L).
End PrivateRoots.
