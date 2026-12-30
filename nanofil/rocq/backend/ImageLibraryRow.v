(** The image can use the library's answer when no file defines
    the callee. We follow the argument moves, the call to the local
    [[thunk]] and the return to the caller's next instruction.

    We cannot yet prove that any group of GNU Hello functions runs
    safely in the linked program. The caller of [supply_scope] must
    show how each return channel carries a result back to the caller.
    It must also prove the rows for all other outside calls and all
    remaining instructions under the rules for a linked image. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require ImageViews.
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

Section Fast.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> SelectCrossEdge.file.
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
Let effect := LinkedIR.E_link L.
Let md := SelectCrossEdge.program A.
Let ge := SelectCrossEdge.env A.
Let table := SelectCrossEdge.table A.
Let rt := SelectCrossEdge.rt A.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Hypothesis Good : FunctionImage.built A.
Hypothesis Linker : FunctionImage.image_linked files locate units relocate.
Hypothesis Links : FunctionImage.links_at files locate units relocate V L i.
Hypothesis Entry : FunctionImage.entry files locate relocate w i c.

(** We keep the grouping of the listing until the driver has checked
    every row. The file equality identifies its address map and the
    last equality gives the image's decision at each call. *)
Theorem fast_row os (a : addresses rt (output_lines os)) (mode : routing a) :
  force_pieces (module_code_allocated md) = Some os ->
  A = SelectCrossEdge.File md (output_lines os) rt a ge table ->
  SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
  row (OutsideStep:=effect) w md os a ge false mode (fun d => d = c)
    (fun x => fam_outside md x && fast_library files locate i relocate w x).
Proof.
  intros Built Listing Policy x d l pc u -> _ Pass (X & Fn & List & Match) Cut Machine Inv.
  destruct Good as (Valid & [Ordinary ReadsOk] & _ & Environment).
  pose proof (proj1 Entry) as Honest.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d here Ok (fuel & init & first & Neg & Start & Reach). destruct Environment as [Env _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Ordinary ReadsOk (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init first Env Ok Neg Start) here Reach). }
  apply andb_true_iff in Pass as [Ok Guard].
  (* This is the invocation decoder from SelectFamilies.thunk_run. *)
  unfold fast_library in Guard. unfold fam_outside,thunk_family,thunk_for,thunk_with in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct tag as [sig|r k]; [|discriminate].
  apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. destruct (local_objects _) eqn:Objects; [|discriminate].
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
  2: { exact (finish_pending_by (OutsideStep:=effect) w md os a ge false mode c l pc u caller dest pop (SelectRuntime.linked_origins _ _ Honest) Inv Frame Size Window Pending). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom. specialize (Local Objects). subst locals.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & insn & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst insn.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  destruct Program as (_ & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st [] cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  destruct (packet_at_call w md os a ge false false Typed x c s st [] cs b lead call rest m fuel u args true X Ready State AtCall Input (incl_refl _)
    ltac:(intros K ro Active; exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active)))))
    as (xs & zs & Given).
  assert (InBlock : In b (fn_blocks (fn x))) by now apply nth_error_In in B.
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
  destruct (call_successor os md x ord eb b pre group post off op X List Act B E Align Prefix Pick Real) as [Done Next].
  rewrite <- Rest in Next. unfold finish in Done,Next. rewrite Code,length_app,Nat.add_assoc in Done,Next.
  apply andb_true_iff in Guard as [Guard Local].
  assert (NoBound : forall z, ~ FunctionImage.bound_outside files locate units relocate i target z).
  { intros z (p & key & (_ & _ & Lab) & _ & Link & Diff & _).
    unfold local_entry in Local. rewrite Lab,Link in Local. apply Z.eqb_eq in Local. contradiction. }
  destruct (routes files locate i w name sig units Guard) as
    ((dst & Object & OutOfImage) & (g & Symbol & OutsideGetter) & NoOverride & Absent).
  pose proof (answers files locate i units relocate V L D c name Links Entry Absent) as Imports.
  destruct (Links D c Entry) as [[Rows _] [Free _]].
  fold (ImageViews.active_world V i D) in Rows.
  fold A in Rows,Free,Imports. rewrite Listing in Rows,Free,Imports.
  cbn [SelectCrossEdge.program SelectCrossEdge.rt SelectCrossEdge.addr SelectCrossEdge.env SelectCrossEdge.table] in Rows,Free,Imports.
  destruct Rows as [Lookup Call]. apply negb_true_iff in Kind.
  assert (External : SelectRuntime.outside_name md name).
  { split; [exists (fn x),b,res,args; auto|]. auto 6. }
  destruct (Call name _ _ res args External Member InBlock InCall) as (binding & tag & Row & Signature & Ret & Dispatch).
  fold w in Dispatch. rewrite Object in Dispatch. destruct Dispatch as (_ & Params & _).
  assert (Route : SelectImportRun.dispatch md (only files i name) name args d res).
  { left. exists binding. unfold only. rewrite term_eqb_refl. auto. }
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
  refine (transmit_segment_by w md os a ge c mode (SelectFileExit.local_result effect w ge)
    s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs entry
    LocalCall Honest Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth Room Given Target Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros ls child K ro arrays links _ Reach History Bound Address NZ Sep State' Saved SP Base Range Aligned Map Bytes Live Homes Active Packet Heap' New Slots Scan Lock Child Parents Connected Frames All.
  refine (thunk_segment_by w md os a ge (only files i name) c mode
    (mkLConfig (mkLFrame (fn x) st [] None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel)
    (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst entry exit
    (SelectCall.continuation false (start os x + List.length (SelectMixedCaller.setup rc (Abi.fast_args args)))%nat) (lowered x) rc d s u ls child xs zs K ro arrays _ _
    Honest _ Imports Free LocalSetup LocalFast Inv Bank
    Reach History _ Live Homes ltac:(split; [intros i0 SavedRow; exact (False_rect _ (SelectProjection.no_saved _ (proj1 Bank) i0 SavedRow))|];
      split; [intro Has; exfalso; exact (Has Objects)|discriminate])
    eq_refl Route Sig Object NoGetter Setup Fast Out End _ _ _
    Bound Address Plan Ctx Linked NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned Room _ _ eq_refl Active _ Packet Heap' New Scan Lock Child Parents Connected Frames All).
  - intros b' R. change (only files i name name = Some b') in R. unfold only in R. rewrite term_eqb_refl in R.
    destruct (Lookup name b' R) as (Ext & Find & Global & _ & NotFree & Named & Reporter & CheckKey & Dispatch).
    fold w in Dispatch. rewrite Object in Dispatch. destruct Dispatch as (Found & Fixed & Sym & Key).
    repeat (first [assumption | split]).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - rewrite Len. split; [exact Moves|]. intros j J. apply Quiet. cbn [site_args] in J. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. lia.
  - rewrite Len; exact Done.
  - rewrite Len. intros; apply Next; reflexivity.
  - change (limit (call_machine c) <= stack child + 8 + SelectImportPacket.import_pop args <= stack (call_machine c)). lia.
  - unfold backed. now rewrite Map.
  - eapply transfer_mixed; [exact Given|]. intros lw cap Root. now apply Root.
  - intros J Small. eapply transfer_mixed; [exact Given|]. intros lw cap Root. now apply Root.
Qed.

(** For each function scope in [ImageSafety.rows_on], the caller can
    now leave fast library calls out of the outside row. The other
    rows and the return channels still need their own proofs. *)
Lemma supply_scope (Services : FunctionImage.services_at files locate V i) s :
  s (call_function c) = true -> SelectScope.covered_on family md s ->
  (forall os (a : addresses rt (output_lines os)) (mode : routing a),
    force_pieces (module_code_allocated md) = Some os ->
    A = SelectCrossEdge.File md (output_lines os) rt a ge table ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    let task := row (OutsideStep:=effect) w md os a ge false mode (fun d => d = c) in
    channel_on (OutsideStep:=effect) w md os a ge false mode (fun d => d = c) s /\
    task (fun x => fam_outside md x && negb (fast_library files locate i relocate w x)) /\
    (task (fam_outside md) -> Forall task (present_for md false false s))) ->
  ImageSelection.supplied effect w md ge rt c (SelectCrossEdge.addr A)
    (ImageSelection.mode files locate units relocate V L i D Linker Services).
Proof.
  intros Active Covered Other.
  destruct (proj1 (proj2 (proj2 Good))) as (os & Built & Listing & _).
  assert (Lift : forall code (a : addresses rt code) (mode : routing a),
    code = output_lines os -> A = SelectCrossEdge.File md code rt a ge table ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    ImageSelection.supplied effect w md ge rt c a mode).
  { intros code a mode -> File Route.
    destruct (Other os a mode Built File Route) as (Channels & Rest & Rows).
    refine (ImageSelection.supply effect w md ge rt c os a mode s Built Active Covered Channels (Rows _)).
    intros x d l pc u Allowed Path Pass.
    destruct (fast_library files locate i relocate w x) eqn:Fast.
    - refine (fast_row os a mode Built File _ x d l pc u Allowed Path _); [now rewrite Route|now rewrite Pass,Fast].
    - refine (Rest x d l pc u Allowed Path _). now rewrite Pass,Fast. }
  apply Lift; [exact Listing|destruct A; reflexivity|reflexivity].
Qed.
End Fast.
