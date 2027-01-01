(** A caller running under an adapter can free a pointer through a library [[thunk]].
    We check the linker's choice and follow the argument from its
    private frame to the library and the return to the public call. *)
From Backend Require BufferedAccess BufferedHistory BufferedBase BufferedFrame BufferedSegment FixedSender BufferedOrigin Abi
  SelectImportPacket ImageViews SelectRuntime SelectCall SelectImport SelectOutsideForm SelectStubGetter
  SelectMixedCaller SelectRoutes SelectSuspended SelectCrossEdge FunctionImage ImagePolicy
  ImageLibraryLines LinkedIR SelectRun RootCallRow NextChoice DirectManifest BufferedLibraryTransmit
  BufferedFreeSegment BufferedFreeReturn BufferEntry Ledger BufferedItems BufferedLet.
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler
  Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout
  SelectMoves SelectReturn SelectDriver SelectInv SelectWindows SelectRouting SelectInvoke SelectDirect
  SelectReservation SelectImportLane SelectFamilies SelectImportRun ImageLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageRedirect OpenLocated SelectTrack.
From Backend Require Import SelectLiveness.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Let lo := layout_of md.
Section Effect.
Variable effect : OpenIR.effect.

(** The adapter determines the execution that reaches the call. The
    same argument moves and helper steps serve either execution. *)
Theorem row_access_effect : image_linked files locate units relocate -> SelectRuntime.honest w (rt A) ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
  forall base result routed current path replay after,
    SelectCall.local_exit result -> BufferedLibraryTransmit.history w md os a ge c base current path replay ->
    (forall l, path l -> replay l -> located_operands lo l) ->
    (forall l, path l -> replay l -> BufferedHistory.history md ge l after) ->
  forall x l pc u, site os md x l pc -> item_start os md pc -> phase w md os a base l pc u ->
    current l pc u -> Ledger.account w (call_memory c) (lc_mem l) -> balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
    fam_free md x = true -> (free_at files locate units relocate i /\ ge_free ge = free_res /\ SelectFree.free_links w (addr A) md ge) ->
    (forall mid call parent last, local_path ge lo [] l mid -> active_frame w md os a base parent l u ->
      (forall b, lf_at (lc_frame l) <> Enter b None) -> lc_callers mid = lc_callers l -> lf_fn (lc_frame mid) = lf_fn (lc_frame l) ->
      BufferedFreeReturn.restart w md os a ge c base routed after mid call parent u last) ->
    run_by mode (OutsideStep:=effect) BufferEntry.owned result ge lo (cuts os md) routed c false l pc u.
Proof.
  intros Linker Honest os a mode Built Listing Policy base result routed current path replay after LocalExit Trace Typed Extend
    x l pc u (X & Fn & List & Match) AtStart Phase Inv Bank Reserve Passed Choice Restart.
  destruct (Trace _ _ _ Inv) as (Program & Ready & PCWord & Back & Roots & Body & Follow).
  rename Passed into Ok. unfold fam_free,thunk_family,thunk_for,thunk_with in Ok.
  destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  destruct (nth_error _ _) as [b|] eqn:Index; [|discriminate]. destruct (local_objects _) eqn:Objects; [|discriminate].
  destruct tag as [sig|r k]; [|rewrite andb_false_r in Ok; discriminate].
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
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y). }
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
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st [] cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Body Loc) as (AtCall & SameFn & Keep).
  destruct (RootCallRow.packet_at_call w md os a x c base s st [] cs b lead call rest m fuel u args X
    (Typed _ (proj1 (Follow _ Loc)) (proj2 (Follow _ Loc))) State Input (incl_refl _)
    ltac:(intros K ro Active n ptr Class Need Free Read z Slot;
      destruct (Keep n Need Class Free z Slot) as [Prev Same];
      exact (Active n ptr Class Prev Free Read z Slot))) as (xs & zs & Given).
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
  assert (Library : exists dst g src, SelectRuntime.fast_object w name = Some (sig,dst) /\
    name = free_name /\ args = [Arg P src] /\ d = General (SelectResult.Plain None) /\ SelectFree.free_library w a ge /\
    locate dst = None /\ symbol_address (rt A) (getter_symbol (name_text name)) = Some g /\ locate g = None /\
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
      exists dst,g,src. split; [exact Object|]. do 3 (split; [reflexivity|]). split; [exact Lib|]. split; [congruence|]. auto 7. }
  destruct Library as (dst & g & src & Object & Name & Args & Void & Lib & OutOfImage & Symbol & OutsideGetter & NoOverride & NoBound).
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
  refine (BufferedLibraryTransmit.transmit_access_effect effect w md os a ge c base result routed Trace mode LocalExit
    s u (start os x) (fn x) st [] (b_label b) lead rest (b_jump b) cs m fuel (lowered x) rc d name target args xs zs entry
    LocalCall Honest Inv State Neg Skip Member Older Plan Ctx Linked Depth Room Given Target Len Here _ _ _).
  { intros; apply Quiet; lia. }
  { now rewrite Len. }
  intros ls child K ro arrays links Reach History Address NZ Sep State' Saved SP Base Range Aligned Map Bytes Homes Active ActiveCall Packet Heap' New Slots Scan Lock Child Parents Connected Frames All.
  rewrite Void in Moves,Quiet,Done,Next.
  refine (BufferedFreeSegment.thunk_segment_by (OutsideStep:=effect) LocalExit w md os a ge c base routed mode
    (mkLConfig (mkLFrame (fn x) st [] None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel)
    (mkCallSite (b_label b) res name args rest (b_jump b)) sig dst entry exit
    (SelectCall.continuation false (start os x + List.length (SelectMixedCaller.setup rc (Abi.fast_args args)))%nat) (lowered x) rc s u ls child xs zs K ro arrays src
    Honest Program Ready Back PCWord Object Name Args Objects Lib LocalSetup LocalFast
    (Extend _ Reach History) (Restart _ _ _ _ Loc State ltac:(intros; discriminate) eq_refl eq_refl) Bank Reserve _ eq_refl NoGetter Setup Fast Out End _ _ _
    Address Plan Ctx Linked NZ _ State' Saved (eq_trans SP Base) _ Aligned Room _ _ Packet Heap' New Scan Lock Child Parents Connected Frames _ All).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - rewrite Len. split; [exact Moves|]. intros k J. apply Quiet. cbn [site_args] in J. unfold SelectImportPacket.import_pop in J.
    unfold SelectCall.continuation in Len. change (SelectCall.channel None) with (channels_of (General (SelectResult.Plain None))) in J. lia.
  - rewrite Len; exact Done.
  - rewrite Len. intros; apply Next; reflexivity.
  - unfold res. now rewrite Void.
  - change (limit (call_machine base) <= stack child + 8 + SelectImportPacket.import_pop args <= stack (call_machine base)). lia.
  - unfold FixedSender.backed. now rewrite Map.
  - eapply transfer_mixed; [exact Given|]. intros lw cap H. exact (H K ro Active).
  - intros z Z. apply Bytes. unfold BufferedFrame.window in Z. lia.
Qed.
Theorem row_effect how : image_linked files locate units relocate -> SelectRuntime.honest w (rt A) -> BufferedOrigin.buffered c = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
    BufferedItems.row effect w md os a ge mode how c (fun x => fam_free md x = true /\ resumes os md x = [] /\
      free_at files locate units relocate i /\ ge_free ge = free_res /\ SelectFree.free_links w (addr A) md ge).
Proof.
  intros Linker Honest Test os a mode Built Listing Policy x l pc u base Site0 Cut Machine AtStart Now Actual Bank
    (Passed & NoResume & Choice).
  pose proof Now as [Facts _ _ Program Path _ Back Anchor _ Phase _ LiveState Reserve].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (fresh_cut md os Built y Y). }
  pose proof (BufferedBase.member w md c (conj Test (ex_intro _ how Facts))) as Public.
  apply (BufferedSegment.provider mode effect w ge).
  refine (row_access_effect Linker Honest os a mode Built Listing Policy base (BufferedBase.checked effect w ge)
    (BufferedBase.either w md os a how effect ge mode c) _ _ _ _ (BufferedBase.local effect w ge)
    (BufferedLibraryTransmit.ordinary_effect (how:=how) effect w md os a ge c base Test mode)
    (fun _ h _ => BufferedLet.typed _ _ _ _ _ _ Program Facts h) (fun z => BufferedHistory.ordinary md ge c z Program Public)
    x l pc u Site0 AtStart Phase (conj Now (conj Actual Bank)) Bank Reserve Passed Choice _).
  intros mid call parent last Loc State Exec CS Fn.
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Loc))) as Reached.
  - intros mem store y next Site Start' StepIR [Path' Replay'] Paid Account Spare Frame Back' Current Roots Live Same.
    split; [reflexivity|]. split; [exact Site|]. left. exists base. split.
    2: { split; [|exact Account]. destruct Reached as (z0 & ini & first & Neg0 & Begin & Run).
      exists z0,ini,first. split; [exact Neg0|]. split; [exact Begin|eapply rt_trans; [exact Run|apply rt_step; now apply OpenLocated.located_core]]. }
    pose proof Now as [_ Outside Origin _ _ _ _ _ _ _ _ _ _].
    constructor; try assumption.
    + apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor). intros z R.
      rewrite Same by assumption. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor)))))) z R).
    + intros _. exact Frame.
    + left. split; [exact Start'|apply running; eauto].
Qed.
End Effect.
Definition row_access := row_access_effect (LinkedIR.E_link_roots extra L).
Definition row_by := row_effect (LinkedIR.E_link_roots extra L).
End Image.
End PrivateRoots.
