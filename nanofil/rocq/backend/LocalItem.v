(** The adapter supplies arguments for the public function, but a call
    in its body reads the private machine. We use the public execution
    to type each argument and the active frame to find its value. *)
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLet.
From Backend Require SelectContext.
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require SelectFileExit SelectScope SelectBridge.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require SelectTransmit SelectMixed SelectMixedCaller SelectDirectPacket SelectDirectSend SelectMixedWire.
From Backend Require Import SelectFamilies SelectLiveness.
From Backend Require RootLocalReturn RootDelivery RootReturn RootKind RootCarry RootSaved PacketRoot SelectLocalState SelectCallRoots SelectLocalPrefix.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require LocalRun BufferedCallRow BufferEntry.
Section Calls.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect} (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Theorem item {answer : FileCall.exit_contract} (mode : routing a) x c base l pc u :
  SelectCall.local_exit answer -> SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> SelectScope.all_on (family_with true true) md (fun _ => true) = true ->
  (forall ord eb off op idx d name sig args g,
    action x = Instruction ord eb off op -> decode_named (unmark op) = Some (idx,d,TEntry name (SigNumber sig),args) ->
    SelectImport.variadic_site md name g -> SelectImport.variadic_link w md a name g /\
    stays_on mode (SelectMixedCaller.invoke (context x) (Abi.fast_args args) (SelectOutsideForm.target name sig)) /\
    (forall v, stays mode (ins0 "call" [plt (getter_symbol (name_text name))]) v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst -> stays mode SelectAdapterCall.generic_line v) /\
    (forall v dst, line_at a (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst -> stays mode SelectFastCall.indirect_line v)) ->
  fam_variadic md x = true -> site os md x l pc -> item_start os md pc -> BufferedOrigin.buffered c = true ->
  reaches mode c pc u -> BufferedInvoke.indexed (how:=how) w md os a ge base OutsideStep mode c l pc u ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned answer ge lo (cuts os md)
    (rep os md (BufferedInvoke.indexed (how:=how) w md os a ge base OutsideStep mode)) c false l pc u.
Proof.
  intros Exit Honest Built Unique Checks NamedLink Ok (X & Fn & List & Match) AtStart Test Machine Inv.
  rewrite <- ordinary_variadic in Ok.
  unfold thunk_with in Ok. destruct (action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (decode_named (unmark op)) as [[[[idx d] [|name tag]] args]|] eqn:Dec; try discriminate.
  pose proof Dec as Decoded. apply named_spec in Dec. destruct (unmark_spec op (context x) (eb_label eb)) as [Lines Count].
  rewrite Dec in Lines,Count.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [PermitLocals Ok].
  rewrite !andb_true_iff,Z.eqb_eq in Ok. destruct Ok as [[[[[[[Kind Linked] Depth] Dest] Input] Source] _] Check].
  set (rc := context x) in *. set (res := binding_of rc d) in *.
  set (target := SelectLibrarySpan.symbol_for name tag) in *.
  set (invoke := SelectCall.direct_lines rc false (Abi.fast_args args) target).
  assert (Code : emitted x = invoke ++ rfast_result rc Plan.Registers (channels_of d)).
  { unfold emitted. rewrite Act. unfold rc in Lines. rewrite Lines. unfold named_op.
    cbn [reinst_lines rpinst_lines flat_map raction_lines app]. now rewrite app_nil_r. }
  unfold matches in Match. rewrite Act in Match.
  pose proof (proj1 Inv) as [Facts _ _ Program Path _ _ Anchor _ Phase _ LiveState _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (fresh_cut md os Built y Y). }
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.member _ _ _ Ready) as Public.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] Start|l pc u caller dest Resume [Frame (pop & Room & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _). }
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y). }
  destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Local & Neg & _).
  cbn [lc_frame lf_fn lf_locals lf_doomed lf_at] in Fn,Match,Doom,Local. subst f doom.
  destruct pt as [|label [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]]; [|now elim (scalar_start os md x pc invoke d Built X Start Code)].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  destruct At as (block & pre & group & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (call_source _ _ _ _ _ _ _ _ Align Prefix Pick Count) as (lead & i & trail & Src & Skip & Trail & Tail).
  destruct (source_spec _ _ _ _ Source) as (rest & Orig & Head). rewrite Orig in Tail. injection Tail as Step Rest.
  pose proof Head as Real. rewrite Rest in Head. apply no_prefix in Head; [subst trail|exact Trail]. cbn [app] in Rest. subst i.
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point. injection Point as -> -> ->.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (call := Call res (Global name) args) in *.
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Public Path Loc) as (AtCall & SameFn & Keep).
  destruct (BufferedCallRow.packet_at_call w md os a x c base s st locals cs b lead call rest m fuel u args X
    (BufferedLet.typed _ _ _ _ _ how Program Facts AtCall) State Input (incl_refl _)
    ltac:(intros K ro Active n ptr Class Need Free Read z Slot;
      destruct (Keep n Need Class Free z Slot) as [Prev Same];
      exact (Active n ptr Class Prev Free Read z Slot)))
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
  assert (Older : SelectSuspended.call_suffix (mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)))).
  { exists b,(flat_map source pre ++ lead),call,rest. split; [exact InBlock|]. split; [exact SourceAt|now split]. }
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement sy (fn x) = placement_of x). unfold function_placement,sy. now rewrite Plan,Ctx. }
  pose proof (import_destination_spec _ _ Dest) as Home. rewrite <- Pm in Home.
  destruct tag as [sig|r k]; [|discriminate].
  change target with (SelectOutsideForm.target name sig) in *. clear target.
  set (target := SelectOutsideForm.target name sig) in *.
  { set (saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b))).
    assert (SavedLocal : saved_locals md base saved cs).
    { destruct (local_objects (fn x)) eqn:Decl; [|discriminate]. split.
      - apply SelectRest.complete. exact (SelectCallRoots.empty_done saved Decl (Local eq_refl) Older).
      - intro Has. exact (False_rect _ (Has Decl)). }
    destruct d as [d|p dst| ]; [|discriminate|discriminate].
    destruct (SelectNamedTarget.accepted _ _ _ _ _ _ _ Built Check) as
      (g & pl & ctx & need & ws & out & Find & Var & Fixed & Limit & Width & Sig & Get & Sep & Classes & Params & Ret & Result & Lower & Alloc & KindOf & Obj & Enough & Budget & Thunk & Spans).
    destruct (SelectNamedSpan.spans_spec os md a name sig args rc d g need ws out Obj Result Spans) as (entry & send & Target & _).
    destruct (scalar_resume os md x rc false target _ (General d) q (Abi.fast_args args) _ (mixed_free rc (Abi.fast_args args) _) Slot Target Code) as [Len Returns].
    fold target in Thunk. rewrite Thunk,orb_true_r in Returns.
    fold (SelectMixedCaller.invoke rc (Abi.fast_args args) target) invoke in Len. rewrite Len in Returns.
    destruct (call_window os md x ord eb b pre group post off op (General d) invoke [] st locals cs (reservation (Abi.fast_args args))
      Built X List Act B E Align Prefix Pick Real ltac:(now rewrite app_nil_r) (or_introl eq_refl)
      ltac:(rewrite Returns; now left) ltac:(rewrite Returns; intros j' [<-|[]]; now left) Placed)
      as (Here & Inside & Suffix & Window & Site).
    rewrite <- Rest in Window,Site. rewrite <- Len in Inside,Suffix,Window,Site.
    assert (Direct : SelectImport.variadic_site md name g).
    { split; [exact Find|]. split; [exact Var|]. exists (fn x),b,res,args. auto. }
    destruct (NamedLink ord eb off op idx (General d) name sig args g eq_refl Decoded Direct) as (Links & Invoke & Getter & Generic & Private).
    pose proof Links as (addr & word & adapter & _ & _ & _ & Cell & Contents).
    destruct (SelectNamedTarget.target os md a w name g pl ctx need ws out Built Unique Find Get
      (ex_intro _ word (conj Cell Contents)) Lower Alloc KindOf)
      as (i & body & Y & Listed & Body & Permit & Read & InCode).
    destruct (entry_forms md true true i g pl ctx Entry (SelectScope.checked_on _ _ _ _ Checks Y eq_refl) (or_introl eq_refl)) as [Ordinary|CheckBody].
    { destruct (entry_spec _ _ _ Ordinary) as (_ & _ & _ & _ & _ & _ & _ & _ & NonVar & _). congruence. }
    destruct (SelectBodyEntry.body_spec _ _ _ CheckBody) as
      (first & bs & im & rs & Blocks & _ & [_ Paid] & _ & Image & _ & _ & _ & _ & _ & _ & _ & _ & _ & Installed & _).
    assert (Nested : local_objects g <> [] -> SelectRuntime.nested md).
    { intro Has. exists (fn x),b,g,res,args. split; [exact Member|]. split; [exact InBlock|].
      split; [exact (nth_error_In _ _ (proj1 (item_facts _ _ Y)))|]. split; [exact Has|]. left. now exists name. }
    destruct (SelectNamedTarget.separate_spec _ Sep) as [Fresh Distinct].
    assert (Found : find_fn ge name = Some (Semantics.Defined g)) by (unfold find_fn; now rewrite (proj1 Env),Find).
    exact (LocalRun.named_to c w md os a mode ge base (start os x) u (fn x) st locals (b_label b) lead rest (b_jump b) cs m fuel d name sig args (SelectLibrary.buffer_args args) g xs first bs
      rc s zs (lowered x) im need ws out body (Item i g pl ctx Entry) Exit Honest
      (ex_intro _ os (conj Built (conj eq_refl Unique))) Built Unique Links Direct Get Test Machine Inv State Neg Skip Member Older Plan Ctx Linked Depth
      SavedLocal Home Given (SelectLibraryRun.buffered _ _ _ _ _ _ _ _ Classes Given) (SelectLibraryRun.same_lines args)
      Limit Sig Enough Budget Spans Len Here Inside Suffix Window (fun m fuel => ex_intro _ x (Site m fuel))
      Found Params Fixed Width Blocks Nested Paid Ret (Fresh _) Distinct Y eq_refl eq_refl Listed Image Lower Alloc Installed Obj Result Body Permit Read InCode Invoke Getter Generic (fun v => Private v _)). }
Qed.
End Calls.
