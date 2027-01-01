(** A call through a function pointer starts with a check in the IR.
    When the pointer names a function in another file, the check binds
    its name without moving the machine value. Both paths through the
    dispatch must resume at the same source instruction. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import Asm Text Plan Layout EmitInst Emit Regs Fuse Amd64ProcedureLoop
  Amd64Labels Amd64Survives Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Located
  LocatedAllocation SelectLayout SelectDriver SelectWindows SelectDirect SelectReservation
  SelectImportLane SelectImportResult SelectAdapterFrame SelectCopy SelectAccessStep
  SelectLiveness SelectFamilies SelectRoutes SelectInv SelectResult SelectFragment.
From Backend Require SelectFastWindow SelectFastForm SelectFastStep SelectDynamicForm
  SelectIndirectSetup SelectMemoryALU SelectExternal SelectImport SelectSuspended LocatedCuts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The instruction position fixes the return address even before the
    caller knows which entry point the tag comparison will select.
    The result moves must work for every store and memory the callee
    can return. *)
Theorem named os md ge x ord eb off op idx d p sig args size cells need results
    st locals cs pt m fuel n base :
  let lo := layout_of md in let rc := context x in
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let guard := SelectFastWindow.prefix rc (eb_label eb) idx p sig in
  let send := SelectIndirectSetup.fast_send rc (Abi.fast_args args) in
  let pop := reservation (Abi.fast_args args) in
  let result := release pop ++ rfast_result rc Registers (channels_of d) in
  let slow := SelectDynamicForm.slow_lines rc (eb_label eb) idx args d in
  let pc := start os x in let ret := pc + length guard + length send in
  Validate.valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) rc -> action x = Instruction ord eb off op ->
  instruction_at x ord eb off op pt -> fam_dynamic_for true md x = true ->
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  lookup p (view (lo_place lo (fn x)) st) = Some (WPtr (mkPtr base (Fn n))) ->
  function_pointer ge n = Some (mkPtr base (Fn n)) -> find_fn ge n = None ->
  emitted x = (guard ++ send) ++ result ++ slow /\
  forallb (uninterrupted SelectExternal.runtime_name) slow = true /\
  placed_at (output_lines os) pc (emitted x) /\
  (forall h, pc < h < ret -> cuts os md h = false) /\ resume_suffix md os ret /\
  exists b q rest last,
    let call := mkCallSite (b_label b) (binding_of rc d) n args rest (b_jump b) in
    let raw := RawCall (binding_of rc d) (Tmp q) args in
    let here := at_inst (fn x) last locals cs (b_label b) (raw :: rest) (b_jump b) m fuel in
    let resume := resume_frame_at call (lc_frame here) last in
    In b (fn_blocks (fn x)) /\ In raw (b_insts b) /\
    local_path ge lo [] before here /\ only_ghosts st last /\ pending_locals here = pending_locals before /\
    SelectImport.indirect_site ge (config_of lo here) call /\
    SelectSuspended.call_suffix resume /\ channel_exit md os resume cs (finish os x) /\
    forall st' m', let next := resume_at here call m' st' in
      channel_window md os (lc_frame next) cs rc (channels_of d) pop ret /\ site os md x next ret.
Proof.
  intros lo rc before guard send pop result slow pc ret Valid Built Unique X Listed Act At Ok Dec Value GlobalOk Find.
  unfold fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [b|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|]; [|discriminate]. destruct (Abi.call_signature _ _); [|discriminate].
  rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[[[[[[[[[[_ _] _] _] _] _] Source] _] _] _] _] Emitted] Free] Single] _].
  destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
  pose proof (position_lines _ _ _ _ _ Listed _ _ _ Pos) as Placed.
  destruct At as (block & pre & g & post & Block & E & Align & Prefix & Pick & Point & _).
  rewrite B in Block. injection Block as <-.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (q & rest & Tail & Ghost & MemberQ & Real).
  pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & Fast & _). subst op.
  set (op := SelectDynamicForm.dispatch idx d p sig args size cells need results) in *.
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail)
    as (lead & Src & Skip & Rest).
  destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act Fast) as [middle Code].
  unfold SelectFastWindow.invoke in Code. rewrite SelectIndirectSetup.split_send in Code.
  set (done := local_label (rc_cx rc) (eb_label eb) (decimal idx) "done").
  set (extra := ins0 "jmp" [sym done] :: middle ++ [label done]).
  assert (Split : emitted x = (guard ++ send) ++ result ++ extra).
  { unfold guard,send,result,pop,extra,done,rc. rewrite Code. now rewrite <- !app_assoc. }
  destruct (SelectFastWindow.resume_points os md x _ _ _ Split Single) as [Return Returns].
  pose proof Placed as Full. rewrite Split in Full.
  pose proof (SelectFastWindow.jump_label _ _ (guard ++ send) result done middle Unique Full) as Jump.
  rewrite Rest in Real.
  destruct (call_window os md x ord eb b pre g post off op d (guard ++ send) extra st locals cs pop
    Built X Listed Act B E Align Prefix Pick Real Split
    (or_intror (ex_intro _ done (ex_intro _ _ (conj eq_refl Jump)))) Return Returns Placed)
    as (_ & Inside & Suffix & Window & Site).
  rewrite length_app,Nat.add_assoc in Inside,Suffix,Window,Site. rewrite <- Rest in Window,Site.
  split; [exact Slow|]. split; [exact Free|]. split; [exact Placed|]. split; [exact Inside|]. split; [exact Suffix|].
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Pm in Ghost,MemberQ.
  assert (Temps : pm_temps (lo_place lo (fn x)) = function_temps (fn x)) by now rewrite Pm.
  assert (Checked : function_check_res ge (mkPtr base (Fn n)) = Some ok).
  { unfold function_check_res. cbn [ptr_cap]. rewrite GlobalOk. cbn [ptr_addr]. now rewrite Z.eqb_refl. }
  set (raw := RawCall (binding_of rc d) (Tmp q) args).
  destruct (SelectFastStep.function_binding ge lo (fn x) st locals cs (b_label b) (raw::rest) (b_jump b) m fuel q p n base MemberQ
    ltac:(rewrite Temps in MemberQ; intros k InK; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid Member) InK MemberQ))
    Temps Ghost Value Checked) as (last & Bind & Only & Q).
  exists b,q,rest,last. cbv zeta. split; [exact (nth_error_In _ _ B)|].
  split.
  { rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc.
    apply in_or_app. right. apply in_or_app. right. right. left. reflexivity. }
  split.
  { unfold before. rewrite Point,Src,<- app_assoc. cbn [app]. rewrite <- Rest.
    eapply rt_trans; [apply local_locations; exact Skip|exact Bind]. }
  split; [exact Only|]. split.
  { unfold before. rewrite Point,Src,<- app_assoc. cbn [app]. rewrite <- Rest.
    symmetry. apply skip_declarations. exact Skip. }
  split.
  { split; [reflexivity|]. exists q,base. split; [reflexivity|]. split; [|exact (conj GlobalOk (conj Checked Find))].
    change (value_x ge (view (lo_place lo (fn x)) last) F (Tmp q) = Some (WPtr (mkPtr base (Fn n)))).
    unfold value_x. now rewrite Q. }
  split.
  { exists b,(flat_map source pre ++ lead ++ [Let q F CheckFunction [Tmp p]]),raw,rest.
    split; [exact (nth_error_In _ _ B)|]. split; [|now split].
    rewrite (proj1 (proj2 (proj2 Align))),flat_map_app. cbn [flat_map]. rewrite Src,<- !app_assoc. cbn [app]. now rewrite Rest. }
  split.
  { destruct (call_successor os md x ord eb b pre g post off op X Listed Act B E Align Prefix Pick Real) as [Next More].
    left. split; [exact Next|]. intros store mem ticks. apply More; [reflexivity|]. cbn. now rewrite Rest. }
  intros st' m'. split; [|exact (Site m' fuel)].
  destruct Window as (W & I & D). split; [exact W|]. split; [exact I|exact D].
Qed.
