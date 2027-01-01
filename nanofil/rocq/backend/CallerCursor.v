(** A pointer call can reach the same instruction with a result still waiting for its lower bound. The
    caller finishes that result before it starts another call. *)

From Backend Require ColdRequest PointerMode Rows PointerFrames PointerEdge ColdPointerCut PointerChild.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Plan Layout Regs Amd64File Amd64AuditCompiler Located SelectRep
  SelectDriver SelectRuntime SelectInv SelectImportLane SelectRouting SelectCrossEdge FunctionImage
  ImageViews Text SelectReturn SelectTrack SelectFamilies SelectWindows.
From Backend Require BufferedOrigin Lift DirectManifest NextChoice JointFamilies JointInvariant
  LibraryOffer Amd64Compiled SelectDynamicForm SelectFastWindow Sites CallerBranches ReturnCut.
From Backend Require SendCut PacketFixed PointerLocal Indirect RemoteSite.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Hypothesis Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks root first.
Variable evidence : @SendCut.evidence count.
Hypothesis Reports : PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Variable shared : Z -> option string.
Hypothesis Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers root first shared.
Hypothesis Supply : CallerBranches.current (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers marks i D shared.
Hypothesis Runtime : forall os x, ptr i os x = true -> PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D BufferedOrigin.ordinary).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem item c os (a:addresses (rt A) (output_lines os)) (route:routing a) x l pc u :
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c BufferedOrigin.ordinary ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os ->
  SelectDriver.site os md x l pc -> cuts os md pc = true -> SelectRouting.reaches route c pc u ->
  tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) c l pc u ->
  ptr i os x = true ->
  (exists ord eb off op idx d p sig args size cells need results parent n lw g,
    pc = start os x /\ SelectDriver.action x = Instruction ord eb off op /\
    instruction_at x ord eb off op (lf_at (lc_frame l)) /\
    SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) /\
    frame_ready l /\ active_frame w md os a c parent l u /\ pair_input (context x) parent u (Tmp p) lw lw /\
    Term.lookup p (view (lo_place lo (fn x)) (lf_store (lc_frame l))) = Some (WPtr (mkPtr lw (Fn n))) /\
    function_lower w n = Some lw /\ function_pointer ge n = Some (mkPtr lw (Fn n)) /\
    DirectManifest.owner providers n = Some i /\ find_fn ge n = Some (Semantics.Defined g) /\
    find_direct n md = Some (Semantics.Defined g) /\
    SelectDynamicForm.path_facts md sig args (Abi.result_ret (binding_of (context x) d)) n g /\
    fam_dynamic_for true md x = true /\ PointerLocal.entries raw V providers i n lw g sig D /\
    PointerLocal.private raw V providers i n g args) \/
  run_by route (OutsideStep:=E) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs E) w ge) ge lo (cuts os md)
    (rep os md (fun d last h v =>
      tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true route)) d last h v \/
      ptr i os x = true /\ exists dest,
        tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true route [dest])) d last h v)) c false l pc u.
Proof.
  intros Listing Policy Called Built (X & Fn & Listed & Match) Cut Machine Tracked On.
  pose proof Gates as (All & _ & _ & _ & View & _).
  destruct (Supply os x Built X On) as (T & row & outside & Reg & _ & Check & _).
  pose proof (proj1 (RemoteSite.inventory_by raw V providers locate marks T i row outside os x Reg Check)) as Ok.
  unfold fam_dynamic_for,SelectDynamicForm.admits in Ok.
  destruct (SelectDriver.action x) as [| |ord eb off op| |] eqn:Act; try discriminate.
  destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx d] p] sig] args] size] cells] need] results]|] eqn:Dec; [|discriminate].
  unfold matches in Match. rewrite Act in Match.
  pose proof Tracked as [[Trace Inv] [_ Actual]]. pose proof Inv as [_ _ _ _ _ _ Phase _ _ _ _].
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [parent State] Start|l pc u caller dest Resume [Frame (pop & Size & Window & Pending)] _|].
  4: { contradiction. }
  { unfold call_frame in Fr. destruct (List.length (call_arguments inner) <? List.length (fn_params (call_function inner)))%nat; [discriminate|].
    destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func (call_function inner)). }
  2: { right. pose proof Called as (_ & _ & _ & Honest & _).
       set (result := ReturnCut.result_by (Gimso.ir_runs E) w ge).
       pose proof (finish_pending_preserving (OutsideStep:=E) (result:=result) w md os a ge true route c l pc u caller dest pop
         (linked_origins _ _ Honest) Inv Frame Size Window Pending) as Run.
       pose proof (Lift.lift route E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Trace) as Next.
       eapply settle_by; [|exact (track_by a route ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h) Next I Actual)].
       intros last h v _ [Y H]. exists last. exact (conj (rt_refl _ _ _) (conj Y (or_introl H))). }
  destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & _).
  cbn [lc_frame lf_fn lf_doomed lf_at] in Fn,Match,Doom. subst f doom.
  destruct pt as [|label0 [pred|]|]; try contradiction. destruct Match as [[-> At]|[Bad _]].
  2: { pose proof (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (Form & HasFast & _). subst op.
       destruct (SelectFastWindow.emitted_fast _ _ _ _ _ _ _ _ _ _ _ _ _ Act HasFast) as [middle Code].
       set (done := local_label (rc_cx (context x)) (eb_label eb) (decimal idx) "done") in *.
       exfalso. refine (SelectFastWindow.trailing_label os md x pc
         (SelectFastWindow.invoke (context x) (eb_label eb) idx p sig args ++
          rfast_result (context x) Plan.Registers (channels_of d) ++ ins0 "jmp" [sym done] :: middle) done Built X Start _ Bad).
       rewrite Code,<- !app_assoc. reflexivity. }
  destruct (All i) as (_ & _ & (out & Build & Lines & Unique) & _).
  change (Amd64Compiled.force_pieces (module_code_allocated md) = Some out) in Build. rewrite Built in Build. injection Build as <-.
  rewrite Lines in Unique.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  destruct (CallerBranches.active raw locate units relocate V providers library provide marks root first Gates Checks evidence Reports OrdinaryExit Linked Services i D shared Replies Supply Runtime
    (ReturnCut.local_by (Gimso.ir_runs E) w ge) os a route c x ord eb off op idx d p sig args size cells need results st locals cs _ m fuel parent u
    Listing Policy Called Laws Built Unique X Listed Act At Dec On Tracked Control State Machine) as [(n & lw & g & Rest)|Run]; [|now right].
  left. exists ord,eb,off,op,idx,d,p,sig,args,size,cells,need,results,parent,n,lw,g.
  exact (conj eq_refl (conj eq_refl (conj At (conj Dec (conj Control (conj State Rest)))))).
Qed.
End Run.
