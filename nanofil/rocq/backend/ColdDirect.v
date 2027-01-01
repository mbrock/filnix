(** A direct call starts with arguments in registers and stack slots.
    After a pointer call the cursor can resume before the caller stores
    the result's [[lower]]. At a getter it instead resumes with a fully
    tracked result and the same loader snapshot. *)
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
From Backend Require JointInvariant JointFamilies JointPolicy NextChoice DirectManifest Joint BufferedOrigin PacketManifest.
From Backend Require BufferedEvent.
From Backend Require JointItems Rows.
From Backend Require LocalLine JointFixed FixedGetter SendCut PushPlan.
From Backend Require Import ImageViews SelectRuntime SelectDriver.
From Backend Require ColdRows ColdRequest ColdChosen ColdSafety SharedExit RemoteActual Frozen ImageEnvironment
  DirectSelect DirectGrants PacketAccessChange ProviderCursor JointCallProof.
From Backend Require ColdLinked ColdCrossing ColdRestart.
From Backend Require ColdEntryHistory.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let E := ColdLinked.framed extra L.
Let shared := ColdCrossing.shared (extra:=extra) raw V providers.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let carries := ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs storage frames gs.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Let cursor i D c := ColdSafety.cursor (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr actual Linked Services (shared i D c) i D c.
Hypothesis Checks : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Dynamic : ColdRows.fixed (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services (JointFamilies.dyn arms).
Hypothesis Getter : ColdRows.getter (extra:=extra) (arms:=arms) raw locate units relocate V providers provide start first T data hs storage frames gs Linked Services.
Hypothesis Other : ColdRows.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first T data hs storage frames gs Linked Services.

(** A cut can hold a complete result, a pending lower, or a call
    that has entered the adapter but has yet to load its arguments. *)
Lemma driver : forall i D c p os, let A := files i in let md := program A in let w := active_world V i D in
  entry i D c BufferedOrigin.ordinary -> carries i BufferedOrigin.ordinary c ->
  ready w md c -> force_pieces (Regs.module_code_allocated md) = Some os ->
  label_pc (code A) (call_label c) = Some p ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
    returns_outside a c -> services m w md c ->
    DirectSelect.starts_here E (ReturnCut.result_by (Gimso.ir_runs E) w (env A)) md (env A) _ _ a m c p.
Proof.
  intros i D c p os A md w Entry Held Ready Built At.
  pose proof Checks as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  pose proof Entry as (_ & _ & _ & Honest & _). fold owner files A w in Honest.
  pose proof (Good i) as (Valid & [Plain Reads] & (out & Build & Listing & Unique) & Env).
  fold owner files A md in Valid,Plain,Reads,Build,Listing,Unique,Env. rewrite Built in Build. injection Build as <-.
  pose proof (proj1 (PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D) c p At) as Pre.
  pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built) as Family.
  set (s := fun _ : func => true). set (ge := env A). set (lo := layout_of md). set (result := ReturnCut.result_by (Gimso.ir_runs E) w ge).
  intros a m Eq Policy O Service. rewrite Listing in At,Unique.
  assert (Typed : forall d l, SelectRuntime.ready w md d -> reached md ge d l -> located_operands lo l).
  { intros d l Ok (fuel & init & initial & Neg & Start & Reach). destruct Env as [Base _].
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
      (SelectTyped.typed_call w md Valid ge d fuel init initial Base Ok Neg Start) l Reach). }
  pose proof (environment_base _ _ _ Env) as Base.
  destruct (DirectFrame.seeded (extra:=extra) L w md os a ge m E s true Valid Plain Reads Built Unique Honest Typed Family Base) as [Seed Run].
  set (normal := inv_by w md os a ge true m).
  set (pending := fun d => inv_at_by w md os a ge true m [d]).
  set (track := fun inv => tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L inv)).
  set (resume := fun d l j v => (exists dest, track (pending dest) d l j v) \/
    track (bridge w md os a ge true (services m w md)) d l j v).
  set (state := fun d l j v => track normal d l j v \/ resume d l j v).
  set (settled := fun d l j v => (track normal d l j v /\ exists y, site os md y l j /\ fam_silent y = false) \/
    resume d l j v).
  set (step := fun inv => run_by m (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (rep os md inv) c false).
  assert (Embed : forall (inv:function_call -> lconfig -> nat -> machine -> Prop) l pc u, (forall last j v, inv c last j v -> state c last j v) ->
    step inv l pc u -> step settled l pc u).
  { intros inv l pc u Into Tree. unfold step in *. eapply settle_by; [|exact Tree].
    intros last j v _ [Y S]. destruct (Into _ _ _ S) as [N|P].
    - destruct (DirectFrame.settle (extra:=extra) L w md os a ge m E Built Typed Valid (SelectRuntime.linked_origins _ _ Honest)
        c last j v (conj Y N)) as (next & Steps & End & y & Site & Active).
      exists next. split; [exact Steps|]. split; [now exists y|]. left. split; [exact End|now exists y].
    - exists last. split; [apply rt_refl|exact (conj Y (or_intror P))]. }
  assert (Carry : forall inv l pc u, (forall last j v, track inv c last j v -> state c last j v) ->
    forall mem, ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) mem -> open_reached E md ge c l ->
    run_by m (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) (region_post mem (rep os md inv)) c false l pc u -> step settled l pc u).
  { intros inv l pc u Into mem H Actual Tree. apply (Embed (track inv) _ _ _ Into).
    exact (track_by a m ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h)
      (Lift.from_memory (extra:=extra) m E _ result ge lo _ os md inv c l pc u w L mem Tree H) I Actual). }
  set (branch := SelectRun.tree a E (policy_of m) FileCall.owned result ge lo c (cuts os md) (rep os md settled)).
  assert (Restart : forall l pc u, reaches m c pc u -> branch (cuts os md pc) l pc u -> branch false l pc u).
  { intros l pc u Prefix Tree. destruct (cuts os md pc) eqn:Cut; [|exact Tree].
    inversion Tree as [l' p' u' [_ State]| | |]; subst.
    apply as_tree. destruct State as [[State [x [Site Active]]]|[[dest [[Trace Pend] [_ Actual]]]|[[Trace Shim] [_ Actual]]]].
    2: { apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
         exact (finish_pointer_by w md os a ge true m c l pc u dest (SelectRuntime.linked_origins _ _ Honest) Pend). }
    2: { apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
         exact (bridge_run w md os a ge true Built m c l pc u Shim). }
    pose proof State as [[Trace Inv] [_ Actual]].
    destruct (JointItems.active_by raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built x (proj1 Site) Active)
      as [Hit|[Ok|[[Ret Local]|[Get|[[Call Cert]|Out]]]]].
    - refine (Embed _ _ _ _ _ (Dynamic i D c os Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State Hit)).
      intros last j v [Done|[_ Pending]]; [now left|now right].
    - exact (Embed (track normal) _ _ _ (fun _ _ _ h => or_introl h) (Run x c l pc u Ok Site Cut Prefix State)).
    - pose proof (return_preserving (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true false Built Unique Typed m
        (SelectRuntime.linked_origins _ _ Honest) Valid Plain Reads Base x c l pc u Ret Site Cut Prefix Inv Actual
        (ImageLibraryLines.plain m _ Local) result (ReturnCut.local_by (Gimso.ir_runs E) w ge)
        (fun why v o Done => ex_intro _ _ (conj Done (fun k _ => ExitHistory.account _ _ _ _ Trace)))) as Back.
      destruct (lc_callers l); [apply Back|]. destruct Back as (after & Pop & Next).
      pose proof (ExitHistory.popped _ _ _ _ _ _ Trace Pop) as After. destruct Next as [Next|[d Next]].
      + exact (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ After Actual Next).
      + exact (Carry (pending d) _ _ _ (fun _ _ _ h => or_intror (or_introl (ex_intro _ d h))) _ After Actual Next).
    - apply (Embed (track normal) _ _ _ (fun _ _ _ h => or_introl h)).
      exact (Getter i D c os Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State (conj Get Held)).
    - apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
      assert (Closed : SelectScope.closed_calls md s = true).
      { rewrite SelectScope.all_functions in Family.
        destruct (proj2 (SelectScope.whole (family_with true true) md) (conj Plain (conj Reads Family))) as (_ & _ & Closed & _). exact Closed. }
      refine (call_preserving (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true true Built Unique Typed Valid s Family
        (ReturnCut.local_by (Gimso.ir_runs E) w ge) m Honest x c l pc u (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) eq_refl) Call Site Cut Prefix Inv _).
      exact (LocalLine.certified files locate units relocate i m x Linked (ltac:(rewrite Policy; reflexivity)) Cert).
    - apply (Embed (track normal) _ _ _ (fun _ _ _ h => or_introl h)). exact (Other i D c os Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State Out). }
  destruct (Seed c p (conj Ready eq_refl) (conj O Service) At) as (fr & st & fuel & Frame & _ & _ & Cut & Init).
  exists (cuts os md),(rep os md settled), (mkLConfig (Located.placed fr st) [] (call_memory c) fuel).
  split; [exact Restart|]. split; [exact (proj2 (proj2 (proj2 Init)))|].
  apply Restart; [unfold reaches; rewrite Policy; exact Pre|]. rewrite Cut. apply SelectRun.leaf.
  split; [exact (proj1 Init)|]. left. split; [exact (proj2 Init)|].
  destruct (proj1 Init) as [x Site]. exists x. split; [exact Site|now apply (DirectFrame.entry md os c fr st fuel x p)].
Qed.

(** At the function label, the machine still has the original argument
    slots. The entry account pays for helpers that run before the first cut. *)
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let result := ReturnCut.result_by (Gimso.ir_runs E) w (env A).
Let route := mode i D BufferedOrigin.ordinary.
Theorem direct p : DirectGrants.guarded_grants files V first locate relocate ->
  entry i D c BufferedOrigin.ordinary -> carries i BufferedOrigin.ordinary c -> ready w (program A) c -> label_pc (code A) (call_label c) = Some p ->
  cursor i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intros Grants Entry Held Ready At. pose proof (proj1 Checks i) as (_ & _ & (os & Build & Listing & _) & _).
  pose proof (JointCallProof.helpers raw locate relocate V providers first) as Helpers.
  pose proof Entry as (_ & _ & _ & _ & Outside & _ & Framed & _).
  pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed.
  pose proof (Helpers i D c Grants Framed (proj1 (proj1 (initial_call _ _ _ Ready))) ltac:(congruence)) as Sites.
  unfold BufferedOrigin.lender in Sites. rewrite Fixed in Sites.
  pose proof (DirectSelect.listing_start E result A route c p os w Listing Outside Sites
    (driver i D c p os Entry Held Ready Build At)) as Run.
  destruct Run as (cut & rep & l & Restart & Actual & Tree).
  destruct (ColdRestart.project extra L _ _ c l Actual) as (fuel & init & s & Neg & (fr & st & Frame & Load & _ & Eq) & Path).
  unfold BufferedOrigin.buffered in Fixed. apply orb_false_iff in Fixed as [Adapter Buffer].
  pose proof (PacketAccessChange.fixed (addr A) E (policy_of route) result (env A) (layout_of (program A)) c cut rep _ _ Ready) as Both.
  apply ProviderCursor.handoff. split.
  - exact (proj1 (PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D) c p At).
  - exists cut,rep,l. unfold cursor,ColdSafety.cursor,shared,ColdCrossing.shared,SharedExit.at_label_by,BufferedOrigin.fixed_buffer. rewrite Buffer,Adapter. split.
    + apply ColdRestart.again. intros m q u Prefix Run. apply (proj1 (Both _ _ _ _)). apply Restart; [exact Prefix|]. now apply (proj2 (Both _ _ _ _)).
    + split; [|apply ColdRestart.forget; exact (proj1 (Both _ _ _ _) Tree)]. exists s. split; [|exact Path].
      exists fr,st,fuel. split; [exact Neg|]. split; [exact Frame|]. now split.
Qed.
End Image.
