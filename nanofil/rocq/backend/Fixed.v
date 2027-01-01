(** A fixed function can execute ordinary instructions, call another
    function or return to its caller. We reduce the proof for the
    entire body to a rule for its external calls. *)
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
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let actual := PushPlan.actual (extra:=extra) raw V providers.
Let pointer := JointFamilies.ptr arms.
Let mode evidence := SendCut.mode (extra:=extra) raw V providers pointer locate units relocate start first evidence Linked Services.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let choose := Joint.choose_route raw units V providers locate relocate library marks.
Definition external_by evidence := forall i D c os, let A := files i in let md := program A in let ge := env A in
  let w := ImageViews.active_world V i D in
  entry i D c BufferedOrigin.ordinary -> SelectRuntime.ready w md c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of m = policy_of (mode evidence i D BufferedOrigin.ordinary) ->
    forall x l pc u, site os md x l pc -> cuts os md pc = true -> reaches m c pc u ->
    tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) c l pc u ->
    (choose i x <> Joint.internal /\ choose i x <> Joint.reject /\ resumes os md x = []) ->
    run_by m (OutsideStep:=E) FileCall.owned (ReturnCut.result (extra:=extra) L w ge) ge (layout_of md) (cuts os md)
      (rep os md (tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)))) c false l pc u.
Definition External := external_by actual.

(** The ordinary body keeps its frame when it calls a getter. The
    policy must accept that visit without asking for a child packet. *)
Theorem fixed_by evidence :
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  Rows.fixed_by (extra:=extra) pointer raw locate units relocate V providers start first Linked Services evidence (JointFamilies.dyn arms) ->
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  (forall i D c p n u accept, let line := ins0 "call" [plt (DirectProvider.sym_of n)] in
    JointInvariant.request (extra:=extra) pointer raw locate units relocate V providers start first i D BufferedOrigin.ordinary c p line u accept ->
    SelectRun.request (policy_of (mode evidence i D BufferedOrigin.ordinary)) c p line u accept) ->
  external_by evidence -> JointFixed.driver_by (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first Linked Services evidence.
Proof.
  intros (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _) Supply Dynamic Offer Getter Other i D c p os A md w Entry Ready Built At.
  pose proof Entry as (Called & _ & Source & Honest & _ & _ & Framed & _). fold A w in Honest.
  pose proof (proj1 (Supply i D c _ Called Framed (proj1 Source))) as Provide.
  unfold BufferedOrigin.lender in Provide. rewrite (BufferedEvent.fixed _ _ _ Ready) in Provide.
  pose proof (Good i) as (Valid & [Plain Reads] & (out & Build & Listing & Unique) & Env).
  fold A md in Valid,Plain,Reads,Build,Listing,Unique,Env. rewrite Built in Build. injection Build as <-.
  pose proof (proj1 (PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D) c p At) as Pre.
  pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built) as Family.
  set (s := fun _ : func => true). set (ge := env A). set (lo := layout_of md). set (result := ReturnCut.result (extra:=extra) L w ge).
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
    forall mem, ExitHistory.trace w E (call_memory c) mem -> open_reached E md ge c l ->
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
        (ImageLibraryLines.plain m _ Local) result (ReturnCut.local (extra:=extra) L w ge)
        (fun why v o Done => ex_intro _ _ (conj Done (fun k _ => ExitHistory.account _ _ _ _ Trace)))) as Back.
      destruct (lc_callers l); [apply Back|]. destruct Back as (after & Pop & Next).
      pose proof (ExitHistory.popped _ _ _ _ _ _ Trace Pop) as After. destruct Next as [Next|[d Next]].
      + exact (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ After Actual Next).
      + exact (Carry (pending d) _ _ _ (fun _ _ _ h => or_intror (or_introl (ex_intro _ d h))) _ After Actual Next).
    - apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
      assert (Visit : forall j n dst q v accept, DirectPolicy.visiting files locate relocate V i D c j n dst q v accept ->
        SelectRun.request (policy_of m) c j (ins0 "call" [plt (DirectProvider.sym_of n)]) v accept).
      { rewrite Policy. intros j n dst q v accept Ask.
        apply (Getter i D c j n v accept).
        exact (FixedGetter.visit (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first i D c j n dst q v accept Offer Ready Ask). }
      exact (FixedGetter.run (E:=E) (result:=result) files locate units relocate V i D (provide i) os a m c x l pc u Linked (Services i)
        Valid Built Listing Unique Env Honest Ready (f_equal SelectRun.leaves Policy) Visit Provide Get Site Cut Prefix Inv).
    - apply (Carry normal _ _ _ (fun _ _ _ h => or_introl h) _ Trace Actual).
      assert (Closed : SelectScope.closed_calls md s = true).
      { rewrite SelectScope.all_functions in Family.
        destruct (proj2 (SelectScope.whole (family_with true true) md) (conj Plain (conj Reads Family))) as (_ & _ & Closed & _). exact Closed. }
      refine (call_preserving (OutsideStep:=E) w md os a ge (fun _ _ _ => false) true true Built Unique Typed Valid s Family
        (ReturnCut.local (extra:=extra) L w ge) m Honest x c l pc u (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) eq_refl) Call Site Cut Prefix Inv _).
      exact (LocalLine.certified files locate units relocate i m x Linked (ltac:(rewrite Policy; reflexivity)) Cert).
    - apply (Embed (track normal) _ _ _ (fun _ _ _ h => or_introl h)). exact (Other i D c os Entry Ready Built a m Eq Policy x l pc u Site Cut Prefix State Out). }
  destruct (Seed c p (conj Ready eq_refl) (conj O Service) At) as (fr & st & fuel & Frame & _ & _ & Cut & Init).
  exists (cuts os md),(rep os md settled), (mkLConfig (Located.placed fr st) [] (call_memory c) fuel).
  split; [exact Restart|]. split; [exact (proj2 (proj2 (proj2 Init)))|].
  apply Restart; [unfold reaches; rewrite Policy; exact Pre|]. rewrite Cut. apply SelectRun.leaf.
  split; [exact (proj1 Init)|]. left. split; [exact (proj2 Init)|].
  destruct (proj1 Init) as [x Site]. exists x. split; [exact Site|now apply (DirectFrame.entry md os c fr st fuel x p)].
Qed.
Theorem fixed : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
  Rows.fixed (extra:=extra) pointer raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) ->
  JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  External -> JointFixed.Driver (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first Linked Services.
Proof.
  intros G Dynamic Offer. pose proof G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Supply & _).
  exact (fixed_by actual (SendCut.named_before raw V providers locate units relocate library provide marks start first
    (JointFamilies.before_rows arms _ _ _ _ _ _ _ _ _ _ _ G)) Supply Dynamic Offer (fun _ _ _ _ _ _ _ ask => ask)).
Qed.
End Image.
End PrivateRoots.
