(** The first service call starts at an ordinary function check. The
    comparison reads the tag of that function. A mismatch selects the
    generic entry, whose read needs the packet at this very call. *)
From Stdlib Require Import String List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine ExternalMachine.
From Backend Require Import Asm Text Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64Labels Amd64StaticUsesLines Amd64ProcedureLoop Amd64LoopGuard
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectCall SelectDriver SelectRuntime
  SelectInv SelectRetained SelectProjection SelectFramedSafety SelectImport SelectImportLane SelectRouting
  EmitInst SelectReturn SelectImportResult SelectCompare SelectFastSetup SelectLiveness ServiceRequest.
From Backend Require SelectTrack SelectCrossEdge OpaqueLoader.
From Backend Require ServiceReply ServiceDispatch ServiceBoundary ServiceReach SelectFamilies SelectWindows
  SelectDynamicForm SelectGenericSetup SelectGenericSend OpaqueSite OpaqueService PrivateHeap ExitHistory
  SharedExit BufferedOrigin PacketRoot ServiceGuard ServiceBranch ServiceSetup SelectRun SelectDirect
  OpaqueRoute OpaqueMachine OpenLocated OpenReplay ServiceReplay ServiceOld ServiceTyped ServiceLink ServiceCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Prefix.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Local Abbreviation E := (LinkedIR.E_link_roots extra L).

(** Before the first service the log is empty. A named call must have
    both receipts on the same edge, even if two different executions
    could have reached the same cursor. *)
Definition paid : OpenIR.effect := fun ge s xs m o t => E ge s xs m o t /\ LinkedIR.boundary s m o t.

Lemma prefix md ge c l : OpenLocated.open_reached paid md ge c l ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c l.
Proof.
  intros (fuel & init & first & Neg & Start & Path).
  exists fuel,init,first. split; [exact Neg|]. split; [exact Start|]. clear Start.
  induction Path as [a b Move|a|a b d Left IH Right More].
  - apply rt_step. exists None.
    destruct Move as [l next Step|l s xs o t e s0 s1 s2 lf pm ir Lose Site Args [Run Bound] Bind During Write].
    + now apply OpenLocated.located_core.
    + refine (OpenLocated.located_import _ _ _ _ _ _ _ _ _ _ _ _ Lose Site Args _ Bind During Write).
      exists []. split; [apply (ServiceOld.empty_link extra svc L); exact Run|exact Bound].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma replay md ge c l : OpenReplay.open_replay E md ge c l ->
  ServiceReplay.replay extra svc (ServiceLink.linked extra svc L) md ge c l.
Proof.
  intros (Fit & Empty & Old). split; [exact Fit|]. split; [exact Empty|]. intro Checked.
  destruct (Old Checked) as (state & fuel & init & first & Start & Path & Inv & Valid).
  exists state,fuel,init,first,[]. split; [exact Start|]. split; [|now split].
  now apply (ServiceOld.empty_path extra svc _ _ (ServiceOld.empty_link extra svc L)).
Qed.

Lemma trace w m t : ExitHistory.trace w E m t -> ExitHistory.trace w (ServiceBoundary.effect extra svc L) m t.
Proof.
  induction 1.
  - constructor.
  - eapply ExitHistory.same; eassumption.
  - eapply ExitHistory.local; eassumption.
  - eapply ExitHistory.grant; eassumption.
  - eapply ExitHistory.freed; eassumption.
  - eapply ExitHistory.popped; eassumption.
  - match goal with A : LinkedIR.accepted _ _ _ _ _ _ _ |- _ => destruct A as [Run Bound] end.
    eapply ExitHistory.returned; [exact IHtrace| |eassumption].
    split; [exists []; apply (ServiceOld.empty_link extra svc L); exact Run|exact Bound].
  - eapply ExitHistory.copied; eassumption.
Qed.
End Prefix.

(** At the first call a local prefix supplies both ordinary witnesses
    directly. No preceding named call needs a receipt in this case. *)
Lemma local extra L w md ge c l names : program_ok md ge -> ready w md c ->
  reached_by (local_path ge (layout_of md) names) md c l ->
  OpenLocated.open_reached (paid extra L) md ge c l /\
  OpenReplay.open_replay (LinkedIR.E_link_roots extra L) md ge c l.
Proof.
  intros (V & P & D & Env) Ready (n & init & first & Neg & Start & Path). split.
  - exists n,init,first. split; [exact Neg|]. split; [exact Start|].
    exact (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Path)).
  - pose proof (OpenReplay.open_replay_start (LinkedIR.E_link_roots extra L) w md ge c n init first V P D Ready Start) as Old.
    clear Start. revert Old. induction Path as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
    intro Old. refine (OpenReplay.open_replay_member _ _ _ _ _ _ V P D Env
      (proj1 (proj1 (ready_at _ _ _ Ready))) Old (OpenLocated.located_core _ _ _ _ _ Step) _ _ _).
    + exact (Identity.persists_same _ _ Same).
    + rewrite Same. exact (proj1 Old).
    + rewrite Same. exact (proj1 (proj2 Old)).
Qed.

(** The initial tag determines which entry the loader must resolve.
    On a mismatch the runtime keeps that tag and the generic entry
    available in every machine that represents the caller's memory. *)
Lemma loaded {count} (files:Fin.t count -> SelectCrossEdge.file) locate i initial expected w ge q sig key :
  let a := SelectCrossEdge.addr (files i) in let b := base q in
  let tag := read_at S64 (bytes initial) (b+16) in
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true ->
  expected b 8 = Some key -> OpaqueSite.runtime a w initial -> In b (ge_opaque ge) -> tag <> sig ->
  outside_function w b -> Abi.call_signature (dest q) (args q) = Some sig -> ServiceSetup.selected a w q sig tag key.
Proof.
  intros a b tag Check Key Runtime Member Miss Outside Sig.
  destruct (OpaqueLoader.sound files locate i initial expected _ _ _ _ _ Check Member Sig)
    as (t & k & Tag & Want & Entry & _).
  assert (Eq : tag = t) by exact (proj2 Tag). rewrite <- Eq in Want,Tag,Entry.
  unfold OpaqueRoute.offset in Want. apply Z.eqb_neq in Miss. rewrite Miss,Key in Want. injection Want as <-.
  intros u mem H. exact (Runtime _ Outside u mem H tag sig key Tag Entry).
Qed.

(** The guard binds a ghost and saves the checked address. Its machine
    state changes, but the caller keeps the same allocation history.
    The continuation after the reply uses only ordinary ownership. *)
Theorem generic extra svc L w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a)
    c st locals m fuel q b u x ord eb off op idx dst p sig size cells need results tag y leaf :
  let f := fn x in let rc := context x in let s := call_machine c in let lo := layout_of md in
  let check := Let (operand q) F CheckFunction [Tmp p] in let raw := code q :: rest q in
  let l := cursor f st locals [] (label q) (check :: raw) (branch q) m fuel in
  let lower := cursor f (ServiceGuard.checked_store st q) locals [] (label q) raw (branch q) m fuel in
  let pc := start os x in let lab := local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic" in
  let E := ServiceBoundary.effect extra svc L in
  let result := SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c in
  let owned := fun d mem v addr n r => FileCall.owned d mem v addr n r \/
    (d = c /\ mem = m /\ ((reaches route c (S (pc + List.length (guard_lines rc p))) v /\
      OpaqueMachine.tag_access (base q) addr n r) \/
      exists first, let next := lower in
        local_path ge lo [] l next /\ label_pc (output_lines os) lab = Some first /\
        ServiceBranch.eligible extra svc L w md os a ge route (base q) b c next q
          (first + List.length (SelectGenericSetup.setup rc (args q)))%nat v /\
        OpaqueSite.request_read ge lo next (config_of lo next) q v addr n r)) in
  inv_by w md os a ge true route c l pc u -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) m ->
  OpenLocated.open_reached (paid extra L) md ge c l -> OpenReplay.open_replay (LinkedIR.E_link_roots extra L) md ge c l ->
  honest w rt -> frame_ready l -> active_frame w md os a c s l u -> reaches route c pc u ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
    PrivateHeap.registered extra m /\ InitialCaps.sources_ok ge (actual q) m) ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) pc (emitted x) ->
  (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = check :: raw) ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer (base q))) -> In (base q) (ge_opaque ge) ->
  tag <> sig ->
  (outside_function w (base q) -> Abi.call_signature (dest q) (args q) = Some sig ->
    ServiceSetup.selected a w q sig tag (symbol_name b)) ->
  evaluated ge (config_of lo lower) q ->
  ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) (symbol_name b) ->
  ServiceBranch.supplies extra svc L w md os a ge route (base q) b ->
  SelectFamilies.fam_return y = true ->
  SelectDriver.site os md y (resume_at l (continuation l q) m st) (SelectWindows.finish os x) ->
  stays_on route (emitted y) -> BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  run_by route (OutsideStep:=E) owned result ge lo (cuts os md)
    (fun _ z j t => exists o mem e, local_path ge lo [] l lower /\
      OpaqueService.returns extra svc ge (config_of lo lower) (reply q o mem) e /\
      exists next, OpaqueService.lstep_with extra E svc ge lo (Some (reply q o mem)) z next /\
        run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md) leaf c false next j t)
    c false l pc u.
Proof.
  intros f rc s lo check raw l lower pc lab E result owned
    [Ready Outside Origin Path _ Back _ Roots Program Live Bank] Trace Prior Replay Honest Control State Reach Laws
    Built Unique Item Act Dec Ok Res Placed Suffix Input Registered Miss Link Args Route Rule Ret Site On Fixed Adapter.
  refine (ServiceGuard.generic (result:=result) (OutsideStep:=E) owned (fun _ _ _ _ _ _ H => or_introl H)
    w md os a ge route c st locals m fuel q u x ord eb off op idx dst p sig size cells need results tag _
    Program Honest Ready Path State Back Roots Live Reach Built Unique Item Act Dec Ok Res Placed Suffix Input Registered Miss _ _ _).
  - intros _ _ v addr n r At Read. right. split; [reflexivity|]. split; [reflexivity|]. left. now split.
  - intros Out Sig v Rep. exact (proj1 (Link Out Sig v m Rep)).
  - intros first z next Steps Lower Label Arrive Active Mapped Resident Alive Word Out Header Tag.
    assert (Frame : frame_ready next).
    { destruct Control as (_ & Locals & Neg & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Neg|intros; discriminate]. }
    assert (Cut : ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c next pc z).
    { constructor; [exact Ready|exact Outside|exact Origin| | |exact Mapped| |exact Resident|exact Program|exact Alive|exact Bank].
      - apply (prefix extra svc L). eapply SelectTrack.extend_run; [exact Prior|].
        exact (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps)).
      - exact (ServiceCut.replay_local extra svc L md ge c l next [] Program (proj1 (proj1 (ready_at _ _ _ Ready)))
          (replay extra svc L md ge c l Replay) Steps).
      - apply running; [exact Frame|now exists s|now exists x]. }
    pose proof (ServiceBranch.generic extra svc L w md os a ge route c next q b s z pc x ord eb off op idx dst p sig
      size cells need results first tag y leaf Cut (trace extra svc L w _ _ Trace) Honest Frame Active eq_refl Arrive Laws
      Built Unique Item eq_refl Act Dec Ok Res Placed Suffix Label Lower Args Word Header Miss (Link Out) Route Rule Ret Site On Fixed Adapter) as Run.
    eapply ServiceDispatch.lift; [| |exact Run].
    + intros d mem v addr n r [Old|[-> [-> [[Prep [Packet [At Chosen]]] Read]]]]; [now left|].
      right. split; [reflexivity|]. split; [reflexivity|]. right. exists first.
      split; [exact Steps|]. split; [exact Label|]. split; [|exact Read].
      split; [reflexivity|]. split; [exact Lower|]. split; [exact Args|]. split; [exact At|].
      exists x,ord,eb,off,op,idx,dst,p,sig,size,cells,need,results,first,tag,s,z,pc.
      pose proof (proj1 (OpaqueRoute.emitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec)) as Fast.
      repeat first [assumption | reflexivity | split].
    + intros cfg j t (o & mem & e & Return & Tail). exists o,mem,e. exact (conj Steps (conj Return Tail)).
Qed.
