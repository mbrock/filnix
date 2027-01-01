(** A function that received its arguments in a packet can call through
    a pointer. If the check succeeds, the owner table tells the caller
    whether the function belongs to its own file, another compiled file
    or a library. The image proof also covers a failed check. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Values.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Joint JointFamilies MixedCalls LocalSafety PointerFixedJoin PacketPointer PacketPointerRows Indirect
  PacketLocalJoin PacketCross PacketOutside DirectManifest NextChoice Ownership Resolution Placement ImageBuild PacketManifest DirectEntry
  ImageEnvironment FixedActivation SelectReturn ImageExtended PacketRoot BufferedOrigin DirectBuild
  DirectGrants PrivateHeap JointBuildFacts MarkRoute LocalNested JointRoot PointerImage.
From Backend Require PacketPointerSegment PacketFixed PointerLocal PointerBinding JointOpen AdapterComplete JointInvariant
  RemoteJoint RemoteConsumer SharedExit JointStart JointAdapter JointCallProof SendCut StackWindow.

Section Image.
Context {extra : list Values.ptr}.

(** The loader and runtime supply the same entry facts as for a named
    call. The pointer test also needs the function objects and library
    services for the sites it accepts. *)
Theorem supplied_image_at_label :
  forall T base source listing points count
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide marks start first
    (pointer : JointFamilies.test count) (abort : Indirect.decoder),
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start in
  let arms := MixedCalls.arms raw units relocate V providers pointer abort in
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  Joint.checked_with raw units V providers locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  LocalSafety.words raw units relocate V providers ->
  Indirect.requires_roots raw locate V providers extra marks abort pointer ->
  ImageEnvironment.library_sound T H -> direct_services files locate V ->
  honest W (rt (files start)) -> FixedActivation.admission W (files start) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W (BufferedOrigin.lender first) ->
  DirectBuild.stack_contract T H (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  PrivateHeap.registered extra (call_memory first) ->
  Joint.LocalRoot raw V providers start first -> Joint.PacketLoad raw V providers locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first pointer abort
    raw owner files L locate units relocate W arms Resolve Place Providers Inventory Checked Words Need Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Load Runtime Supply.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (MixedCalls.conditions raw locate units relocate V providers library provide marks pointer abort Need (conj Good Checked)) as Conditions.
  pose proof Conditions as (_ & _ & Routed & _).
  pose proof (MarkRoute.protected raw locate units relocate V providers library provide marks _ (JointFamilies.local arms) Routed) as Protect.
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (Early : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|exact I]. }
  assert (Packets : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
    forall linked services i D kind, PacketPointer.instruction (extra:=extra) (arms:=arms)
      raw locate units relocate V providers marks start first linked services i D kind).
  { intros G linked services i D kind. destruct kind.
    - exact (PacketLocalJoin.instruction raw locate units relocate V providers library provide marks start first G linked services i D).
    - exact (PacketCross.instruction raw locate units relocate V providers library provide marks start first G linked services i D).
    - exact (PacketOutside.outside raw locate units relocate V providers library provide marks start first G linked services i D). }
  pose proof (PacketPointerRows.both (extra:=extra) (arms:=arms) raw locate units relocate V providers
    library provide marks start first Packets Early) as Handlers.
  destruct (MixedCalls.combine raw locate units relocate V providers library provide marks pointer abort Need (conj Good Checked) start first Words
    (fun linked services => conj (PointerFixedJoin.fixed raw locate units relocate V providers library provide marks start first Early linked services)
      (Handlers linked services))) as (_ & Dynamic & Resume).
  exact (PointerImage.supplied_image_at_label (extra:=extra) T base source listing points count Accepted choose H unit_at patches pairs V providers
    library provide marks start first arms (Resume Early) Dynamic Resolve Place Providers Inventory Conditions Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Load Runtime Supply).
Qed.

(** The first call has no suspended caller. Each later crossing needs
    a handler for every possible account of that machine step. The
    handler can use the selector for ordinary bindings and fixed packets.
    A converted variadic packet must justify its own return. *)
Theorem portable_image_at_label :
  forall T base source listing points count
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide marks start first
    (pointer : JointFamilies.test count) (abort : Indirect.decoder) shared,
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start in
  let arms := MixedCalls.arms raw units relocate V providers pointer abort in
  let portable := RemoteConsumer.portable (extra:=extra) raw V providers in
  let exit := SharedExit.at_label (extra:=extra) raw V providers in
  let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first in
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  JointFamilies.checked_calls arms raw locate units relocate V providers library provide marks ->
  MarkRoute.routed raw V providers marks (JointFamilies.dyn arms) ->
  LocalSafety.words raw units relocate V providers ->
  PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first ->
  (forall i os x, pointer i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first) ->
  (forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
    (PacketLocalJoin.mixed raw locate V providers marks i) (fun t _ x => PointerLocal.loaded raw V providers t i x)
    (PacketPointerRows.grant (extra:=extra) (arms:=arms) raw locate V providers shared i)) ->
  ImageEnvironment.library_sound T H -> forall services : direct_services files locate V,
  honest W (rt (files start)) -> FixedActivation.admission W (files start) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W (BufferedOrigin.lender first) ->
  DirectBuild.stack_contract T H (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  PrivateHeap.registered extra (call_memory first) ->
  Joint.LocalRoot raw V providers start first -> Joint.PacketLoad raw V providers locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  (forall linked : image_linked files locate units relocate,
    (forall rest i D c how p, PointerBinding.valid c how -> entry i D c how ->
      JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how ->
      Amd64ProcedureLoop.label_pc (code (files i)) (call_label c) = Some p ->
      RemoteJoint.body (extra:=extra) pointer raw locate units relocate V providers start first linked services exit rest i D c how p (call_machine c)) ->
    RemoteJoint.Every (extra:=extra) pointer raw locate units relocate V providers start first linked services exit) ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first pointer abort shared
    raw owner files L locate units relocate W arms portable exit entry Resolve Place Providers Inventory Checked Routed Words Checks Child Current
    Library Services Honest Fixed Outside Globals Space Maps Loans Roots Reserve Load Runtime Supply Every.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  assert (Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|].
    split; [exact (LocalNested.next_targets files owner Good (fun _ => eq_refl))|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Checked|]. split; [exact Routed|]. split; [exact Load|]. split; [exact Runtime|]. intros; reflexivity. }
  pose proof (PointerFixedJoin.portable (extra:=extra) (arms:=arms) raw locate units relocate V providers
    library provide marks start first Linked Services shared Named Checks Child Current) as Pointer.
  pose proof (MixedCalls.direct (extra:=extra) raw locate units relocate V providers library provide marks pointer abort start first
    Words Named Linked Services Loans Supply Pointer) as Direct.
  assert (Cases := JointOpen.cases_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
    start first Linked Services portable (AdapterComplete.rows (extra:=extra)) Named
    (fun _ _ _ _ _ _ Exit => Exit (fun _ => eq_refl))
    ltac:(intros i D c p n u accept; apply (RemoteConsumer.unchanged (extra:=extra) raw locate units relocate V providers
      start first arms i D BufferedOrigin.ordinary c p); discriminate)).
  pose proof (MixedCalls.standard (extra:=extra) raw locate units relocate V providers library provide marks pointer abort start first Words
    shared Named Checks Child Current Linked Services Loans Supply (JointCallProof.helpers raw locate relocate V providers first) Cases Direct) as Select.
  refine (RemoteJoint.safe (extra:=extra) pointer raw locate units relocate V providers start first Linked Services exit Good
    (fun i => proj1 (DirectBuild.on_helpers T H (BufferedOrigin.lender first) (Ownership.number count i)) Maps)
    (StackWindow.physical_initial _ _ _ Fixed) _ (Every Linked Select)).
  intros p At. pose proof (JointAdapter.initial (extra:=extra) raw locate units relocate V providers start first Reserve Fixed Globals p At) as Init.
  destruct (JointStart.enter (extra:=extra) raw locate units relocate V providers start first Fixed Honest Outside Returns Space Roots p Init) as [Entry Finish].
  left. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 Init)))|].
  exact (Select nil start (registered_frame W) first BufferedOrigin.ordinary p (fun _ => eq_refl) Entry Finish At).
Qed.
End Image.
