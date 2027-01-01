(** A function that received its arguments in a packet can call through
    a pointer. The image proof covers a failed check, a call to another
    compiled file and a call to a library. The caller still needs a rule
    for a target in its own file. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Values.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Joint JointFamilies MixedCalls LocalSafety PointerFixedJoin PacketPointer PacketPointerRows Indirect
  PacketCross PacketOutside DirectManifest NextChoice Ownership Resolution Placement ImageBuild PacketManifest DirectEntry
  ImageEnvironment FixedActivation SelectReturn ImageExtended PacketRoot BufferedOrigin DirectBuild
  DirectGrants PrivateHeap JointBuildFacts MarkRoute LocalNested JointRoot PointerImage.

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
  (JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
   forall linked services i D, PacketPointer.instruction (extra:=extra) (arms:=arms)
     raw locate units relocate V providers marks start first linked services i D PacketPointer.same) ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first pointer abort
    raw owner files L locate units relocate W arms Resolve Place Providers Inventory Checked Words Need Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Load Runtime Supply Same.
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
    - exact (Same G linked services i D).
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
End Image.
