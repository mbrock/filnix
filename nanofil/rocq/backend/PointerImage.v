(** This assembly lemma separates the caller's work from the proof
    of each crossing. It still requires the fixed adapter rows and
    the selected instruction rows for all three caller bindings.
    The published image theorem keeps pointer selection disabled. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution LocalNested SelectReturn.
From Backend Require LinkedSafety JointFamilies JointRoot JointBuildFacts MarkRoute JointAssembly JointOpen AdapterComplete
  FixedActivation BufferedOrigin ImageBuild Placement PacketManifest DirectEntry ImageEnvironment PacketRoot DirectGrants.
From Backend Require FixedAgreement NativeEntry GenericMiss.
Section Roots.
Context {extra : list Values.ptr}.
Theorem supplied_image_at_label :
  forall T base source listing points count
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide protected_leaf start_file first (arms : JointFamilies.tests count),
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start_file in
  JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start_file first ->
  (forall linked services, Rows.handles (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start_file first linked services (JointFamilies.dyn arms)) ->
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide protected_leaf ->
  ImageEnvironment.library_sound T H -> direct_services files locate V ->
  honest W (rt (files start_file)) -> FixedActivation.admission W (files start_file) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W (BufferedOrigin.lender first) ->
  DirectBuild.stack_contract T H (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  PrivateHeap.registered extra (call_memory first) ->
  Joint.LocalRoot raw V providers start_file first -> Joint.PacketLoad raw V providers locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start_file first ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide protected_leaf start_file first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start_file first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first arms
    raw owner files L locate units relocate W FixedRows Dynamic Resolve Place Providers Inventory Conditions Library Services Honest Fixed Outside
    Rows Space Maps Loans Roots Reserve Load Runtime Supply.
  pose proof (JointOpen.families (extra:=extra) AdapterComplete.rows) as Families.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof Conditions as ([Checked _] & _ & Routed & _).
  assert (Protect : JointFamilies.Protected arms raw locate units relocate V providers library provide marks).
  { exact (MarkRoute.protected raw locate units relocate V providers library provide marks _ (JointFamilies.local arms) Routed). }
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (G : JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|].
    exact FixedRows. }
  assert (Keep : forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))).
  { exact (fun i => proj1 (DirectBuild.on_helpers T H (BufferedOrigin.lender first) (Ownership.number count i)) Maps). }
  exact (JointAssembly.run (extra:=extra) arms raw locate units relocate V providers library provide marks start first Families Linked Services G
    (Dynamic Linked Services)
    Reserve Fixed Honest Outside Returns Rows Space Roots Keep).
Qed.
End Roots.
