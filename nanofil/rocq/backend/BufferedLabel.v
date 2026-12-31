(** The first function can enter through its public packet adapter.
    We keep the adapter's stack loan while its private body runs and
    use the same packet binding when a child returns. The loader still
    has to establish the entry and runtime contracts for the image. *)
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution LocalNested
  SelectReturn JointFamilies JointRoot JointBuildFacts MarkRoute JointAssembly JointOpen AdapterComplete
  FixedActivation BufferedOrigin ImageBuild Placement PacketManifest DirectEntry ImageEnvironment
  PacketRoot DirectGrants BufferedComplete PrivateHeap Rows.
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
Section PrivateRoots.
Context {extra : list Values.ptr}.

(** The disabled test selects no dynamic instructions. Every remaining
    instruction uses the fixed adapter's own cursor. *)
Theorem fixed_rows {count} (raw : Fin.t count -> file) locate units relocate V providers library provide marks start first :
  JointFamilies.BeforeRows (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first ->
  JointFamilies.FixedRows (extra:=extra) JointFamilies.disabled raw locate units relocate V providers start first.
Proof.
  intro Early. refine (BufferedComplete.fixed (extra:=extra) (arms:=JointFamilies.disabled) raw locate units relocate V providers library provide marks start first Early _).
  intros linked services. exact (proj2 (proj2 (Rows.empty (extra:=extra) Joint.disabled raw locate units relocate V providers start first linked services))).
Qed.

(** The entry contract describes the label that the loader actually
    chose. Only the physical call determines the incoming stack space. *)
Theorem supplied_image_at_label :
  forall T base source listing points count
    (Accepted : ImageBuild.check T base source listing points count = true)
    choose H unit_at patches pairs V providers library provide protected_leaf start_file first,
  let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None) in
  let owner := DirectManifest.owner providers in
  let files := NextChoice.image raw owner V in let L := NextChoice.links files owner in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start_file in
  Resolution.check T base listing points count unit_at patches choose = true ->
  Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  Joint.JointChecked raw units V providers locate relocate library provide protected_leaf = true ->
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
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W Resolve Place Providers Inventory Checked Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Load Runtime Supply.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (proj2 (JointAssembly.disabled_conditions (extra:=extra) raw locate units relocate V providers library provide marks) Checked) as Conditions.
  pose proof Conditions as (_ & _ & Routed & _).
  pose proof (MarkRoute.protected raw locate units relocate V providers library provide marks _ Joint.disabled Routed) as Protect.
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (Early : JointFamilies.BeforeRows (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|exact I]. }
  pose proof (fixed_rows raw locate units relocate V providers library provide marks start first Early) as FixedRows.
  assert (G : JointFamilies.Gates (extra:=extra) JointFamilies.disabled raw locate units relocate V providers library provide marks start first).
  { do 14 (destruct Early as [Fact Early]; split; [exact Fact|clear Fact]). exact FixedRows. }
  exact (JointAssembly.run JointFamilies.disabled raw locate units relocate V providers library provide marks start first
    (JointOpen.families (extra:=extra) AdapterComplete.rows) Linked Services G
    (Rows.empty (extra:=extra) Joint.disabled raw locate units relocate V providers start first Linked Services)
    Reserve Fixed Honest Outside Returns Globals Space Roots
    (fun i => proj1 (DirectBuild.on_helpers T H (BufferedOrigin.lender first) (Ownership.number count i)) Maps)).
Qed.
End PrivateRoots.
