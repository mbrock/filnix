(** A fixed function can start at either of its labels. The two theorems
    below still require [JointFamilies.FixedRows] for the adapter's
    instructions and calls. The premise asks that a linked caller
    frame root the pointers the first call receives.

    [MainAdmission.admitted_start] is an example that meets it, with a
    caller frame holding a function object and a data root.
    [MainRefusal.refused] shows that a start with no caller frame cannot
    meet it. Neither real libc start we captured meets it yet:
    [Special.edge] shows that the thread object and the jump buffer
    reachable from libc's frame are outside the heap relation until it
    supports special objects. [LinkedSafety.linked_memory_safe] remains
    the published guarantee. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution LocalNested SelectReturn.
From Backend Require LinkedSafety JointFamilies JointRoot JointBuildFacts MarkRoute JointAssembly JointOpen AdapterComplete
  FixedActivation BufferedOrigin ImageBuild Placement PacketManifest DirectEntry ImageEnvironment PacketRoot DirectGrants.
From Backend Require FixedAgreement NativeEntry GenericMiss.

(** At a fast root every called activation uses the old two-way rule.
    The checker excludes signature misses, so a call cannot reach a
    fixed function's packet adapter. *)
Corollary fast_source {count : nat} (files : Fin.t count -> file) locate units relocate V L start first i D c how w md :
  (forall j, built (files j)) -> agrees first ->
  (forall j p u k q F o mode d child bound receive,
    ~ GenericMiss.miss files locate relocate V L j p u k q F o mode d child bound receive) ->
  NativeEntry.called_at files locate units relocate V L start first i D c how ->
  BufferedOrigin.source w md c how = match how with
  | BufferedOrigin.packet ys xs => BufferedOrigin.packet_ready w md c ys xs
  | BufferedOrigin.ordinary => if PacketRoot.adapter c then PacketRoot.Generic.ready w md c else SelectRuntime.ready w md c
  end.
Proof.
  intros Good Root NoMiss Called.
  pose proof (FixedAgreement.called files locate units relocate V L start first Good Root NoMiss i D c how Called) as Fast.
  destruct how; unfold BufferedOrigin.source; now rewrite ?Fast.
Qed.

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
  JointFamilies.FixedRows (extra:=nil) JointFamilies.disabled raw locate units relocate V providers start_file first ->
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
  Joint.LocalRoot raw V providers start_file first -> Joint.PacketLoad raw V providers locate relocate ->
  Joint.RuntimeAtChild raw units V providers locate relocate start_file first ->
  Joint.Supply raw units V providers locate relocate library provide protected_leaf start_file first ->
  ImageExtended.safe_extended files locate units relocate V L start_file first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W FixedRows Resolve Place Providers Inventory Checked Library Services Honest Fixed Outside
    Rows Space Maps Loans Reserve Load Runtime Supply.
  pose proof (JointOpen.families (extra:=nil) AdapterComplete.rows) as Families.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (proj2 (JointAssembly.disabled_conditions (extra:=nil) raw locate units relocate V providers library provide marks) Checked) as Conditions.
  pose proof Conditions as (_ & _ & Routed & _).
  assert (Protect : JointFamilies.Protected JointFamilies.disabled raw locate units relocate V providers library provide marks).
  { exact (MarkRoute.protected raw locate units relocate V providers library provide marks _ Joint.disabled Routed). }
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (G : JointFamilies.Gates (extra:=nil) JointFamilies.disabled raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|].
    exact FixedRows. }
  assert (Keep : forall i, StackWindow.keeps (BufferedOrigin.lender first) (rt (files i))).
  { exact (fun i => proj1 (DirectBuild.on_helpers T H (BufferedOrigin.lender first) (Ownership.number count i)) Maps). }
  exact (JointAssembly.run JointFamilies.disabled raw locate units relocate V providers library provide marks start first Families Linked Services G
    (Rows.empty (extra:=nil) Joint.disabled raw locate units relocate V providers start first Linked Services)
    Reserve Fixed Honest Outside Returns Rows Space (fun p h => False_rect _ h) Keep).
Qed.

(** The checked image fixes the code, line addresses and providers.
    The stack contract follows the physical caller. A packet takes
    the place of the stack arguments of a fast call. *)
Theorem linked_memory_safe_at_label (image : LinkedSafety.linked_image)
    (choices : LinkedSafety.routing_choices image) runtime V start first
    (passed : LinkedSafety.check_image image choices runtime V first = true) :
  let T := LinkedSafety.symbols image in let base := LinkedSafety.image_base image in
  let count := LinkedSafety.size image in let points := LinkedSafety.addresses image in
  let names := LinkedSafety.providers image choices in let selection := LinkedSafety.choose image choices in
  let unit_at := LinkedSafety.link_unit image in let patches := LinkedSafety.relocations image in
  let ok := LinkedSafety.accepted image choices runtime V first passed in
  let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    selection runtime (fun _ _ => None) in
  let files := LinkedSafety.files image choices runtime V first passed in
  let locate := Ownership.locate count points base in
  let units i := unit_at (Ownership.number count i) in
  let relocate i := Resolution.resolve T patches (Ownership.number count i) in
  let W := at_file V start in let physical := BufferedOrigin.lender first in
  JointFamilies.FixedRows (extra:=nil) JointFamilies.disabled raw locate units relocate V names start first ->
  FixedActivation.admission W (files start) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W physical ->
  Joint.LocalRoot raw V names start first -> Joint.PacketLoad raw V names locate relocate ->
  ImageEnvironment.library_sound T runtime -> direct_services files locate V -> honest W (rt (files start)) ->
  DirectBuild.stack_contract T runtime physical -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.RuntimeAtChild raw units V names locate relocate start first ->
  Joint.Supply raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first ->
  ImageExtended.safe_extended files locate units relocate V (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros T base count points names selection unit_at patches ok raw files locate units relocate W physical
    Rows Admission Outside Globals Space Locals Packets Library Services Honest Stack Loans Child Supply.
  destruct (LinkedSafety.checks image choices runtime V start first passed) as (Resolve & Place & Providers & Inventory & Checked).
  exact (supplied_image_at_label T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    selection runtime unit_at patches (LinkedSafety.spans image) V names (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first Rows Resolve Place Providers
    Inventory Checked Library Services Honest Admission Outside Globals Space Stack Loans Locals Packets Child Supply).
Qed.
