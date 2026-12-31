(** The first function can enter through its public packet adapter.
    We keep the adapter's stack loan while its private body runs and
    use the same packet binding when a child returns. The loader still
    has to establish the entry and runtime contracts for the image. *)
From Backend Require PacketWords PointerImage LocalRule LocalWords LocalRows Indirect PointerPlan.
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

Definition only {count} (raw : Fin.t count -> file) units relocate V providers :=
  JointFamilies.Tests count (LocalRule.arm raw units relocate V providers) Joint.disabled (fun _ _ _ => False).
Definition words {count} (raw : Fin.t count -> file) units relocate V providers :=
  let arm := LocalRule.arm raw units relocate V providers in
  LocalWords.targets raw units relocate V providers arm /\ LocalWords.bodies raw units relocate V providers arm.
Lemma conditions {count} (raw : Fin.t count -> file) locate units relocate V providers library provide marks :
  let arms := only raw units relocate V providers in
  LocalRule.Gates_by raw locate units relocate V providers marks library provide (JointFamilies.dyn arms) ->
  JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide marks.
Proof.
  intros arms [Good Checked]. split.
  - split; [exact Checked|]. intros i os n d args a idx p f pl rc ord eb off Act Miss.
    unfold JointFamilies.dyn. cbn [arms only JointFamilies.local JointFamilies.ptr Joint.disabled].
    rewrite orb_false_r. eapply LocalRule.missing; eassumption.
  - split; [exact (LocalRule.raw_call raw units relocate V providers)|].
    split; [apply MarkRoute.combine; [exact (LocalRule.routed raw units relocate V providers marks Good)|intros; discriminate]|].
    split; [intros; reflexivity|apply Indirect.disabled].
Qed.
Lemma handlers {count} (raw : Fin.t count -> file) locate units relocate V providers library provide marks start first :
  let arms := only raw units relocate V providers in
  LocalRule.Gates_by raw locate units relocate V providers marks library provide (JointFamilies.dyn arms) ->
  words raw units relocate V providers ->
  forall linked services, Rows.handles (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first linked services (JointFamilies.dyn arms).
Proof.
  intros arms Gates Words linked services.
  destruct (LocalRows.handles (extra:=extra) raw locate units relocate V providers marks library provide start first linked services
    Joint.disabled (JointFamilies.dyn arms) Gates Words) as (F & A & B).
  split; [|split].
  - intros i D c os U md ge w Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit.
    apply orb_true_iff in Hit as [Hit|Bad]; [exact (F i D c os Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit)|discriminate].
  - intros i D c Test os U md ge w Entry Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Bad]; [exact (A i D c Test os Entry Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit)|discriminate].
  - intros i D c how os U Entry Test Ready Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Bad]; [exact (B i D c how os Entry Test Ready Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit)|discriminate].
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
  Joint.checked_with raw units V providers locate relocate library provide protected_leaf
    (JointFamilies.dyn (only raw units relocate V providers)) (LocalRule.arm raw units relocate V providers) = true ->
  words raw units relocate V providers ->
  ImageEnvironment.library_sound T H -> direct_services files locate V ->
  honest W (rt (files start_file)) -> FixedActivation.admission W (files start_file) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W (BufferedOrigin.lender first) ->
  DirectBuild.stack_contract T H (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  PrivateHeap.registered extra (call_memory first) ->
  Joint.LocalRoot raw V providers start_file first ->
  PacketWords.check raw V providers (call_machine first) = true ->
  PacketWords.preserved raw V providers (call_machine first) ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start_file first ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide protected_leaf start_file first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start_file first.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W Resolve Place Providers Inventory Checked Words Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Test Keep Runtime Supply.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  pose proof (PacketWords.sound raw V providers (call_machine first) locate relocate Good Test Keep) as Load.
  set (arms := only raw units relocate V providers).
  pose proof (conditions raw locate units relocate V providers library provide marks (conj Good Checked)) as Conditions.
  pose proof Conditions as (_ & _ & Routed & _).
  pose proof (MarkRoute.protected raw locate units relocate V providers library provide marks _ (JointFamilies.local arms) Routed) as Protect.
  pose proof (LocalNested.next_targets files owner Good (fun _ => eq_refl)) as Targets.
  assert (Early : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|]. split; [exact Targets|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Conditions|]. split; [exact Loans|]. split; [exact Load|]. split; [exact Runtime|].
    split; [exact Supply|]. split; [exact (Protect Checked Providers Good)|]. split; [intros; reflexivity|exact I]. }
  pose proof (handlers raw locate units relocate V providers library provide marks start first (conj Good Checked) Words) as Dynamic.
  pose proof (BufferedComplete.fixed (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Early
    (fun linked services => proj2 (proj2 (Dynamic linked services)))) as FixedRows.
  exact (PointerImage.supplied_image_at_label (extra:=extra) T base source listing points count Accepted choose H unit_at patches pairs V providers
    library provide marks start first arms FixedRows Dynamic Resolve Place Providers Inventory Conditions Library Services Honest Fixed Outside
    Globals Space Maps Loans Roots Reserve Load Runtime Supply).
Qed.
End PrivateRoots.
