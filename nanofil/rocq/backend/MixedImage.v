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
From Backend Require PacketPointerSegment PacketFixed PointerLocal JointOpen AdapterComplete
  RemoteJoint RemoteConsumer SharedExit JointStart JointAdapter JointCallProof SendCut StackWindow
  RemoteFixedSite RemoteVariadic RemoteMiss LocalRule PortableCrossing.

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

(** The first call has no suspended caller. For later calls the provider
    scan and the checks at each pointer call let us justify every account
    of a crossing, including a caller that received a converted packet. *)
Section Portable.
Context (T : ImageEnvironment.table) (base : BinNums.Z) (source : nat -> Syntax.module)
  (listing : nat -> list Asm.line) (points : nat -> ImageLines.rows) (count : nat)
  (Accepted : ImageBuild.check T base source listing points count = true)
  (choose : Fin.t count -> BinNums.Z -> option String.string) (H : ImageEnvironment.helpers)
  (unit_at : nat -> nat) (patches : nat -> list (String.string * BinNums.Z)) (pairs : list Ownership.span)
  (V : @views count) (providers : list (Term.name * Fin.t count)) (library : Fin.t count -> LibraryOffer.manifest)
  (provide : Fin.t count -> Term.name -> bool) (marks : Fin.t count -> bool) (start : Fin.t count) (first : function_call)
  (pointer : JointFamilies.test count) (abort : Indirect.decoder) (shared : BinNums.Z -> option String.string).
Let raw := ImageBuild.files T base source listing points count Accepted choose H (fun _ _ => None).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let locate := Ownership.locate count points base.
Let units i := unit_at (Ownership.number count i).
Let relocate i := Resolution.resolve T patches (Ownership.number count i).
Let W := at_file V start.
Let arms := MixedCalls.arms raw units relocate V providers pointer abort.
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Let exit := SharedExit.at_label (extra:=extra) raw V providers.
Hypothesis Resolve : Resolution.check T base listing points count unit_at patches choose = true.
Hypothesis Place : Placement.check T base source listing points count unit_at (Resolution.resolve T patches) pairs = true.
Hypothesis Providers : PacketManifest.providers_ok raw units V providers locate relocate = true.
Hypothesis Inventory : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Checked : JointFamilies.checked_calls arms raw locate units relocate V providers library provide marks.
Hypothesis Routed : MarkRoute.routed raw V providers marks (JointFamilies.dyn arms).
Hypothesis Words : LocalSafety.words raw units relocate V providers.
Let packet_checks := PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first.
Hypothesis CombinedChecks : packet_checks.
Hypothesis Child : forall i os x, pointer i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Current : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  (PacketLocalJoin.mixed raw locate V providers marks i) (fun t _ x => PointerLocal.loaded raw V providers t i x)
  (PacketPointerRows.grant (extra:=extra) (arms:=arms) raw locate V providers shared i).
Hypothesis Library : ImageEnvironment.library_sound T H.
Variable Services : direct_services files locate V.
Hypothesis Honest : honest W (rt (files start)).
Hypothesis Fixed : FixedActivation.admission W (files start) first.
Hypothesis Outside : locate (SelectReturn.caller_pc (call_machine first)) = None.
Hypothesis Globals : ImageExtended.globals files V (call_memory first).
Hypothesis Space : PacketRoot.stack_space W (BufferedOrigin.lender first).
Hypothesis Maps : DirectBuild.stack_contract T H (BufferedOrigin.lender first).
Hypothesis Loans : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Roots : PrivateHeap.registered extra (call_memory first).
Hypothesis Reserve : Joint.LocalRoot raw V providers start first.
Hypothesis Load : Joint.PacketLoad raw V providers locate relocate.
Hypothesis Runtime : Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first.
Variable read : BinNums.Z -> option BinNums.Z.
Let combined := forall i, RemoteFixedSite.combined raw locate V providers read pointer i = true /\ RemoteVariadic.stable V read i.
Let loader := PortableCrossing.loader raw locate units relocate V providers library read pointer = true.
Let nested := forall linked, SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  PortableCrossing.nested (extra:=extra) (arms:=arms) raw locate units relocate V providers start first linked Services.

Lemma portable_by : packet_checks -> (combined \/ loader /\ (forall i, RemoteVariadic.stable V read i) /\ nested) ->
  RemoteMiss.sites raw V providers locate marks read pointer ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros Checks Scan Sites.
  destruct (JointBuildFacts.world T base source listing points count Accepted choose H unit_at patches pairs V providers start first
    Resolve Place Library Outside) as (Good & Placed & Linked & Envs & Returns).
  assert (Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first).
  { split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|].
    split; [exact (LocalNested.next_targets files owner Good (fun _ => eq_refl))|].
    split; [exact (JointRoot.laws _ _ _ _ _ Reserve)|]. split; [exact Providers|]. split; [exact Inventory|].
    split; [exact Checked|]. split; [exact Routed|]. split; [exact Load|]. split; [exact Runtime|]. intros; reflexivity. }
  pose proof (LocalRule.raw_call raw units relocate V providers) as Local.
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
  assert (Every : RemoteJoint.Every (extra:=extra) pointer raw locate units relocate V providers start first Linked Services exit).
  { destruct Scan as [Old|(Loader & Stable & Nested)].
    - exact (PortableCrossing.every (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
        start first Named Local read Old Fixed Linked Services Select Sites Child Loans Supply).
    - exact (PortableCrossing.every_scanned (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
        start first Named Local read Fixed Linked Services Select Sites Child Loans Supply Loader Stable (Nested Linked Named)). }
  refine (RemoteJoint.safe (extra:=extra) pointer raw locate units relocate V providers start first Linked Services exit Good
    (fun i => proj1 (DirectBuild.on_helpers T H (BufferedOrigin.lender first) (Ownership.number count i)) Maps)
    (StackWindow.physical_initial _ _ _ Fixed) _ Every).
  intros p At. pose proof (JointAdapter.initial (extra:=extra) raw locate units relocate V providers start first Reserve Fixed Globals p At) as Init.
  destruct (JointStart.enter (extra:=extra) raw locate units relocate V providers start first Fixed Honest Outside Returns Space Roots p Init) as [Entry Finish].
  left. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 Init)))|].
  exact (Select nil start (registered_frame W) first BufferedOrigin.ordinary p (fun _ => eq_refl) Entry Finish At).
Qed.

(** The existing startup proof passes the packet checks separately.
    The new path derives them from the fixed part of the loader scan. *)
Theorem portable_image_at_label : combined -> RemoteMiss.sites raw V providers locate marks read pointer ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof. intro Scan. exact (portable_by CombinedChecks (or_introl Scan)). Qed.

Theorem scanned_image_at_label : loader -> (forall i, RemoteVariadic.stable V read i) -> nested ->
  RemoteMiss.sites raw V providers locate marks read pointer ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V L start first.
Proof.
  intros Loader Stable Nested Sites.
  refine (portable_by _ (or_intror (conj Loader (conj Stable Nested))) Sites).
  right. exists read. split; [exact (LocalRule.raw_call raw units relocate V providers)|].
  split; [exact Fixed|]. split; [exact Sites|]. intro i. split; [exists false|exact (Stable i)].
  exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Loader i (Ownership.full _ i)))).
Qed.
End Portable.
End Image.
