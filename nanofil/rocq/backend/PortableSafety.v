(** Startup checks the caller and the loaded function objects against
    one image. The runtime must preserve those words, exclude unnamed
    targets and implement the services that the caller can select.
    The image proof also needs the remaining body and crossing rules. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews SelectDriver Amd64Compiled Regs
  HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution LinkedSafety ImageBuild ImageEnvironment EntrySeparation
  DirectGrants ImageExtended PacketWords EntryLinked EntryLoader EntryRuntime CheckedStart
  MixedImage MixedCalls JointFamilies LocalStartup IndirectStartup Indirect PortableStart
  MixedStart RemoteFixedSite PacketPointerRows PacketPointer PointerLocal LocalRule
  RemoteConsumer SharedExit JointInvariant AdapterSplit PacketRoot PointerBinding
  RemoteJoint Amd64ProcedureLoop.

Section Start.
Context (image : LinkedSafety.linked_image) (choices : LinkedSafety.routing_choices image)
  (runtime : ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start : Fin.t (LinkedSafety.size image)).
Context (data : list object) (hs : list handle) (storage : store) (v : machine)
  (label : String.string) (f : func) (n : Z) (a : oid).
Let m := Frozen.memory data hs storage.
Let first := mkFunctionCall label f (converted n a) m v.
Let T := LinkedSafety.symbols image.
Let base := LinkedSafety.image_base image.
Let count := LinkedSafety.size image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Let marks := LinkedSafety.marks image choices.
Let library := LinkedSafety.library image choices.
Let provide := LinkedSafety.provide image choices.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Variable abort : Indirect.decoder.
Variable shared : Z -> option String.string.
Variable extra : list Values.ptr.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let locate := Ownership.locate count points base.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let w := at_file V start.
Let request := @IndirectStartup.calls count.
Let ptr := PortableStart.pointer raw V names marks.
Let read := RemoteFixedSite.loaded raw V names T request ptr v.
Let arms := MixedCalls.arms raw units relocate V names ptr abort.
Let portable := RemoteConsumer.portable (extra:=extra) raw V names.
Let exit := SharedExit.at_label (extra:=extra) raw V names.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V names start first.

(** The packet proof handles dynamic instructions. The other adapter
    branches and ordinary entries must use the same return policy.
    The crossing rule gets the resulting body proof for each valid binding. *)
Definition handlers := forall (services : direct_services files locate V) (linked : image_linked files locate units relocate),
  AdapterSplit.cases_by (extra:=extra) (arms:=arms) raw locate units relocate V names library provide marks start first linked services portable /\
  (forall i D c p, BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
    entry i D c BufferedOrigin.ordinary -> Amd64ProcedureLoop.label_pc (code (files i)) (call_label c) = Some p ->
    JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V names start first linked services portable
      (exit i D c) i D c BufferedOrigin.ordinary p (call_machine c)) /\
  ((forall rest i D c how p, PointerBinding.valid c how -> entry i D c how ->
    JointInvariant.finish (extra:=extra) raw locate V names first rest i D c how ->
    Amd64ProcedureLoop.label_pc (code (files i)) (call_label c) = Some p ->
    RemoteJoint.body (extra:=extra) ptr raw locate units relocate V names start first linked services exit rest i D c how p (call_machine c)) ->
    RemoteJoint.Every (extra:=extra) ptr raw locate units relocate V names start first linked services exit).

(** The service contract applies only to classified outside targets at
    enabled instructions. A matching tag requires a service at the checked
    PC. A mismatch requires the adapter contract instead. *)
Theorem safe index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  PortableStart.check image choices runtime V start ok data hs storage v label f n a abort shared
    extra ks e fs gs marker os functions sample = true ->
  LocalStartup.preserved raw units relocate V names v ->
  IndirectStartup.preserved raw V names T request v -> RemoteFixedSite.preserved raw V names T request ptr v ->
  (forall i os x, ptr i os x = true -> Indirect.child_runtime raw V names) ->
  (forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true -> Indirect.clear raw V names i x) ->
  (forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true -> forall D addr lw cap,
    PacketPointer.classified raw V names i D PacketPointer.outside T addr lw cap ->
    PacketPointerRows.answers (extra:=extra) (arms:=arms) raw locate V names shared i os x T cap) ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v -> (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime ->
  (data_links w (rt (files start)) -> EntryRuntime.facts w (rt (files start)) v -> honest w (rt (files start))) ->
  DirectBuild.stack_contract T runtime (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V names locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate library provide marks start first -> handlers ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Preserve Held More Child Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep
    Library Honest Maps Loans Runtime Supply Handlers.
  unfold PortableStart.check,MixedStart.check_by in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as [[[[[[[[Resolve Place] Providers] Inventory] [Valid Loader]] JointCheck] LocalTest] Objects] Tests].
  pose proof (proj1 (forallb_forall _ _) Inventory start (Ownership.full _ start)) as Row.
  destruct (CheckedStart.entry image choices runtime V start data hs storage v label f n a ok
    extra index ks e fs gs marker os functions sample (proj1 (proj1 (andb_true_iff _ _) Row))
    Selected Tests Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest)
    as (Entry & Outside & Globals & Space & Roots & Local & Packets & Services & Sound).
  pose proof (Indirect.build T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    (LinkedSafety.choose image choices) runtime V names start) as Reg.
  assert (Low : forall name, function_lower (shared_world V) name = ImageEnvironment.lower T name).
  { intro name. exact (f_equal (fun lower => lower name) (proj1 (proj2 Agree))). }
  assert (Sites : forall i os x, force_pieces (module_code_allocated (program (files i))) = Some os ->
    In x (items (program (files i))) -> ptr i os x = true ->
    PortableStart.caller raw locate V names marks T shared v i os x = true /\ PointerLocal.loaded raw V names T i x /\
    Indirect.clear raw V names i x /\ forall D addr lw cap,
    PacketPointer.classified raw V names i D PacketPointer.outside T addr lw cap ->
    PacketPointerRows.answers (extra:=extra) (arms:=arms) raw locate V names shared i os x T cap).
  { intros i listing x Build Member On.
    destruct (PortableStart.supply raw locate V names marks T shared v i listing x Valid Objects Held Build Member On) as [Pass Load].
    exact (conj Pass (conj Load (conj (Clear i listing x Build Member On) (Reply i listing x Build Member On)))). }
  pose proof (RemoteFixedSite.ready raw locate V names T request ptr v Loader Held More) as Scan.
  pose proof (ImageBuild.sound T base _ _ points count ok (LinkedSafety.choose image choices) runtime
    (fun _ _ => None) Library) as Good.
  exact (MixedImage.portable_image_at_label (extra:=extra) T base (LinkedSafety.modules image)
    (LinkedSafety.listings image) points count ok (LinkedSafety.choose image choices) runtime
    (LinkedSafety.link_unit image) (LinkedSafety.relocations image) (LinkedSafety.spans image) V names
    library provide marks start first ptr abort shared Resolve Place Providers Inventory
    (PortableStart.checked_calls raw locate V names marks units relocate library provide abort JointCheck)
    (PortableStart.routed raw V names marks units relocate abort Good)
    (LocalStartup.sound raw units relocate V names v LocalTest Preserve)
    (PacketPointerRows.checked_checks (extra:=extra) (arms:=arms) raw locate units relocate V names library provide marks
      start first shared T read Low Sites (LocalRule.raw_call raw units relocate V names) Entry Scan) Child
    (PacketPointerRows.checked_current (extra:=extra) (arms:=arms) raw locate V names marks shared T read Reg Low Sites)
    Library Services Sound Entry Outside Globals Space Maps Loans Roots Local Packets Runtime Supply (Handlers Services)).
Qed.
End Start.
