(** Startup checks the caller and the loaded function objects against
    one image. The runtime must preserve those words, exclude unnamed
    targets and implement the services that the caller can select.
    The same checks cover the adapter when the signature does not match. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require PointerRuntime LinkedStack.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews SelectDriver Amd64Compiled Regs
  HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution LinkedSafety ImageBuild ImageEnvironment EntrySeparation
  DirectGrants ImageExtended PacketWords EntryLinked EntryLoader EntryRuntime CheckedStart
  MixedImage MixedCalls JointFamilies LocalStartup IndirectStartup Indirect PortableStart
  MixedStart RemoteFixedSite PacketPointerRows PacketPointer PointerLocal LocalRule
  RemoteMiss OutsideCheck FixedSlots RemoteListing.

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

(** The service contract applies only to classified outside targets at
    enabled instructions. A matching tag requires a service at the checked
    PC. A mismatch requires the adapter contract instead. *)
Theorem safe_by nested index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  PortableStart.check_by image choices runtime V start ok nested data hs storage v label f n a abort shared
    extra ks e fs gs marker os functions sample = true ->
  LocalStartup.preserved raw units relocate V names v ->
  IndirectStartup.preserved raw V names T request v -> RemoteFixedSite.preserved raw V names T request ptr v ->
  (forall i os x, ptr i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V names start first) ->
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
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate library provide marks start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Preserve Held More Child Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep
    Library Honest Maps Loans Runtime Supply.
  unfold PortableStart.check_by,MixedStart.check_by in Checked. rewrite !andb_true_iff in Checked.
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
  assert (Miss : RemoteMiss.sites raw V names locate marks read ptr).
  { intros i listing x Build Member On.
    pose proof (proj1 (Sites i listing x Build Member On)) as Pass.
    unfold PortableStart.caller, OutsideCheck.check in Pass. apply andb_true_iff in Pass as [_ Check].
    exists T, (OutsideCheck.outside raw locate V names T shared i). exact (conj Low Check). }
  pose proof (ImageBuild.sound T base _ _ points count ok (LinkedSafety.choose image choices) runtime
    (fun _ _ => None) Library) as Good.
  pose proof (PortableStart.checked_calls raw locate V names marks units relocate library provide abort JointCheck) as Calls.
  pose proof (PortableStart.routed raw V names marks units relocate abort Good) as Routed.
  pose proof (LocalStartup.sound raw units relocate V names v LocalTest Preserve) as Words.
  pose proof (PacketPointerRows.checked_current (extra:=extra) (arms:=arms) raw locate V names marks shared T read Reg Low Sites) as Current.
  destruct nested.
  { apply andb_true_iff in Loader as [Scan Listings].
    pose proof (RemoteFixedSite.stable_loaded raw V names T request ptr v Held More) as Stays.
    refine (MixedImage.scanned_image_at_label (extra:=extra) T base (LinkedSafety.modules image)
      (LinkedSafety.listings image) points count ok (LinkedSafety.choose image choices) runtime
      (LinkedSafety.link_unit image) (LinkedSafety.relocations image) (LinkedSafety.spans image) V names
      library provide marks start first ptr abort shared Resolve Place Providers Inventory Calls Routed Words Child Current
      Library Services Sound Entry Outside Globals Space Maps Loans Roots Local Packets Runtime Supply read Scan Stays _ Miss).
    intros Linked Named i p D c how j listing Built d child bound receive site ys K ro words rc Origin -> Here Packet.
    exact (RemoteListing.nested (extra:=extra) (arms:=arms) raw locate units relocate V names library provide marks start first
      Named Entry Linked Services Supply j listing d child site ys K ro words rc
      (PortableStart.listed raw locate units relocate V names library marks read _ _ _ _ _ _ _ (proj1 Named) Stays Listings Origin)
      Built Here Packet). }
  pose proof (RemoteFixedSite.ready raw locate V names T request ptr v Loader Held More) as Scan.
  exact (MixedImage.portable_image_at_label (extra:=extra) T base (LinkedSafety.modules image)
    (LinkedSafety.listings image) points count ok (LinkedSafety.choose image choices) runtime
    (LinkedSafety.link_unit image) (LinkedSafety.relocations image) (LinkedSafety.spans image) V names
    library provide marks start first ptr abort shared Resolve Place Providers Inventory Calls Routed Words
    (PacketPointerRows.checked_checks (extra:=extra) (arms:=arms) raw locate units relocate V names library provide marks
      start first shared T read Low Sites (LocalRule.raw_call raw units relocate V names) Entry Scan) Child Current
    Library Services Sound Entry Outside Globals Space Maps Loans Roots Local Packets Runtime Supply read Scan Miss).
Qed.

Definition safe := safe_by false.
Definition scanned_safe := safe_by true.

(** A runtime that protects every frame within the entry stack can use
    one contract for the entry file, named calls and indirect calls.
    Each child's history puts its registered bytes inside that stack. *)
Corollary on_stack_by nested index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  PortableStart.check_by image choices runtime V start ok nested data hs storage v label f n a abort shared
    extra ks e fs gs marker os functions sample = true ->
  LocalStartup.preserved raw units relocate V names v ->
  IndirectStartup.preserved raw V names T request v -> RemoteFixedSite.preserved raw V names T request ptr v ->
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
  ImageEnvironment.library_sound T runtime -> LinkedStack.on_stack raw V names start first ->
  DirectBuild.stack_contract T runtime (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate library provide marks start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Preserve Held More Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep
    Library Stack Maps Loans.
  refine (safe_by nested index ks e fs gs marker os functions sample Selected Checked Preserve Held More
    (fun _ _ _ _ => PointerRuntime.on_stack (extra:=extra) raw locate units relocate V names start first Stack)
    Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library _ Maps Loans
    (LinkedStack.child (extra:=extra) raw units V names locate relocate start first Stack)).
  intros _ _. exact (Stack start (registered_frame w) (fun x X => or_introl X)).
Qed.

Definition on_stack := on_stack_by false.
Definition scanned_on_stack := on_stack_by true.

(** The loader checks every byte of each requested word. If the runtime
    keeps those bytes mapped and unchanged, all four kinds of lookup
    read the words that the startup check saw. *)
Corollary fixed_slots index ks e fs gs marker os functions sample fixed :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  PortableStart.check image choices runtime V start ok data hs storage v label f n a abort shared
    extra ks e fs gs marker os functions sample = true ->
  FixedSlots.check fixed (FixedSlots.inventory raw units relocate V names T request ptr) = true ->
  (forall t u, represents_memory (shared_world V) t u -> forall x, fixed x = true ->
    bytes t x = bytes v x /\ mapped t x = true) ->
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
  EntrySeparation.additional w ks m v ->
  ImageEnvironment.library_sound T runtime -> LinkedStack.on_stack raw V names start first ->
  DirectBuild.stack_contract T runtime (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate library provide marks start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Slots Fixed Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional.
  destruct (FixedSlots.preserved raw units relocate V names T request ptr start v m
    (fun x => fixed x = true) (bytes v) Rep Fixed (proj1 (FixedSlots.check_spec _ _) Slots))
    as (Keep & Preserve & Held & More).
  exact (on_stack index ks e fs gs marker os functions sample Selected Checked Preserve Held More
    Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep).
Qed.

(** The loader can omit the words that the runtime already fixes for
    registered functions. It still checks the remaining addresses, such
    as the private word that a variadic adapter reads. *)
Corollary residual_slots_by nested index ks e fs gs marker os functions sample fixed :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  PortableStart.check_by image choices runtime V start ok nested data hs storage v label f n a abort shared
    extra ks e fs gs marker os functions sample = true ->
  FixedSlots.check fixed (FixedSlots.remaining w (map fst names)
    (FixedSlots.inventory raw units relocate V names T request ptr)) = true ->
  (forall t u, represents_memory (shared_world V) t u -> forall x, fixed x = true ->
    bytes t x = bytes v x /\ mapped t x = true) ->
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
  EntrySeparation.additional w ks m v ->
  ImageEnvironment.library_sound T runtime -> LinkedStack.on_stack raw V names start first ->
  DirectBuild.stack_contract T runtime (BufferedOrigin.lender first) -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate library provide marks start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Slots Fixed Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Library Stack.
  pose proof (Stack start (registered_frame w) (fun x X => or_introl X)) as Honest.
  destruct (FixedSlots.from_words raw units relocate V names T request ptr v
    (FixedSlots.residual w _ (map fst names) _ v m fixed Honest Rep Slots Fixed)) as (Keep & Preserve & Held & More).
  exact (on_stack_by nested index ks e fs gs marker os functions sample Selected Checked Preserve Held More
    Clear Reply Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Stack).
Qed.

Definition residual_slots := residual_slots_by false.
Definition scanned_residual_slots := residual_slots_by true.
End Start.
