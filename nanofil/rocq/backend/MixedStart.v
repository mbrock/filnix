(** A program can call through a pointer and also call a variadic
    function in its own file. We check both kinds of calls against the
    same files that supply the public entry packet and its [[root|roots]]. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution LinkedSafety ImageBuild ImageEnvironment EntrySeparation
  DirectGrants ImageExtended PacketWords.
From Backend Require Import HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require EntryLinked EntryLoader EntryRuntime CheckedStart MixedImage MixedCalls
  JointFamilies LocalStartup IndirectStartup Indirect Placement PacketManifest DirectEntry.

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
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Variable request : JointFamilies.test count.
Variable abort : Indirect.decoder.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let locate := Ownership.locate count points base.
Let marks := LinkedSafety.marks image choices.
Let pointer := IndirectStartup.guarded raw V names locate marks T request.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let w := at_file V start.
Let physical := BufferedOrigin.lender first.

(** The build check fixes the listing. Only the local rule can justify
    a local binding, but either rule can select an internal call. *)
Definition check extra ks e fs gs marker os functions sample :=
  let arms := MixedCalls.arms raw units relocate V names pointer abort in
  Resolution.check T base (LinkedSafety.listings image) points count (LinkedSafety.link_unit image)
    (LinkedSafety.relocations image) (LinkedSafety.choose image choices) &&
  Placement.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count
    (LinkedSafety.link_unit image) (Resolution.resolve T (LinkedSafety.relocations image)) (LinkedSafety.spans image) &&
  PacketManifest.providers_ok raw units V names locate relocate &&
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) &&
  IndirectStartup.valid raw V names locate marks T request &&
  Joint.checked_with raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices)
    (JointFamilies.dyn arms) (JointFamilies.local arms) &&
  LocalStartup.check raw units relocate V names v &&
  IndirectStartup.check raw V names T request v &&
  CheckedStart.tests image choices runtime V start data hs storage v label f n a ok extra ks e fs gs marker os functions sample.

(** A readable object does not authorize a call. If the pointer rule
    accepts any site, the runtime must support child calls and agree
    with the loader's registry. Each accepted site still needs library
    services and must exclude unnamed targets. *)
Definition permissions extra := (exists i os x, pointer i os x = true) ->
  Indirect.child_runtime raw V names /\
  (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) /\
  forall i os x, pointer i os x = true ->
    Indirect.outside (extra:=extra) raw locate V names T abort i x /\ Indirect.clear raw V names i x.

(** The runtime preserves the addresses that startup checked. The
    image supplies the same registry for these checks and for dispatch. *)
Theorem safe (extra : list Values.ptr) index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  check extra ks e fs gs marker os functions sample = true ->
  LocalStartup.preserved raw units relocate V names v ->
  IndirectStartup.preserved raw V names T request v -> permissions extra ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v ->
  (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime ->
  (data_links w (rt (files start)) -> EntryRuntime.facts w (rt (files start)) v -> honest w (rt (files start))) ->
  DirectBuild.stack_contract T runtime physical -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V names locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V
    (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros Selected Checked Preserve Held Permit Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest
    Maps Loans Child Supply.
  unfold check in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as [[[[[[[[Resolve Place] Providers] Inventory] Valid] JointCheck] LocalTest] Objects] Tests].
  assert (Need : Indirect.requires_roots raw locate V names extra (LinkedSafety.marks image choices) abort pointer).
  { intro Hit. destruct (Permit Hit) as (Children & Lower & Allowed). exists T.
    split; [exact Children|]. split.
    - exact (Indirect.build T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
        (LinkedSafety.choose image choices) runtime V names start).
    - split; [exact Lower|]. split.
      + exact (IndirectStartup.guarded_words raw V names locate marks T request v Objects Held).
      + intros i listing x On. split; [|exact (Allowed i listing x On)].
        exact (proj2 (IndirectStartup.accepted raw V names locate marks T request i listing x On)). }
  pose proof (LocalStartup.sound raw units relocate V names v LocalTest Preserve) as Words.
  pose proof (proj1 (forallb_forall _ _) Inventory start (Ownership.full _ start)) as Row.
  destruct (CheckedStart.entry image choices runtime V start data hs storage v label f n a ok
    extra index ks e fs gs marker os functions sample (proj1 (proj1 (andb_true_iff _ _) Row))
    Selected Tests Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest)
    as (Entry & Outside & Globals & Space & Roots & Local & Packets & Services & Sound).
  exact (MixedImage.supplied_image_at_label (extra:=extra) T base (LinkedSafety.modules image)
    (LinkedSafety.listings image) points count ok (LinkedSafety.choose image choices) runtime
    (LinkedSafety.link_unit image) (LinkedSafety.relocations image) (LinkedSafety.spans image) V names
    (LinkedSafety.library image choices) (LinkedSafety.provide image choices) (LinkedSafety.marks image choices)
    start first pointer abort Resolve Place Providers Inventory JointCheck Words Need Library Services Sound
    Entry Outside Globals Space Maps Loans Roots Local Packets Child Supply).
Qed.
End Start.
