(** The C library passes an argument count, an argument vector and an
    environment vector to a public [[fast-generic-convention|adapter]].
    We prove memory safety from that first AMD64 instruction by checking
    the packet, the caller's [[root|roots]] and the linked image against
    one initial state. The runtime must still attest the [[handle|handles]]
    it issued, back the stack and honour the contracts for later calls. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution SelectReturn LinkedSafety ImageBuild ImageEnvironment EntrySeparation EntryHeap
  DirectGrants ImageExtended EntryTarget JointLabel EntryCarry PacketWords.
From Backend Require Import HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require EntryLinked EntryLoader EntryChecked EntryDecision EntryStorage EntryServices EntryRuntime ImageDataLinks.
From Backend Require FixedActivation PrivateHeap PacketRoot EntryInventory DirectInventory.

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
Let locate := Ownership.locate count points base.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let w := at_file V start.
Let physical := BufferedOrigin.lender first.

Section Built.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok
  (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.

(** The public adapter must receive the packet and return outside the
    image. Check both addresses against the same image that supplies
    the caller's frame descriptors and the heap metadata. Each sample
    witnesses one possible return from an imported data [[getter]]. *)
Definition tests extra ks e fs gs marker os functions sample :=
  match locate (SelectReturn.caller_pc v) with
  | Some _ => false
  | None => ImageDataLinks.check T (Ownership.number count start) w (rt (files start)) sample &&
      EntryRuntime.check T w (rt (files start)) v && EntryTarget.check raw V names start first &&
      EntryDecision.check T (Ownership.number count start) ks m v n a e fs gs marker os functions &&
      forallb (EntryStorage.private_root m) extra &&
      forallb (fun i => EntryStorage.imports m (at_file V i) (program (files i))) (Ownership.enumerate count) &&
      EntryStorage.locals raw V names first && EntryServices.check files locate V &&
      PacketWords.check raw V names v
  end.

(** The caller needs the inventory of the entry file before it can
    transfer control to the adapter. The choice of call rules for the
    rest of the image does not affect that transfer. *)
Lemma entry (extra : list Values.ptr) index ks e fs gs marker os functions sample :
  DirectInventory.check w (program (files start)) v = true ->
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  tests extra ks e fs gs marker os functions sample = true ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v ->
  (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime ->
  (data_links w (rt (files start)) -> EntryRuntime.facts w (rt (files start)) v -> honest w (rt (files start))) ->
  FixedActivation.admission w (files start) first /\ locate (SelectReturn.caller_pc v) = None /\
  ImageExtended.globals files V m /\ PacketRoot.stack_space w physical /\ PrivateHeap.registered extra m /\
  Joint.LocalRoot raw V names start first /\ Joint.PacketLoad raw V names locate relocate /\
  direct_services files locate V /\ honest w (rt (files start)).
Proof.
  intros Inventory Selected Checked Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest.
  apply EntryLinked.selected in Selected as (Member & Fixed & Label & (x & y & Params) & Ret & Blocks).
  unfold tests in Checked. destruct (locate (SelectReturn.caller_pc v)) eqn:Outside; [discriminate|].
  rewrite !andb_true_iff in Checked. destruct Checked as [[[[[[[[Data Links] Target] Checked] Private] Imports] Locals] Services] Words].
  pose proof (PacketWords.sound raw V names v locate relocate
    (ImageBuild.sound T base _ _ points count ok
      (LinkedSafety.choose image choices) runtime (fun _ _ => None) Library) Words Keep) as Packets.
  specialize (Honest (ImageDataLinks.sound T _ w _ sample (proj1 Agree) Data)).
  specialize (Honest (proj1 (EntryRuntime.exact_check T w _ v (proj1 (proj2 Agree))) Links)).
  apply EntryServices.exact_check in Services.
  apply EntryDecision.exact_checks in Checked as (Finite & Loaded & Test & Registry & Metadata).
  assert (Buffered : BufferedOrigin.buffered first = true).
  { pose proof (EntryCore.fixed_label first Fixed Label) as Buffer.
    unfold BufferedOrigin.fixed_buffer in Buffer. apply andb_true_iff in Buffer.
    unfold BufferedOrigin.buffered. rewrite (proj1 Buffer). apply orb_true_r. }
  pose proof (proj2 (EntrySeparation.exact_space w first ks fs gs marker os functions (ImageEnvironment.opaque_rows T)
    Buffered (EntryHeap.frozen data hs storage) (proj1 (proj2 Finite)) Test Registry) Additional) as Space.
  pose proof (EntryStorage.registered extra m Private) as Roots.
  pose proof (EntryStorage.globals files V data hs storage Imports) as Globals.
  pose proof (EntryStorage.local_root raw V names start label f n a data hs storage v (fst ks) e
    Locals (proj1 Finite) Stable) as Local.
  pose proof (EntryStorage.requirements raw V names start first Member Globals Local) as Room.
  pose proof (EntryCarry.pending files V start (registered_frame w) first Globals) as Cold.
  destruct (EntryLoader.sound _ _ _ _ _ _ _ _ _ _ Agree Loaded) as (Load & Catalog & Cover).
  apply (proj1 (EntryTarget.checked raw V names start first Honest Rep Fixed)) in Target.
  assert (Image : EntryInventory.image w (files start) first).
  { constructor; assumption. }
  destruct Agree as (_ & _ & _ & _ & Registered).
  pose proof (EntryChecked.enter T w (files start) ks data hs storage v n a e fs gs marker os functions
    label f x y Params Ret Blocks Finite Test Registered Registry Metadata Pages Load Catalog Cover Issued Provider Cold Room Image) as Entry.
  exact (conj Entry (conj eq_refl (conj Globals (conj Space (conj Roots
    (conj Local (conj Packets (conj Services Honest)))))))).
Qed.
End Built.

Variable passed : LinkedSafety.check_image image choices runtime V first = true.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count (LinkedSafety.accepted image choices runtime V first passed)
  (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := LinkedSafety.files image choices runtime V first passed.
Definition check := tests (LinkedSafety.accepted image choices runtime V first passed).

(** The loader checks the function object and the frame descriptors in
    the table that supplies the compiled files. The program may import
    library functions with their own registered roots. The runtime
    can use the checked symbols and initial contents of the function
    objects when it proves its part of the contract. The entry checks
    keep the initial heap off the stack. The runtime must keep any
    additional storage off the same stack. *)
Theorem safe (extra : list Values.ptr) index ks e fs gs marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  check extra ks e fs gs marker os functions sample = true ->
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
  intros Selected Checked Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest.
  destruct (entry (LinkedSafety.accepted image choices runtime V first passed) extra index ks e fs gs marker os functions sample
    (EntryLinked.inventory image choices runtime V start first passed) Selected Checked Agree Pages Issued Rep Lock
    Empty Provider Stable Additional Keep Library Honest)
    as (Entry & Outside & Globals & Space & Roots & Local & Packets & Services & Sound).
  exact (JointLabel.linked_memory_safe_at_label (extra:=extra) image choices runtime V start first passed
    Entry Outside Globals Space Roots Local Packets Library Services Sound).
Qed.
End Start.
