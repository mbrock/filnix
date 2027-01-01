(** A linked program can read a relocated table before calling a
    function through a pointer. The loader checks the [[getter]] and
    the pointer call against one snapshot. A variadic adapter can
    also call another function, in which case we need a rule for
    entering the checked body with its converted arguments. *)
From Stdlib Require Import List ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Compiled Regs SelectDriver SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint DirectBuild
  Ownership Resolution LinkedSafety ImageBuild ImageEnvironment EntrySeparation
  DirectGrants PacketWords EntryLinked EntryLoader MixedCalls IndirectStartup Indirect
  PortableStart RemoteFixedSite RemoteVariadic RemoteMiss OutsideCheck LinkedStack
  LocalRule DirectGetter FixedActivation SendCut PortableCrossing RemoteDispatchMiss
  ColdAlternative ColdRequest ColdMemory ColdStartup ColdPortable ColdNamed ColdHandlers
  ColdImage ColdPublic ColdStandard ColdFixedExternal ColdAdapterCases ColdBuffered LocalStartup
  PacketPointer PacketPointerRows PointerFrames.

Section Start.
Context (image : LinkedSafety.linked_image) (choices : LinkedSafety.routing_choices image)
  (runtime : ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start : Fin.t (LinkedSafety.size image)).
Context (data : list object) (hs : list handle) (storage : store) (machine0 : machine)
  (label : String.string) (f : func) (n : Z) (a : oid).
Let T := LinkedSafety.symbols image.
Let base := LinkedSafety.image_base image.
Let count := LinkedSafety.size image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Let marks := LinkedSafety.marks image choices.
Let library := LinkedSafety.library image choices.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Context (abort : Indirect.decoder) (shared : Z -> option String.string)
  (extra : list Values.ptr) (e : oid) (frames : list Frozen.frame) (gs : list Frozen.global)
  (ps : list ColdMemory.patch).
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let owner := DirectManifest.owner names.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let locate := Ownership.locate count points base.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let first := ColdStartup.first data hs storage machine0 label f n a ps.
Let v := set_bytes (byte_at storage) machine0.
Let w := at_file V start.
Let m := ColdMemory.logical data hs storage ps.
Let ks := retained data frames gs hs.
Let request := @IndirectStartup.calls count.
Let ptr := PortableStart.pointer raw V names marks.
Let read := RemoteFixedSite.loaded raw V names T request ptr v.
Let arms := MixedCalls.arms raw units relocate V names ptr abort.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let plain := DirectGetter.provided files locate relocate V.
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.
Let named := SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V names locate units relocate library provide marks start first.

(** The check of the sender covers the adapter even if its caller has
    since visited other tables. The destination's listing is needed
    only when the converted body can make nested calls. *)
Theorem safe nested index marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  ColdPortable.prepare image choices runtime V start data hs storage machine0 label f n a ok abort shared
    extra e frames gs nested marker os functions sample = Some ps ->
  IndirectStartup.preserved raw V names T request v -> RemoteFixedSite.preserved raw V names T request ptr v ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v -> (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime -> LinkedStack.on_stack raw V names start first ->
  DirectBuild.stack_contract T runtime (BufferedOrigin.lender first) ->
  DirectGrants.guarded_grants files V first locate relocate ->
  ColdImage.lends (extra:=extra) raw locate units relocate V names start first T data hs storage frames gs ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V names locate relocate library plain marks start first ->
  LocalStartup.preserved raw units relocate V names v ->
  (forall i listing x, force_pieces (module_code_allocated (program (files i))) = Some listing ->
    In x (items (program (files i))) -> ptr i listing x = true -> Indirect.clear raw V names i x) ->
  (forall i listing x, force_pieces (module_code_allocated (program (files i))) = Some listing ->
    In x (items (program (files i))) -> ptr i listing x = true -> forall D addr lw cap,
    PacketPointer.classified raw V names i D PacketPointer.outside T addr lw cap ->
    PacketPointerRows.answers (extra:=extra) (arms:=arms) raw locate V names shared i listing x T cap) ->
  PointerFrames.replies (extra:=extra) (arms:=arms) (loader:=loader) raw locate V names shared ->
  ColdFixedExternal.replies (extra:=extra) raw locate units relocate V names library marks start first T data hs storage frames gs ->
  ColdAdapterCases.replies (extra:=extra) raw locate units relocate V names library marks start first T data hs storage frames gs ->
  ColdBuffered.replies (extra:=extra) raw locate units relocate V names library marks start first T data hs storage frames gs ->
  (nested = true -> forall Linked Services, named -> FixedActivation.admission w (files start) first ->
    PortableCrossing.loader raw locate units relocate V names library read ptr = true ->
    PortableStart.listings raw locate units relocate V names library marks read = true ->
    (forall i, RemoteVariadic.stable V read i) ->
    ColdHandlers.nonfixed (extra:=extra) (arms:=arms) raw locate units relocate V names start first T data hs storage frames gs Linked Services) ->
  ColdPublic.memory_safe (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Proof.
  intros Selected Prepared Held More Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep
    Library Stack Maps Grants Lend Supply Preserve Clear Reply Frames Fixed AdapterReplies Buffered Nested.
  destruct (ColdPortable.parts image choices runtime V start data hs storage machine0 label f n a ok abort shared
    extra e frames gs nested marker os functions sample ps Prepared)
    as (Start & Resolve & Place & Providers & Inventory & JointCheck & Valid & Dispatch & LocalTest & Objects).
  pose proof (Indirect.build T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    (LinkedSafety.choose image choices) runtime V names start) as Reg.
  assert (Low : forall name, function_lower (shared_world V) name = ImageEnvironment.lower T name).
  { intro name. exact (f_equal (fun lower => lower name) (proj1 (proj2 Agree))). }
  destruct (ColdStartup.entry image choices runtime V start data hs storage machine0 label f n a ok extra e frames gs
    ps index marker os functions sample Selected Start Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep
    Library (fun _ _ => Stack start (registered_frame w) (fun x X => or_introl X)))
    as (Admission & Outside & Globals & Space & Roots & Local & Packets & Services & _ & _ & _ & _ & Tables).
  destruct (ColdNamed.named_with image choices runtime V start data hs storage machine0 label f n a ok abort extra frames gs ps
    Resolve Place Providers Inventory JointCheck Library Outside Local Packets Stack) as [Linked Named].
  refine (ColdImage.safe (extra:=extra) (arms:=arms) raw locate units relocate V names library marks read
    start first T data hs storage frames gs Linked Services Admission Outside Globals Space Roots Local Tables Named
    (LocalRule.raw_call raw units relocate V names) _ _ Stack
    (fun i => proj1 (DirectBuild.on_helpers T runtime (BufferedOrigin.lender first) (Ownership.number count i)) Maps)
    Grants Lend Supply (ColdStandard.select (extra:=extra) raw locate units relocate V names library marks start first
      T data hs storage frames gs abort shared v nested Linked Services Named Admission Grants Supply Stack Reg Low
      Valid Dispatch LocalTest Objects Preserve Held More Clear Reply Frames Fixed AdapterReplies Buffered)).
  - destruct nested.
    + apply andb_true_iff in Dispatch as [Load Listings].
      pose proof (RemoteFixedSite.stable_loaded raw V names T request ptr v Held More) as Stays.
      pose proof (fun k => proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load k (Ownership.full _ k))) as Rows.
      right. split; [intro i; exact (conj (proj1 (Rows i)) (Stays i))|].
      split; [|exact (Nested eq_refl Linked Services Named Admission Load Listings Stays)].
      intros i D c how k p u q B b prev recv Adapter Event.
      destruct (proj1 Named i) as (_ & _ & (src & Built & _) & _).
      pose proof (RemoteDispatchMiss.checked raw locate units relocate V names library read k i src (proj2 (Rows k)) Built) as Checked.
      destruct (RemoteDispatchMiss.provider (extra:=extra) raw locate units relocate V names library read k i src p u q B b prev D c how recv
        (proj1 Named i) (Stays k) Checked Event Adapter) as [[s Row] _].
      exact (proj1 (RemoteVariadic.inspected raw owner V locate read k i _ _ s D (Stays k) Row)).
    + left. exact (RemoteFixedSite.ready raw locate V names T request ptr v Dispatch Held More).
  - intros i listing x Build Member On.
    pose proof (proj1 (PortableStart.supply raw locate V names marks T shared v i listing x Valid Objects Held Build Member On)) as Pass.
    unfold PortableStart.caller,OutsideCheck.check in Pass. apply andb_true_iff in Pass as [_ Check].
    exists T,(OutsideCheck.outside raw locate V names T shared i). exact (conj Low Check).
Qed.
End Start.
