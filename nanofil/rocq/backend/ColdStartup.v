(** The first function sees initialized pointers even when the machine
    has yet to run a single [[getter]]. The loader checks the caller's
    packet and retained heap against that same IR memory. It takes the
    machine bytes and the list of [[root|roots]] from the original snapshot. *)
From Stdlib Require Import List Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectFootprint SelectCrossEdge FunctionImage ImageViews HeapCheck Frozen Physical EntryPacket EntryBridge.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint Ownership Resolution SelectReturn
  LinkedSafety ImageBuild ImageEnvironment EntrySeparation ImageExtended PacketWords PacketRoot
  EntryLinked EntryLoader EntryChecked EntryDecision EntryRuntime FixedActivation PrivateHeap
  DirectInventory CheckedStart ColdMemory ColdScan ColdTable ColdAliases ColdEntryHistory ColdEntryLoader.

Definition first data hs s v label f n a ps :=
  mkFunctionCall label f (converted n a) (ColdMemory.logical data hs s ps) (set_bytes (byte_at s) v).

Section Start.
Context (image : LinkedSafety.linked_image) (choices : LinkedSafety.routing_choices image)
  (runtime : ImageEnvironment.helpers) (V : @views (LinkedSafety.size image))
  (start : Fin.t (LinkedSafety.size image)).
Context (data : list object) (hs : list handle) (s : store) (machine0 : machine)
  (label : String.string) (f : func) (n : Z) (a : oid).
Let v := set_bytes (byte_at s) machine0.
Let T := LinkedSafety.symbols image.
Let base := LinkedSafety.image_base image.
Let count := LinkedSafety.size image.
Let points := LinkedSafety.addresses image.
Let names := LinkedSafety.providers image choices.
Let locate := Ownership.locate count points base.
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let w := at_file V start.
Variable ok : ImageBuild.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count = true.
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Context (extra : list Values.ptr) (e : oid) (frames : list Frozen.frame) (gs : list Frozen.global).
Let ks := retained data frames gs hs.

(** The ordinary entry test already checks the heap. Give it the new
    shadow rows and payload, but keep the machine and its retained keys
    unchanged. Only the retained objects have to agree byte for byte. *)
Definition tests ps marker os functions sample :=
  ColdMemory.check data hs s ps && DirectInventory.check w (program (files start)) v &&
  CheckedStart.tests image choices runtime V start (ColdMemory.shadows data ps) hs
    (ColdMemory.payload s ps) v label f n a ok extra ks e frames gs marker os functions sample.

Definition scan := ColdScan.check raw locate relocate V names T data hs s frames gs start.

(** The caller sends an environment pointer even though the first
    function takes only two arguments. Check the full packet first.
    Dropping the last pointer and narrowing the count introduce no aliases. *)
Lemma converted_scan : scan (sent n a e) = true -> scan (converted n a) = true.
Proof.
  unfold scan,ColdScan.check.
  destruct (ColdScan.inventory raw locate relocate V names T data hs s frames gs) as [rows|]; [|discriminate].
  rewrite !forallb_forall. intros All r Member. specialize (All r Member).
  unfold ColdScan.isolated in *. rewrite !andb_true_iff in *.
  destruct All as [[Exclusive Packet] Files]. split; [split; [exact Exclusive|]|exact Files].
  unfold ColdTable.aliases,ColdAliases.check in Packet |- *.
  cbn [sent converted EntryPacket.ptr forallb] in Packet |- *.
  rewrite !andb_true_iff in Packet |- *. tauto.
Qed.

Definition prepare marker os functions sample :=
  match ColdScan.inventory raw locate relocate V names T data hs s frames gs with
  | Some ps => if scan (sent n a e) && tests ps marker os functions sample then Some ps else None
  | None => None end.

Variable ps : list ColdMemory.patch.
Let m := ColdMemory.logical data hs s ps.
Let c := first data hs s machine0 label f n a ps.

(** Each getter check inspects one table in isolation. The heap test
    below covers the memory after the loader installs all the tables. *)
Lemma heap marker os functions sample : tests ps marker os functions sample = true ->
  heap_ok ks m v = true.
Proof.
  unfold tests. rewrite !andb_true_iff. intros [_ Checked].
  unfold CheckedStart.tests in Checked.
  destruct (Ownership.locate _ _ _ (SelectReturn.caller_pc v)) in Checked; [discriminate|].
  rewrite !andb_true_iff in Checked. destruct Checked as [[[[[[_ Decision] _] _] _] _] _].
  apply EntryDecision.exact_checks in Decision as (_ & _ & Test & _).
  unfold EntryChecked.test in Test. rewrite !andb_true_iff in Test. now destruct Test as [[[[Heap _] _] _] _].
Qed.

(** The admission proof supplies the source of the first call. The
    library's private roots come from the same entry test, so the loader
    needs no separate promise about aliases in the initial memory. *)
Theorem entry index marker os functions sample :
  EntryLinked.select (LinkedSafety.modules image (Ownership.number count start)) index = Some (f,label) ->
  prepare marker os functions sample = Some ps ->
  EntryLoader.agrees T (Ownership.number count start) w ->
  backed v -> authorized w (keep ks) -> represents_memory w v m ->
  lock_state w (bytes v) (tls v) = released -> registered_frame w = empty_frame ->
  EntryCore.provider w v ->
  (Joint.locals raw V names = true -> SelectRuntime.stable (shared_world V)) ->
  EntrySeparation.additional w ks m v -> PacketWords.preserved raw V names v ->
  ImageEnvironment.library_sound T runtime ->
  (data_links w (rt (files start)) -> EntryRuntime.facts w (rt (files start)) v -> honest w (rt (files start))) ->
  FixedActivation.admission w (files start) c /\ locate (SelectReturn.caller_pc v) = None /\
  ImageExtended.globals files V m /\ PacketRoot.stack_space w (BufferedOrigin.lender c) /\
  PrivateHeap.registered extra m /\ Joint.LocalRoot raw V names start c /\ Joint.PacketLoad raw V names locate relocate /\
  direct_services files locate V /\ honest w (rt (files start)) /\ heap_ok ks m v = true /\
  scan (sent n a e) = true /\ scan (call_arguments c) = true /\
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V names T data hs s frames gs start BufferedOrigin.ordinary c.
Proof.
  intros Selected Prepared Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest.
  unfold prepare in Prepared.
  destruct (ColdScan.inventory raw locate relocate V names T data hs s frames gs) as [rows|] eqn:Rows; [|discriminate].
  destruct (scan (sent n a e) && tests rows marker os functions sample) eqn:Pass; [|discriminate].
  injection Prepared as Eq. subst rows.
  apply andb_true_iff in Pass as [Packet Tests].
  pose proof (converted_scan Packet) as Scan.
  pose proof (heap _ _ _ _ Tests) as Heap.
  unfold tests in Tests. rewrite !andb_true_iff in Tests. destruct Tests as [[Memory Inventory] Checked].
  destruct (CheckedStart.entry image choices runtime V start (ColdMemory.shadows data ps) hs
    (ColdMemory.payload s ps) v label f n a ok extra index ks e frames gs marker os functions sample
    Inventory Selected Checked Agree Pages Issued Rep Lock Empty Provider Stable Additional Keep Library Honest)
    as (Entry & Outside & Globals & Space & Roots & Local & Packets & Services & Sound).
  pose proof (ImageBuild.sound T base _ _ points count ok (LinkedSafety.choose image choices) runtime
    (fun _ _ => None) Library start) as Good.
  pose proof (proj1 (FixedActivation.initial w (files start) c Entry)) as Source.
  pose proof (ColdEntryLoader.root (extra:=extra) raw locate relocate V names T data hs s frames gs start c ps
    Good Source Roots eq_refl Memory Rows Scan) as Carries.
  exact (conj Entry (conj Outside (conj Globals (conj Space (conj Roots (conj Local
    (conj Packets (conj Services (conj Sound (conj Heap (conj Packet (conj Scan Carries)))))))))))).
Qed.
End Start.
