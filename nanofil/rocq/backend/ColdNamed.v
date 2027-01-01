(** A named call can reach an ordinary [[getter]] or a getter that
    relocates a read-only table. The route check must admit both cases.
    The library still supplies contracts only for the ordinary getters.
    The loader accounts for the table getters from its initial snapshot. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values.
From Backend Require Import Amd64Machine SelectTerms SelectCrossEdge FunctionImage ImageViews Frozen.
From Backend Require LinkedSafety ImageBuild ImageEnvironment Ownership Resolution Placement
  DirectManifest NextChoice PacketManifest DirectEntry Joint JointFamilies MixedCalls Indirect
  PortableStart ColdAlternative ColdRequest ColdMemory ColdStartup SelectReturn LinkedStack
  JointBuildFacts LocalNested JointRoot SendCut.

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
Context (abort : Indirect.decoder) (extra : list Values.ptr) (frames : list Frozen.frame)
  (gs : list Frozen.global) (ps : list ColdMemory.patch).
Let raw := ImageBuild.files T base (LinkedSafety.modules image) (LinkedSafety.listings image)
  points count ok (LinkedSafety.choose image choices) runtime (fun _ _ => None).
Let files := NextChoice.image raw (DirectManifest.owner names) V.
Let locate := Ownership.locate count points base.
Let units i := LinkedSafety.link_unit image (Ownership.number count i).
Let relocate i := Resolution.resolve T (LinkedSafety.relocations image) (Ownership.number count i).
Let first := ColdStartup.first data hs storage machine0 label f n a ps.
Let arms := MixedCalls.arms raw units relocate V names (PortableStart.pointer raw V names marks) abort.
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).

(** The first call uses the logical contents of all accepted tables.
    Its return address still comes from the original machine. Each child
    inherits the same stack bound regardless of which getter it calls. *)
Theorem named_with :
  Resolution.check T base (LinkedSafety.listings image) points count (LinkedSafety.link_unit image)
    (LinkedSafety.relocations image) (LinkedSafety.choose image choices) = true ->
  Placement.check T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count
    (LinkedSafety.link_unit image) (Resolution.resolve T (LinkedSafety.relocations image)) (LinkedSafety.spans image) = true ->
  PacketManifest.providers_ok raw units V names locate relocate = true ->
  forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true ->
  Joint.checked_with raw units V names locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) = true ->
  ImageEnvironment.library_sound T runtime ->
  locate (SelectReturn.caller_pc (set_bytes (byte_at storage) machine0)) = None ->
  Joint.LocalRoot raw V names start first -> Joint.PacketLoad raw V names locate relocate ->
  LinkedStack.on_stack raw V names start first ->
  image_linked files locate units relocate /\
  SendCut.named_with (extra:=extra) (loader:=loader) (arms:=arms) raw V names locate units relocate library provide marks start first.
Proof.
  intros Resolve Place Providers Inventory JointCheck Library Outside Local Packets Stack.
  destruct (JointBuildFacts.world T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    (LinkedSafety.choose image choices) runtime (LinkedSafety.link_unit image) (LinkedSafety.relocations image)
    (LinkedSafety.spans image) V names start first Resolve Place Library Outside)
    as (Good & Placed & Linked & Envs & _).
  split; [exact Linked|]. split; [exact Good|]. split; [exact Placed|]. split; [exact Envs|].
  split; [exact (LocalNested.next_targets files (DirectManifest.owner names) Good (fun _ => eq_refl))|].
  split; [exact (JointRoot.laws _ _ _ _ _ Local)|]. split; [exact Providers|]. split; [exact Inventory|].
  split; [exact (PortableStart.checked_calls raw locate V names marks units relocate library provide abort JointCheck)|].
  split; [exact (PortableStart.routed raw V names marks units relocate abort Good)|]. split; [exact Packets|].
  split; [exact (LinkedStack.child_with (extra:=extra) (loader:=loader) raw units V names locate relocate start first Stack)|].
  intros; reflexivity.
Qed.
End Start.
