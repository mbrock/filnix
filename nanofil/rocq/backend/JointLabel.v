(** A caller can enter a fixed function directly or pass its arguments
    in a packet to the public [[fast-generic-convention|adapter]]. The
    caller must keep the incoming pointers alive in a linked frame.
    [BufferedLabel.fixed_rows] proves that the adapter and its calls
    respect that frame.

    In [MainAdmission.admitted_start] the caller holds a function object
    and a data root. [MainInstance.instance] applies the theorem to that
    two-file image.
    [MainRefusal.refused] shows that a start with no caller frame cannot
    meet the entry condition. Neither real libc start we captured meets it yet:
    [Special.edge] shows that the thread object and the jump buffer
    reachable from libc's frame are outside the heap relation until it
    supports special objects. [LinkedSafety.linked_memory_safe] remains
    the published guarantee. *)
From Stdlib Require Fin.
From Nanofil Require Values.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require DirectManifest NextChoice Joint DirectBuild Ownership Resolution SelectReturn
  LinkedSafety BufferedLabel FixedActivation BufferedOrigin ImageBuild ImageEnvironment PacketRoot
  DirectGrants FixedAgreement NativeEntry GenericMiss ImageExtended PrivateHeap.

(** At a fast root every called activation uses the old two-way rule.
    The checker excludes signature misses, so a call cannot reach a
    fixed function's packet adapter. *)
Corollary fast_source {count : nat} (files : Fin.t count -> file) locate units relocate V L start first i D c how w md :
  (forall j, built (files j)) -> ImageExtended.agrees first ->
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

(** The checked image fixes the code, line addresses and providers.
    The stack contract follows the physical caller. A packet takes
    the place of the stack arguments of a fast call. The library can
    also use the private [[root|roots]] it registers at entry. The same
    list governs its effects throughout the call history. *)
Theorem linked_memory_safe_at_label {extra : list Values.ptr} (image : LinkedSafety.linked_image)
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
  FixedActivation.admission W (files start) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None ->
  ImageExtended.globals files V (call_memory first) -> PacketRoot.stack_space W physical ->
  PrivateHeap.registered extra (call_memory first) ->
  Joint.LocalRoot raw V names start first -> Joint.PacketLoad raw V names locate relocate ->
  ImageEnvironment.library_sound T runtime -> direct_services files locate V -> honest W (rt (files start)) ->
  DirectBuild.stack_contract T runtime physical -> DirectGrants.guarded_grants files V first locate relocate ->
  Joint.RuntimeAtChild_roots (extra:=extra) raw units V names locate relocate start first ->
  Joint.Supply_roots (extra:=extra) raw units V names locate relocate (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first ->
  ImageExtended.safe_extended_roots (extra:=extra) files locate units relocate V (NextChoice.links files (DirectManifest.owner names)) start first.
Proof.
  intros T base count points names selection unit_at patches ok raw files locate units relocate W physical
    Admission Outside Globals Space Roots Locals Packets Library Services Honest Stack Loans Child Supply.
  destruct (LinkedSafety.checks image choices runtime V start first passed) as (Resolve & Place & Providers & Inventory & Checked).
  exact (BufferedLabel.supplied_image_at_label (extra:=extra) T base (LinkedSafety.modules image) (LinkedSafety.listings image) points count ok
    selection runtime unit_at patches (LinkedSafety.spans image) V names (LinkedSafety.library image choices)
    (LinkedSafety.provide image choices) (LinkedSafety.marks image choices) start first Resolve Place Providers
    Inventory Checked Library Services Honest Admission Outside Globals Space Stack Loans Roots Locals Packets Child Supply).
Qed.
