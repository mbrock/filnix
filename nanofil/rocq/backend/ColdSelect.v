(** The machine can reach a function through its direct label or
    through a public adapter. The binding tells us which arguments
    the caller supplied. All three entry proofs restart the cursor
    under the same policy, even after a relocated [[getter]] returns. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdRows ColdCrossing ColdDirect ColdAdapter ColdBuffer ColdRequest
  Frozen ImageEnvironment JointFamilies Joint SendCut DirectManifest NextChoice LibraryOffer
  DirectGrants BufferedOrigin PacketRoot.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let ptr := JointFamilies.ptr arms.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.

(** The scan admits both ordinary providers and relocated tables.
    Only the ordinary providers need the original getter contract. *)
Theorem standard :
  SendCut.named_with (extra:=extra) (arms:=arms) (loader:=loader) raw V providers locate units relocate library provide marks start first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  ColdRows.dynamic (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services (JointFamilies.dyn arms) ->
  ColdRows.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first T data hs storage frames gs Linked Services ->
  ColdRows.getter (extra:=extra) (arms:=arms) raw locate units relocate V providers provide start first T data hs storage frames gs Linked Services ->
  ColdRows.cases (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first T data hs storage frames gs Linked Services ->
  ColdRows.packet (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first T data hs storage frames gs Linked Services ->
  ColdCrossing.select (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr Linked Services.
Proof.
  intros Checks Grants Supply (Fixed & Adapter & Buffered) External Getter Cases Packet i D c how p Valid Entry Held At.
  destruct (BufferedOrigin.fixed_buffer c) eqn:Buffer.
  - exact (ColdBuffer.buffered (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks
      start first T data hs storage frames gs Linked Services Checks Supply Buffered Packet i D c how p Grants Buffer Entry Held At).
  - specialize (Valid Buffer). subst how. destruct (PacketRoot.adapter c) eqn:Test.
    + exact (ColdAdapter.adapter (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks
        start first T data hs storage frames gs Linked Services Checks Supply Adapter Cases Grants i D c p Entry Held Test At).
    + pose proof Entry as (_ & _ & [Ready _] & _). unfold BufferedOrigin.source in Ready. rewrite Buffer,Test in Ready.
      exact (ColdDirect.direct (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
        start first T data hs storage frames gs Linked Services Checks Fixed Getter External i D c p Grants Entry Held Ready At).
Qed.
End Image.
