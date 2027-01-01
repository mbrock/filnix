(** A call to a library function can use a fast service or an adapter.
    Only a successful reply needs to preserve atomic slots. The tag
    comparison determines which promise the caller uses. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Values ExternalMachine.
From Backend Require Import SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdRequest ColdOutsideInvoke DirectManifest JointFamilies NextChoice
  OpenIR OutsideChoice OutsideEvidence OutsideRow OutsideService.

Section Image.
Context {count:nat} {extra:list ptr} {arms:JointFamilies.tests count} {loader:option ColdRequest.snapshot}.
Variable raw : Fin.t count -> file.
Variable locate : Z -> option (Fin.t count * nat).
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let abort := JointFamilies.abort arms.
Definition replies shared := match loader with
  | None => True
  | Some _ =>
    (forall i D n base g generic key d args, let w := active_world V i D in
      owner n = None -> OutsideRow.row (OpenIR.E_roots extra) files locate i w abort
        n base g generic key OutsideRow.Adapter (OutsideRow.object_tag w n) d args ->
      ColdOutsideInvoke.success (extra:=extra) files i w n base g generic key d args) /\
    (forall i D pc n base sig call how c l xs g x key, let w := active_world V i D in
      owner n = None -> ExternalMachine.site_name call = n ->
      OutsideEvidence.row (extra:=extra) raw locate V providers abort shared i pc n base sig
        (ExternalMachine.site_result call) (ExternalMachine.site_args call) ->
      OutsideChoice.selected owner files locate i w shared call sig g x key ->
      forall v, OutsideService.framed (extra:=extra) files locate i w shared how c l call xs g sig x key pc v)
  end.
End Image.
