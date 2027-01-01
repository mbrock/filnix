(** The caller chooses the child's argument binding when it sends
    the call. A matching signature selects registers. An adapter uses
    the converted prefix and keeps the original packet as a snapshot. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectImport Amd64File SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin ColdEntry ColdHistory DirectManifest FastEvent GenericMiss LinkedPacket NextChoice.

Section Image.
Context {count : nat} {extra : list ptr} (raw : Fin.t count -> file) (V : @views count)
  (providers : list (name * Fin.t count)).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let pass := ColdHistory.pass (extra:=extra) raw V providers.
Let sent := ColdEntry.sent extra raw V providers.

Lemma fast i D c how j q d site b xs ys m p u F thread :
  FastEvent.fast_ask_roots extra L (active_world V i D) (files i) (files j) c how site b xs ys m p u F thread d q ->
  sent i how c site xs m ->
  pass i D c how j j d (invoke b ys m u (address_of (addr (files i)) (S p))) BufferedOrigin.ordinary.
Proof.
  intros (Hit & _ & _ & _ & _ & _ & [Link _] & _ & _ & _ & Conv & _) Sent.
  right. split; [reflexivity|]. exists site,xs,ys,None.
  split; [exact Sent|]. split; [exact Link|]. split; [exact Conv|].
  apply FastEvent.fixed_frame. destruct (variadic_func (callee b)) eqn:Var;
    [rewrite (LinkedPacket.variadic_unmatched _ _ Var) in Hit; discriminate|exact Var].
Qed.

Lemma packet locate relocate i p u j q D c how d a site cfg F xs ys words :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  sent i how c site xs (call_memory a) ->
  indirect_call_conv (call_function a) (site_result site) (site_args site) xs = Some (Converted ys words) ->
  pass i D c how j j d (BufferedOrigin.with_arguments a (if variadic_func (call_function a) then xs else ys))
    (BufferedOrigin.packet ys xs).
Proof.
  intros (_ & _ & _ & _ & _ & args & f & sym & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Link & _ & _ & _ & _ & _ & Raw & _) Sent Conv.
  right. split; [reflexivity|]. exists site,xs,ys,words.
  split; [exact Sent|]. split; [now rewrite Raw|]. split; [exact Conv|reflexivity].
Qed.
End Image.
