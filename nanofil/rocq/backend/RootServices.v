(** The adapter starts at the public call but lends the helper only
    the physical packet. The image checks both facts at entry. *)
From Stdlib Require Import List.
From Backend Require Import SelectCrossEdge SelectRouting SelectRuntime FunctionImage ImageViews.
From Backend Require ImagePolicy ImageOrigin PacketDriver NextChoice DirectManifest.

Lemma services {count} (raw : Fin.t count -> file) locate units relocate V providers i D Linked grants c :
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  let A := files i in let w := active_world V i D in
  let mode := PacketDriver.mode (extra:=nil) raw locate units relocate V providers i D Linked grants in
  entry files locate relocate w i c ->
  sites_for_by (fun p u => SelectRouting.reaches mode c p u /\
    forall line, nth_error (code A) p = Some line -> stays mode line u)
    (fun x => locate x = None) w (program A) (ImageOrigin.lender c) (addr A).
Proof.
  intros files A w mode (_ & _ & _ & Sites).
  exact (ImagePolicy.lender_sites files locate relocate w i c Sites).
Qed.
