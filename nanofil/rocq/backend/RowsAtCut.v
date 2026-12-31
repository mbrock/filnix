(** A library call must preserve local objects in older frames as
    well as in the current one. The suspended caller records the
    source of each object that must survive. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge ImageViews Located.
From Backend Require DirectManifest NextChoice LibraryReceipt SelectLocalPrefix SelectLibraryRoom
  LiveReturn ImageExtended SelectProjection SelectImportRoots.
Import ListNotations.
From Backend Require PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma rows {count:nat} (raw:Fin.t count -> file) V providers i D c l site xs :
  let A := NextChoice.image raw (DirectManifest.owner providers) V i in
  LiveReturn.suspended (extra:=extra) raw V providers i D c l site xs ->
  In (IFunc (lf_fn (lc_frame l))) (program A) ->
  (local_objects (lf_fn (lc_frame l)) <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] ->
    SelectLibraryRoom.nesting (program A) = true) ->
  LibraryReceipt.rows (extra:=extra) true (program A) (env A) l site xs.
Proof.
  intros A [_ _ Sources Charged Roots] InFile Paid. split.
  - intros b (k & lf & pd & x & n & At & Decl & Read).
    assert (Saved : SelectProjection.saved_row (SelectImportRoots.waiting_calls l site) b).
    { exists (S k),lf,pd,x,n. exact (conj At (conj Decl Read)). }
    destruct (Sources (Charged b Saved)) as (_ & _ & _ & Ok & _). exact (PrivateHeap.sources _ _ _ _ Roots Ok).
  - intro Local. split; [reflexivity|]. split; [|exact (Paid Local)].
    destruct (Sources (ImageExtended.own (NextChoice.image raw (DirectManifest.owner providers) V) _ i _ InFile Local)) as (_ & _ & _ & Ok & _). exact (PrivateHeap.sources _ _ _ _ Roots Ok).
Qed.
End PrivateRoots.
