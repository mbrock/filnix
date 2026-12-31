(** A function can keep local objects alive while a callee runs.
    The callee's receipt lets us restore the caller's record of those
    objects in the memory that the callee returns. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge ImageViews Located LocalNested.
From Backend Require Joint DirectManifest NextChoice SelectInv SelectReserved SelectProjection
  SelectImportRoots SelectLibraryLocals ImageExtended LocalLinked LinkedIR History.
Import ListNotations.
From Backend Require PrivateCalls PrivateHeap.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Definition waiting l := lf_locals (lc_frame l) ++ flat_map (fun p => lf_locals (fst p)) (lc_callers l).
Record suspended i D c l site xs : Prop := {
  bank : SelectInv.balance (active_world V i D) true c (lc_frame l) (lc_callers l) (lc_mem l);
  rows : SelectReserved.local_rows (active_world V i D) (lc_mem l) (waiting l);
  sources : ImageExtended.needs files L i -> input files (env (files i)) site xs (lc_mem l);
  charged : forall b, SelectProjection.saved_row (SelectImportRoots.waiting_calls l site) b -> ImageExtended.needs files L i;
  private : PrivateHeap.registered extra (lc_mem l)
}.
Lemma resume i D c l site xs o t : suspended i D c l site xs ->
  Joint.receipt (extra:=extra) raw V providers i D l site xs o t ->
  SelectInv.balance (active_world V i D) true c (lc_frame l) (lc_callers l) t /\
  SelectLibraryLocals.scoped (SelectImportRoots.waiting_calls l site) (lc_mem l) t.
Proof.
  intros [B R S N _] [_ [[_ Pay] More]]. split.
  - exact (Pay c (waiting l) R B).
  - intros b n Saved. exact (proj1 (More (N b Saved)) b n Saved).
Qed.
Lemma pop i D c l site xs o t : targets files L -> suspended i D c l site xs ->
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env (files i)) site xs (lc_mem l) o t ->
  History.paid (active_world V i D) (lc_mem l) t -> Joint.receipt (extra:=extra) raw V providers i D l site xs o t.
Proof.
  intros T [_ _ S _ Roots] A P. split; [exact A|]. split; [exact P|]. intro N.
  destruct (PrivateCalls.linked files L extra T _ _ _ _ _ _ (conj Roots (proj1 A)) (S N)) as (_ & _ & G & (_ & Aux & Words) & Rows & Result).
  split; [exact (scoped _ _ Rows _)|]. split; [exact G|]. split; [exact Aux|].
  destruct Result as [(ys & Packet)|(ys & -> & _)]; [|destruct ys as [|x [|y zs]]; first [exact I|exact Words]].
  destruct (site_result site),o; first [contradiction|exact I|exact Words].
Qed.
End Image.
End PrivateRoots.
