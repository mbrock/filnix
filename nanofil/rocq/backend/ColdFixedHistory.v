(** The caller carries the entry bytes for every checked table. The call line selects the table whose history the getter needs. *)
From Stdlib Require Import Bool List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Gimso SelectRuntime SelectCrossEdge ImageViews.
From Backend Require ColdEntryHistory ColdFixedGetter.
Section History.
Context {count:nat} {extra:list Values.ptr}.
Theorem history raw locate units relocate (V : @views count) providers start first T data hs s frames gs i D how c :
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c ->
  ColdFixedGetter.history (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D how c.
Proof.
  intros All Entry n j q g a its pc u Old New Check At Hit Prefix.
  exact (ColdEntryHistory.saved (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c n j q pc u All At).
Qed.
End History.
