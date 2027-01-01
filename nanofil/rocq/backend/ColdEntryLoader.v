(** The loader installs the patches for all the tables in one memory.
    For each [[getter]] call, the inventory identifies the patch whose
    protected cells the first function must keep. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdEntry ColdEntryHistory ColdMemory ColdScan ColdProvider Frozen FrozenCold
  DirectManifest NextChoice ImageEnvironment BufferedOrigin PrivateHeap.
Import ListNotations.

Section Load.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.

(** The scan checks aliases in every file. A link can therefore choose
    any destination without invalidating the table's permission. *)
Theorem root start first ps :
  built (files start) -> BufferedOrigin.source (at_file V start) (program (files start)) first BufferedOrigin.ordinary ->
  PrivateHeap.registered extra (call_memory first) -> call_memory first = ColdMemory.logical data hs s ps ->
  ColdMemory.check data hs s ps = true -> ColdScan.inventory raw locate relocate V providers T data hs s frames gs = Some ps ->
  ColdScan.check raw locate relocate V providers T data hs s frames gs start (call_arguments first) = true ->
  ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs start BufferedOrigin.ordinary first.
Proof.
  intros Good Source Roots Memory Test Rows Scan k n j q g a its pc Hit At.
  pose proof (ColdScan.listed raw locate relocate V providers T data hs s frames gs ps k n j q g a its pc Rows Hit At) as InList.
  destruct (ColdScan.accepted raw locate relocate V providers T data hs s frames gs start (call_arguments first) Scan)
    as (patches & Found & _ & All). rewrite Rows in Found. injection Found as <-.
  pose proof (All _ _ InList) as Isolated.
  destruct (ColdScan.parts _ _ _ _ _ _ _ _ Isolated) as (Exclusive & Main & _).
  pose proof (proj2 (proj2 (ColdScan.declared raw locate relocate V providers T data hs s frames gs k n j q g a its Hit))) as Init.
  destruct (ColdMemory.root data hs s ps _ _ Test InList) as (Regions & Clean & Cells).
  rewrite <- Memory in Regions,Clean,Cells. split; [now rewrite map_length in Exclusive|].
  refine (ColdEntry.root extra raw V providers start first data hs s frames gs _ _ _ _ _ _
    Good Source Roots Init Main _ Regions Clean Cells).
  intros src key dst f Link. exact (ColdScan.linked _ _ _ _ _ _ _ _ _ _ _ _ Isolated Link).
Qed.
End Load.
