(** The helper returns nine at a registered call. The receipt describes
    the same machine result and leaves the entire IR memory intact. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Gimso SelectRuntime SelectImport
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut LibraryPolarity Returning.
From Backend Require SelectNine SelectCrossExample ColdReply.
Import ListNotations.
Local Open Scope Z_scope.

Example framed_nine :
  call_helper run impl at_call = Some (nine at_call) /\
  ColdReply.receive (extra:=nil) shared env SelectCrossExample.edge [WInt 0] ArenaEntry.m
    frame saved_bytes child resume (nine at_call).
Proof.
  destruct reached_packet as (Entry & Reg & Call). split; [exact Call|].
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & Valid & Enter & Prov).
  exists (Semantics.Ret (WInt 9)),ArenaEntry.m. split.
  - destruct Prov as [(_ & _ & Base & _ & Smaller & _) _].
    exact (deliver row [WInt 0] ArenaEntry.m resume at_call frame input saved_bytes eq_refl Base Cont Smaller Valid Enter Reg).
  - split; [|intros p No x Cell Align; reflexivity].
    apply SelectNine.effect_nine; [|reflexivity].
    destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _). exact Canon.
Qed.
