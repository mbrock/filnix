(** An imported table can point to private objects in another file.
    The caller and the provider must agree on the loader's description
    of that table. A [[getter]] that misses the cache must also preserve
    the caller's roots while it publishes the table. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop
  Located Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ImageEnvironment Frozen BufferedOrigin BufferedGetter DirectProvider
  DirectGetter ColdGetter SelectRetained SelectCold.
Import ListNotations.
Local Open Scope string_scope.

(** All visits in a history use the same loader snapshot. Without a
    snapshot the history can use only the ordinary getter rules. *)
Record snapshot := Snapshot {
  table : ImageEnvironment.table;
  data : list Frozen.object;
  handles : list Frozen.handle;
  storage : Frozen.store;
  frames : list Frozen.frame;
  globals : list Frozen.global
}.

Section Request.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable i j : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.

(** The saved result uses the caller's original binding, even when
    an adapter borrowed a shorter physical frame for the call. *)
Definition reply l K ro u g := if BufferedOrigin.buffered c then
  BufferedGetter.result files w i c l K ro u g true else cold_result files w i c l K ro u g true.

Definition relocated (loader : option snapshot) how p q u (receive : machine -> Prop) :=
  match loader with
  | None => False
  | Some image => exists n l K ro arr g a its,
    nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) /\
    getter_route files locate i j q n /\ pushable files i p u /\ value_only_import (program A) n /\
    DirectGetter.provided files locate relocate V i n = false /\
    ColdGetter.request files locate relocate V (table image) (data image) (handles image) (storage image)
      (frames image) (globals image) i n j q g a its l u /\
    BufferedOrigin.source w (program A) c how /\ room c u /\
    SelectRetained.retained_on w (program A) c l u K ro arr /\ SelectCold.entry_roots w c l K u /\
    receive = reply l K ro u g
  end.

(** The call instruction and the destination distinguish a getter
    visit from a body entry or a call through a function pointer. *)
Lemma route loader how p q u receive : relocated loader how p q u receive ->
  exists n, nth_error (code A) p = Some (ins0 "call" [plt (DirectProvider.sym_of n)]) /\
    getter_route files locate i j q n.
Proof.
  destruct loader; [|contradiction]. intros (n & l & K & ro & arr & g & a & its & At & Route & _).
  exists n. now split.
Qed.
End Request.
