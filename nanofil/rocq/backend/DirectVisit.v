(** A compiled [[getter]] runs in the provider's file while the caller
    waits for a pointer. We keep the caller's IR state and follow the
    provider until it returns to the instruction after the call. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage FileCuts ImageViews ImagePoint.
From Backend Require ImageGetter DirectProvider LinkedIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Calls.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.

(** The call instruction identifies the getter by its assembly spelling.
    The loader check lets us use the corresponding IR name for every
    explanation of that instruction, even on a cache miss. *)
Theorem visit c rest p u j q n m k receive :
  built A -> built (files j) -> honest w (rt A) -> ready w (program A) c ->
  DirectProvider.contract files locate relocate V i D c ->
  DirectProvider.check files locate relocate V i n = true ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  let line := ins0 "call" [plt (DirectProvider.sym_of n)] in
  nth_error (code A) p = Some line -> foreign files locate relocate i line u = Some (j,q) ->
  (exists log, reaches files locate relocate i c log i p u /\ depth log O) ->
  (exists ir, ir_reaches (LinkedIR.E_link L) (env A) c ir) ->
  represents_memory w u m -> pushable files i p u -> stack u mod 16 = 0 -> limit u = limit (call_machine c) ->
  limit u - stack_slack <= stack u - 8 -> stack u <= stack (call_machine c) ->
  DirectProvider.sym_of n = DirectProvider.sym_of k ->
  getter_request files w c i j k line u receive ->
  visiting files locate relocate V L (Suspend i (S p) D c receive :: rest) j i D c q
    (push_address u (address_of (addr A) (S p))).
Proof.
  intros (_ & _ & _ & Env) Build Honest Ready Runtime Check Kind line At Away Reach IR Mem Room Align Limit Low High Eq Request.
  destruct (DirectProvider.resolved files locate relocate V i D n u j q Check Env Honest Kind Away)
    as (Route & Provider & Return & Same & _).
  assert (Bind : getter_binding files w i j k).
  { destruct Request as [b [Function|(g & Data & _)]|loc K ro arrays g flag _ _ Data _ _ _ _ _ _];
      [left; now exists b|right; now exists g|right; now exists g]. }
  specialize (Same k Eq Bind). subst k.
  destruct (Runtime _ _ _ Check Route Bind) as [Service Sites].
  destruct (ImageGetter.getter files locate relocate V i D c j q n p line u m receive Build Service
    (cache_clear _ _ _ (or_introl Ready)) Route Bind Provider Sites At Away Reach Mem Request (Return p At)
    Room Align Limit Low High) as (state & Here & All).
  split; [exact IR|]. exists state. split; [exact Here|]. intros pc t H.
  destruct (All _ _ H) as (Rec & Prog & Own & Line & Run).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Own|]. split; [exact Line|].
  intros op suf args h action v x Here' Step. destruct (Run _ _ _ _ _ _ Here' Step) as [Next|[[Back ReturnValue]|Stop]];
    [now left| |right; right; exact Stop].
  right. left. exists i,(S p). split; [exact Back|]. exists (Suspend i (S p) D c receive),rest.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact ReturnValue].
Qed.
End Calls.
