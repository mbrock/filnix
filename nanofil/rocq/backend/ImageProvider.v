(** A cold data [[getter]] crosses into the provider's file before it
    calls the runtime. The provider needs permission to make that call
    while the original caller still owns its stack. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64File Amd64GetterCold Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge ImageViews FunctionImage.
From Backend Require ImageOrigin SelectHelper ImageRoutes ImagePolicy SelectExternal
  ImageEnvironment ImageInventory ImageGetterOwner ImageSymbols Service.
Import ListNotations.
Local Open Scope string_scope.

Section Provider.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable valid : id -> string -> machine -> Prop.
Variable loan : id -> function_call -> string -> machine -> Prop.

(** The first read of an imported object may have to initialize it.
    If either cached word is zero, the getter calls the runtime.
    We check permission before the call because the runtime can stop
    the program instead of returning. *)
Definition cold_permissions i D c j q n :=
  let w := active_world V i D in let W := active_world V j D in
  entry files locate relocate w i c -> getter_route files locate i j q n ->
  forall p u g flag,
  nth_error (code (files i)) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  foreign files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) ->
  data_binding files w i j n g -> imported_data w n = Some (g,flag) ->
  no_relocations files j n flag -> SelectHelper.miss u g ->
  forall log r name v m, depth log O ->
  reaches files locate relocate i c (into i p u j q :: log) j r v ->
  nth_error (code (files j)) r = Some (ins0 "call" [plt name]) ->
  In name [begin_name;end_name] -> represents_memory W v m ->
  site (call_machine c) name v -> coherent v (lock_state W (bytes v) (tls (call_machine c))) ->
  valid j name v /\ loan j c name v /\ loan j (ImageOrigin.lender c) name v.

(** The runtime starts and finishes initialization. Neither helper
    name has the prefix that the compiler gives to getters. *)
Lemma not_compiled T name : In name [begin_name;end_name] -> ImageEnvironment.compiled T name = false.
Proof.
  intro Names. unfold ImageEnvironment.compiled,ImageEnvironment.route.
  assert (Empty : forall xs, filter (fun r => String.eqb name (ImageEnvironment.getter r)) xs = []).
  { intro xs. induction xs as [|r xs IH]; [reflexivity|]. cbn [filter].
    destruct Names as [<-|[<-|[]]]; exact IH. }
  rewrite Empty. reflexivity.
Qed.

(** The provider must respect the caller's saved stack even on a cache
    hit. Only a miss requires permission to call the two helpers.
    When an adapter receives arguments in a buffer, the second loan
    protects the stack words that would otherwise hold arguments. *)
Theorem provider i D c j q n units T L H k base :
  let U := ImageEnvironment.relocate L T in let seed := ImageInventory.seed base valid loan j in
  let w := active_world V i D in let W := active_world V j D in
  ImageEnvironment.admissible L T -> ImageEnvironment.candidate T H k (program (files j)) <> None ->
  rt (files j) = ImageEnvironment.runtime U (ImageEnvironment.graft U H) k ->
  at_file V j = ImageEnvironment.view_of U k seed ->
  Service.hello_service U k (rebind seed D) H ->
  built (files j) -> image_linked files locate units relocate -> services_at files locate V j ->
  cold_permissions i D c j q n ->
  entry files locate relocate w i c -> getter_route files locate i j q n -> getter_binding files w i j n ->
  honest W (rt (files j)) /\ provider_row files w (at_file V j) i j n /\
  cold_sites files locate relocate w W i c j q n.
Proof.
  intros U seed w W Ok Cand Runtime View Service (_ & _ & Comp & _) Linked Services Allow Entry Route _.
  split.
  - unfold W,active_world. rewrite View,Runtime.
    exact (proj1 (ImageSymbols.loaded_file T L H k _ (rebind seed D) Ok Cand Service)).
  - split.
    + apply (ImageGetterOwner.provider_cache files V i j D n T L H k seed Cand Ok); [now rewrite Runtime|exact View].
    + intros p u g flag At Away Bind Import Plain Miss log r name v m Depth Run Line Names Memory Site Lock.
      destruct (Allow Entry Route p u g flag At Away Bind Import Plain Miss log r name v m Depth Run Line Names Memory Site Lock)
        as (Valid & Loan & Physical).
      split.
      * assert (Helper : SelectExternal.runtime_name name = true) by (destruct Names as [<-|[<-|[]]]; reflexivity).
        pose proof (SelectExternal.compiled_external _ _ _ Comp Helper) as Local.
        pose proof (ImageRoutes.runtime files locate units relocate V j Linked Services r name v Line Local Helper) as Here.
        unfold ImagePolicy.leaves in Here.
        destruct (foreign files locate relocate j (ins0 "call" [plt name]) v); [discriminate|reflexivity].
      * unfold W,active_world. rewrite View. exact (conj (conj (not_compiled U name Names) Valid) (conj Loan Physical)).
Qed.
End Provider.
