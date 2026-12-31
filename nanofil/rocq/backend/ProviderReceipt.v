(** A variadic function needs a copy of its arguments so that it can
    read them later. The IR first binds the named parameters and then
    makes the copy. We choose one register layout for both steps. *)

From Stdlib Require Import List ZArith Relations Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Single Evidence Identity.
From Backend Require Import Located SelectDriver SelectRep SelectCall SelectInv.
From Backend Require LocatedReplay SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectTerms SelectVariadicStep LocatedAllocation.
From Backend Require OpenLocated PacketRoot SelectNamedTarget.
Lemma copy_packet md ge suspended m fuel g xs first init base fixed :
  let lo := layout_of md in let pm := lo_place lo g in let ptr := hidden m xs base in
  let mid := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Snapshot xs (b_label first))) suspended m fuel in
  let dst := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) suspended (promoted m xs base) fuel in
  loaded pm (put va_snapshot ptr fixed) init -> forallb snapshot_word xs = true ->
  (xs <> [] -> fresh m (packet_request xs) base) -> lstep ge lo mid dst.
Proof.
  intros lo pm ptr mid dst Load Words Fresh.
  unfold mid,dst. set (e := view pm init).
  set (next := fun v mem => mkConfig (Semantics.mkFrame g (put va_snapshot v e) (SelectLocalStart.pending g) None (Enter (b_label first) None))
    (callers_of lo suspended) mem fuel).
  eapply lstep_local with (s0:=init) (s1:=init) (s2:=init) (c':=next ptr (promoted m xs base));
    [apply loses_same| |reflexivity|apply loses_same| |apply loses_same].
  - destruct xs as [|x xs]; [apply step_next; reflexivity|].
    eapply step_fresh with (q:=packet_request (x::xs)) (base:=base)
      (k:=fun a => next (hidden m (x::xs) a) (promoted m (x::xs) a)); [|apply Fresh; discriminate].
    cbn -[forallb snapshot_values allocated put view callers_of heap_req]. now rewrite Words.
  - change (writes pm [va_snapshot] e (put va_snapshot ptr e) init init).
    split; [|reflexivity]. intros n k Temp Changed.
    destruct (name_eqb n va_snapshot) eqn:E.
    + apply term_eqb_eq in E. subst n. rewrite Evidence.lookup_put_same.
      apply Load; [exact Temp|apply Evidence.lookup_put_same].
    + assert (N : n <> va_snapshot) by (intro Eq; subst n; discriminate).
      rewrite Single.lookup_put_ne in Changed by exact N. destruct Changed as [[Bad|[]]|Bad]; congruence.
Qed.

Lemma receipt E w md ge c first bs fuel init base :
  let g := call_function c in let xs := call_arguments c in let m := call_memory c in
  let fixed := bindings g (firstn (length (fn_params g)) xs) in
  PacketRoot.Generic.ready w md c -> fn_blocks g = first::bs -> variadic_func g = true -> fuel < 0 ->
  (length (fn_params g) <= length xs)%nat -> forallb snapshot_word xs = true ->
  (xs <> [] -> fresh m (packet_request xs) base) ->
  loaded (lo_place (layout_of md) g) (put va_snapshot (hidden m xs base) fixed) init ->
  OpenLocated.open_reached E md ge c (mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None
    (Enter (b_label first) None)) [] (promoted m xs base) fuel).
Proof.
  intros g xs m fixed Ready Blocks Var Fuel Enough Words Fresh Load.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & Sep & _).
  assert (Absent : lookup va_snapshot fixed = None) by (apply (proj1 (SelectNamedTarget.separate_spec g Sep))).
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : call_frame g xs = Some fr).
  { unfold call_frame. apply Nat.ltb_ge in Enough. now rewrite Enough,Blocks,Var. }
  exists fuel,(mkConfig fr [] m fuel),(mkLConfig (placed fr init) [] m fuel). split; [exact Fuel|]. split.
  - exists fr,init. split; [exact Frame|]. split; [|now split].
    change (loaded (lo_place (layout_of md) g) fixed init). intros n k x Temp Read. apply (Load n k x Temp).
    rewrite Single.lookup_put_ne; [exact Read|congruence].
  - apply rt_step,OpenLocated.located_core. exact (copy_packet md ge [] m fuel g xs first init base fixed Load Words Fresh).
Qed.
