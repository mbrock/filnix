(** Registration records an object's identity after release. The library
    needs a live object to supply a message, and a nonempty access must
    fit inside the bounds even when the identity still exists. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax Values Memory Identity.
From Backend Require Import SelectTerms.
From Backend Require PrivateHeap PrivateLiteral.
Import ListNotations.
Local Open Scope Z_scope.

Definition slot := Oid 112 O.
Definition pointer := mkPtr 112 (Ro slot).
Definition region_of k := mkRegion slot 128 k Live.
Definition memory_of r := mkMem (fun _ => 0) [r] (fun _ => CNone) (fun _ => None).
Definition dead := freed_region (region_of GlobalData).

Example wrong_kind : ~ PrivateHeap.registered [pointer] (memory_of (region_of Heap)).
Proof.
  intro R. destruct (R pointer (or_introl eq_refl)) as (b & r & At & [[Cap _]|[Cap Kind]]); [discriminate|].
  injection Cap as <-. change (Some (region_of Heap) = Some r) in At. injection At as <-. discriminate.
Qed.

Example dead_registered : PrivateHeap.registered [pointer] (memory_of dead).
Proof. intros p [<-|[]]. exists slot,dead. split; [reflexivity|right; now split]. Qed.

Example dead_rejected w first : call_memory first = memory_of dead ->
  ~ PrivateLiteral.checked [pointer] w first.
Proof.
  intros M [_ H]. destruct (H pointer slot (or_introl eq_refl) eq_refl) as (r & (At & _ & Life & _) & _).
  rewrite M in At. change (Some dead = Some r) in At. injection At as <-. discriminate.
Qed.

Example dead_access rights : access_res (memory_of dead) 112 (Ro slot) 1 rights 1 = Some (RTrap OutOfBounds).
Proof. reflexivity. Qed.

Example live_access :
  access_res (memory_of (region_of GlobalData)) 112 (Ro slot) 1 Read 1 = Some (RVal tt) /\
  access_res (memory_of (region_of GlobalData)) 112 (Ro slot) 1 Write 1 = Some (RTrap Readonly).
Proof. now split. Qed.
