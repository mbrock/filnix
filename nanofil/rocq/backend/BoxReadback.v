(** A scalar write changes the address in primary memory but leaves
    the pair in the box alone. An ordinary load reads the new address
    and the boxed [[lower]]. An atomic load reads both words from the box. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax Values Memory Ops Runtime.
From Backend Require Import Amd64Word Amd64Machine Amd64Shadow SelectFootprint SelectRuntime.
Import ListNotations.
Open Scope Z_scope.

Definition blank := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition cell := allocated blank (mkReq 16 16 Heap) 64.
Definition owner := Obj (new_id blank 64).
Definition old := mkPtr 16 owner.
Definition mixed := store_bytes (store_atomic cell 64 old) 64 8 24.
Definition state := mkMachine (fun _ => 0) (fun _ => false)
  (fun a => match a with 64 => 24 | 96 => 129 | 128 => 16 | 136 => 64 | _ => 0 end)
  (fun _ => true).

Example readback :
  pointer_store_effect 64 old cell AtomicWrite = Some (store_atomic cell 64 old) /\
  pointer_load_effects mixed 64 [AuxRead; LowerResolve; AddressRead] = Some (mkPtr 24 owner) /\
  pointer_load_effects mixed 64 [AtomicRead] = Some old /\
  shadow_on (SelectFootprint.plain (fun _ => True)) mixed (fun _ => false) state 96 64 64 /\
  entry_lower state (word_at state 96) 64 /\ word_at state 64 = 24 /\
  atomic_pair state 64 96 64 = (16,64) /\
  cas_res CasP P mixed 64 owner (WPtr (mkPtr 24 CNone)) (WPtr (mkPtr 32 CNone)) =
    Some (RVal (WPtr old), mixed) /\
  cas_res CasP P mixed 64 owner (WPtr (mkPtr 16 CNone)) (WPtr (mkPtr 32 CNone)) =
    Some (RVal (WPtr old), store_atomic mixed 64 (mkPtr 32 CNone)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - unfold shadow_on. repeat split; try reflexivity; try (vm_compute; easy).
    left. left. split; [eapply (Amd64NativeHeap.RegionRoot mixed (fun _ => false) (new_id blank 64)); reflexivity|right; exists (new_id blank 64); now split].
  - split; [vm_compute; repeat split; easy|]. repeat split; reflexivity.
Qed.

Example preserved s m : InterpRuntime.safepoint 1 mixed s m -> atomic_addr m 64 = 16.
Proof. intro H. unfold atomic_addr. rewrite (InterpRuntime.atomic_round_trip _ _ _ _ 64 H). reflexivity. Qed.
