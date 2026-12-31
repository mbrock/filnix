(** The store reaches the access reporter with the original message intact. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import LitFiles.
Import ListNotations.
Local Open Scope Z_scope.
Definition run n := replay files locate relocate n [] root 5 s.
Definition check n i p (P : machine -> Prop) := match run n with
  | Some (_,j,q,u) => j=i /\ q=p /\ P u | None => False end.
Lemma reached n i p P : check n i p P -> exists log u, reaches files locate relocate root first log i p u /\ P u.
Proof.
  unfold check. destruct (run n) as [[[[log j] q] u]|] eqn:E; [|contradiction].
  intros (-> & -> & Rest). exists log,u. split; [|exact Rest].
  refine (MachineReplay.sound files locate relocate root first n [] root 5 s _ _ _ _ _ E). apply begin_at. reflexivity.
Qed.
From Backend Require Import Amd64Word SelectIndirectLink SelectLibrary.
From Backend Require Import Amd64File Amd64Flow Amd64Memory Amd64Step.
Local Open Scope string_scope.
Definition message u := map (bytes u) [112;113;114;115;116;117;118] = [69;78;79;69;78;84;0].
Definition returned u := target u = 8211 /\ reg64_at u RDX = 8 /\ word_at u 256 = 2 /\ word_at u 512 = 0 /\
  match FunctionImage.step files locate relocate root 198 (fun _ => false) generic_line u with
  | Some (next j q None,v) => j = root /\ q = 199%nat /\ word_at v 256 = 112 /\ word_at v 512 = 112 /\ message v
  | _ => False end.
Example known : exists log u, reaches files locate relocate root first log root 198 u /\
  nth_error (code (files root)) 198 = Some generic_line /\ returned u.
Proof.
  assert (R : check 58 root 198 returned) by (vm_compute; repeat split).
  destruct (reached _ _ _ _ R) as (log & u & H & A). exists log,u. split; [exact H|]. split; [reflexivity|exact A].
Qed.
Definition reporter := Ins "call" None [OPlt (LSym "filc_optimized_access_check_fail")].
Definition rejected u := reg64_at u RDI = 112 /\ reg64_at u RSI = 112 /\ word_at u 96 = 128 /\
  bytes u 110 = 3 /\ message u /\
  match FunctionImage.step files locate relocate root 65 (fun _ => false) reporter u with
  | Some (done (Procedure Amd64Procedure.AccessFailure),v) => message v
  | _ => False end.
Example stopped : exists log u, reaches files locate relocate root first log root 65 u /\
  nth_error (code (files root)) 65 = Some reporter /\ rejected u.
Proof.
  assert (R : check 92 root 65 rejected) by (vm_compute; repeat split).
  destruct (reached _ _ _ _ R) as (log & u & H & A). exists log,u. split; [exact H|]. split; [reflexivity|exact A].
Qed.
