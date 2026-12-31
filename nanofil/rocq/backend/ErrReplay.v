(** The same call instruction writes the live cell and stops after free. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import ErrFiles.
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
From Backend Require Provider.
Definition rejection key u reason := key = impl /\ reason = Provider.CapabilityCheck /\
  word_at u 96 = 112 /\ word_at u 104 = 2^50 /\ bytes u 96 = 112.

Definition routed u := foreign files locate relocate root generic_line u = None /\
  let p := effective_address (mkAddress RSI 8) u in
  accessible S64 p u = true /\ read_at S64 (bytes u) p = 8193.
Lemma provider u : routed u ->
  FunctionImage.step files locate relocate root 248 (fun _ => false) generic_line u =
    if bytes u 96 =? 128 then Some (next root 249 None,reply false u)
    else Some (done (RuntimeStop impl LibraryAbort),u).
Proof.
  intros (Outside & Read & Target). unfold FunctionImage.step. rewrite Outside.
  rewrite (indirect_external (addr (files root)) (fun _ => false) 248
    (routed_line files locate relocate root generic_line) (mkAddress RSI 8) u impl
    eq_refl Read ltac:(rewrite Target; reflexivity) ltac:(rewrite Target; reflexivity)).
  unfold helper_result. change (call_helper _ _ u) with (serve false u). unfold serve. destruct (bytes u 96 =? 128); reflexivity.
Qed.

Example write : exists log u,
  reaches files locate relocate root first log root 248 u /\
  nth_error (code (files root)) 248 = Some generic_line /\
  reg64_at u RDX = 0 /\ word_at u 96 = 128 /\ word_at u 112 = 0 /\
  FunctionImage.step files locate relocate root 248 (fun _ => false) generic_line u =
    Some (next root 249 None,reply false u) /\ word_at (reply false u) 112 = 13.
Proof.
  assert (Run : check 52 root 248 (fun u => routed u /\ bytes u 96 = 128 /\ reg64_at u RDX = 0 /\
    word_at u 96 = 128 /\ word_at u 112 = 0 /\ word_at (reply false u) 112 = 13)) by (vm_compute; repeat split).
  destruct (reached _ _ _ _ Run) as (log & u & Reach & Route & Tag & Size & Upper & Before & After).
  exists log,u. rewrite (provider u Route),Tag. repeat split; assumption.
Qed.

Example release : check 99 root 313 (fun u => target u = 8211 /\ reg64_at u RDX = 0) /\
  check 100 root 314 (fun u => word_at u 256 = 112 /\ word_at u 512 = 112) /\
  check 155 root 182 (fun u => reg64_at u RDX = 112 /\ reg64_at u RCX = 112 /\ word_at u 96 = 128) /\
  check 156 root 183 (fun u => word_at u 96 = 112 /\ word_at u 104 = 2^50).
Proof. vm_compute. repeat split. Qed.

Example aborted : exists log u,
  reaches files locate relocate root first log root 248 u /\
  nth_error (code (files root)) 248 = Some generic_line /\
  reg64_at u RDX = 0 /\ word_at u 112 = 13 /\
  Provider.stopped rejection impl u 0 LibraryAbort /\
  FunctionImage.step files locate relocate root 248 (fun _ => false) generic_line u =
    Some (done (RuntimeStop impl LibraryAbort),u).
Proof.
  assert (Run : check 195 root 248 (fun u => routed u /\ bytes u 96 = 112 /\ reg64_at u RDX = 0 /\
    word_at u 112 = 13 /\ Provider.stopped rejection impl u 0 LibraryAbort)) by (vm_compute; repeat split).
  destruct (reached _ _ _ _ Run) as (log & u & Reach & Route & Tag & Size & Value & Stop).
  exists log,u. rewrite (provider u Route),Tag. split; [exact Reach|]. split; [reflexivity|].
  exact (conj Size (conj Value (conj Stop eq_refl))).
Qed.
