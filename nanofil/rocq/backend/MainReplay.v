(** The public adapter calls a private body that crosses into another
    file and calls a library function. A short packet stops before
    the adapter can enter that body. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64File
  SelectRep SelectRuntime SelectTerms SelectCrossEdge ImageEnvironment FunctionImage MachineReplay SelectReturn.
From Backend Require ImageBuild NextChoice.
From Backend Require Import MainFiles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma accepted : ImageBuild.check T 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source lines points 2 accepted choose H (fun _ _ => None).
Definition files := NextChoice.image raw owner V.
Lemma at_step n c (P : list (@event 2) -> nat -> machine -> Prop) :
  call_label c = call_label first ->
  (match replay files locate relocate n [] root 66 (call_machine c) with
   | Some (log,i,p,u) => i = root /\ P log p u | None => False end) ->
  exists log p u, reaches files locate relocate root c log root p u /\ P log p u.
Proof.
  intros Label. destruct (replay _ _ _ _ _ _ _ _) as [[[[log i] p] u]|] eqn:E; [|contradiction]. intros [-> Proof].
  exists log,p,u. split; [|exact Proof].
  refine (MachineReplay.sound files locate relocate root c n [] root 66 (call_machine c) _ _ _ _ _ E).
  apply begin_at. rewrite Label. vm_compute. reflexivity.
Qed.
Example private_entry : exists log p u, reaches files locate relocate root first log root p u /\
  log = [] /\ p = 5%nat /\ stack u = 132408 /\ get_reg S64 RDX u = argc /\
  get_reg S32 RDX u = 1 /\ get_reg S64 RCX u = 12288 /\ get_reg S64 R8 u = 12288 /\
  locate (SelectReturn.caller_pc u) = Some (root,74%nat).
Proof. apply (at_step 8); [reflexivity|vm_compute; repeat split]. Qed.
Example resumed : exists log p u, reaches files locate relocate root first log root p u /\
  List.length log = 2%nat /\ p = 74%nat /\ stack u = 132416.
Proof. apply (at_step 93); [reflexivity|vm_compute; repeat split]. Qed.
Example returned : exists log p u, reaches files locate relocate root first log root p u /\
  List.length log = 2%nat /\ p = 81%nat /\ stack u = 132424 /\ locate (SelectReturn.caller_pc u) = None /\
  get_reg S64 RDX u = 8 /\ get_reg S64 RAX u = 0 /\ get_reg S64 RBX u = 31 /\
  word_at u 256 = 0 /\ word_at u 512 = 0 /\ nth_error (code (files root)) p = Some (ins0 "ret" []) /\
  option_map fst (FunctionImage.step files locate relocate root p (fun _ => false) (ins0 "ret" []) u) =
    Some (done (Procedure (Returned 0))).
Proof. apply (at_step 100); [reflexivity|vm_compute; repeat split]. Qed.
Definition shorter n := mkFunctionCall (call_label first) main (call_arguments first) mem0 (set_reg S64 RDX n initial).
Example short : exists log p u, reaches files locate relocate root (shorter 8) log root p u /\
  log = [] /\ p = 86%nat /\ get_reg S64 RDI u = 8 /\ get_reg S64 RSI u = 16 /\
  nth_error (code (files root)) p = Some (ins0 "call" [OPlt (LSym "filc_cc_args_check_failure")]).
Proof. apply (at_step 6); [reflexivity|vm_compute; repeat split]. Qed.
Example boundary : exists log p u, reaches files locate relocate root (shorter 16) log root p u /\
  log = [] /\ p = 5%nat /\ get_reg S64 R8 u = 12288.
Proof. apply (at_step 8); [reflexivity|vm_compute; repeat split]. Qed.
