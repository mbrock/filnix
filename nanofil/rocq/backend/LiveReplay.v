(** The allocator returns a header at 96. The caller passes the payload
    address 112 and its lower to free, which shortens the object and
    sets the freed bit before the root returns. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import LiveFiles.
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
Example calls : nth_error (lines O) 249 = Some generic_line /\
  check 18 root 23 (fun u => reg64_at u RAX = 64 /\ reg64_at u RDX = 64) /\
  check 58 root 249 (fun u => reg64_at u RSI = 4096 /\ target u = 8193 /\ reg64_at u RDX = 8) /\
  check 59 root 250 (fun u => reg64_at u RAX = 0 /\ reg64_at u RDX = 8) /\
  check 71 root 30 (fun u => reg64_at u RDX = 0) /\
  check 76 root 35 (fun u => reg64_at u RSI = 16 /\ word_at u 96 = 0) /\
  check 77 root 36 (fun u => reg64_at u RAX = 96 /\ word_at u 96 = 128 /\ word_at u 104 = 0) /\
  check 85 root 44 (fun u => reg64_at u RDX = 112 /\ reg64_at u RCX = 112) /\
  check 119 root 177 (fun u => reg64_at u RDX = 112 /\ reg64_at u RCX = 112 /\ word_at u 96 = 128 /\ word_at u 104 = 0) /\
  check 120 root 178 (fun u => word_at u 96 = 112 /\ word_at u 104 = 2^50 /\ take u = None /\ give u = None).
Proof. vm_compute. repeat split. Qed.
Example returned : exists log u, reaches files locate relocate root first log root 52 u /\
  (reg64_at u RSP = reg64_at s RSP /\ word_at u 96 = 112 /\ word_at u 104 = 2^50).
Proof. apply (reached 133 root 52). vm_compute. repeat split. Qed.
