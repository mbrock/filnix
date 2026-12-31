(** The machine returns from each call. The library getter puts the
    address of the live global in both result registers. The first
    library call echoes the packet and the second leaves the stack intact. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import ValueFiles.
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
Example calls : nth_error (lines O) 242 = Some generic_line /\
  check 18 root 23 (fun u => reg64_at u RAX = 64 /\ reg64_at u RDX = 64) /\
  check 58 root 242 (fun u => reg64_at u RSI = 4096 /\ target u = 8193 /\ reg64_at u RDX = 8) /\
  check 59 root 243 (fun u => reg64_at u RAX = 0 /\ reg64_at u RDX = 8) /\
  check 71 root 30 (fun u => reg64_at u RDX = 0) /\
  check 126 root 45 (fun u => reg64_at u RSP = reg64_at s RSP).
Proof. vm_compute. repeat split. Qed.
Example returned : exists log u, reaches files locate relocate root first log root 45 u /\ reg64_at u RSP = reg64_at s RSP.
Proof. exact (reached 126 root 45 _ (proj2 (proj2 (proj2 (proj2 (proj2 calls)))))). Qed.
