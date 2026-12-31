(** The machine returns from each call. The compiled getter puts the
    address of the function object in both result registers. The first
    library call returns nine and the second leaves the stack intact. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import PairFiles.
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
Example calls : check 18 li 26 (fun _ => True) /\
  check 21 root 23 (fun u => reg64_at u RAX = leafbase /\ reg64_at u RDX = leafbase) /\
  check 65 root 30 (fun u => reg64_at u RDX = 9) /\
  check 72 root 37 (fun u => reg64_at u RDX = 0) /\
  check 113 root 38 (fun u => reg64_at u RSP = 131344) /\
  check 120 root 45 (fun u => reg64_at u RSP = reg64_at s RSP).
Proof. vm_compute. repeat split. Qed.
Example after_free : exists log u, reaches files locate relocate root first log root 45 u /\ reg64_at u RSP = reg64_at s RSP.
Proof. exact (reached 120 root 45 _ (proj2 (proj2 (proj2 (proj2 (proj2 calls)))))). Qed.
