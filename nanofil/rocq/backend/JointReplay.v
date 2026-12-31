(** The successful run promotes the root’s two words and enters the
    variadic body. The worker then calls the leaf with its local live
    and returns to the root. We stop the replay before the root exits.
    No step in this run exercises exhaustion. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Runtime Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime ImageViews SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import SelectFootprint.
From Backend Require Import JointFiles JointWorld.
From Backend Require Joint JointInstance.
Import ListNotations.
Local Open Scope Z_scope.
Example supplied : Joint.supplied_image -> JointInstance.safe true.
Proof. exact (JointInstance.instance true). Qed.

Section Replay.
Variable available : bool.
Definition run n := replay (files available) locate relocate n nil root 5 s.
Definition check n i p (P:machine -> Prop) := match run n with Some (_,j,q,u) => j=i /\ q=p /\ P u | None => False end.
Lemma reached n i p P : check n i p P -> exists log u, reaches (files available) locate relocate root first log i p u /\ P u.
Proof.
  unfold check. destruct (run n) as [[[[log j] q] u]|] eqn:E; [|contradiction].
  intros (-> & -> & Rest). exists log,u. split; [|exact Rest].
  refine (MachineReplay.sound (files available) locate relocate root first n [] root 5 s _ _ _ _ _ E). apply begin_at. reflexivity.
Qed.
End Replay.

(** The first read acquires the lock and publishes the global at 64.
    The registered helper returns nine before the adapter sees the packet. *)
Example prefix available :
  check available 28 root 196%nat (fun u => bytes u 40 = 1 /\ word_at u 16 = 0) /\
  check available 32 root 200%nat (fun u => bytes u 40 = 0 /\ word_at u 16 = 64) /\
  check available 58 root 45%nat (fun u => reg64_at u RDX = 9) /\
  check available 115 vi 47%nat (fun u => reg64_at u RSI=16 /\ word_at u 256=9 /\ word_at u 264=0).
Proof. vm_compute. repeat split. Qed.

(** The frame chain points to the worker’s frame. Its header records
    the end of the eight-byte object and its live type. *)
Definition live u := let b := reg64_at u RBP in word_at u 144 = b-80 /\ word_at u (b-64) = b-56 /\ word_at u (b-56) = 2 /\ b = 131328.
Example path :
  check true 131 vi 5%nat (fun u => reg64_at u RDX=81920 /\ reg64_at u RCX=81920 /\ word_at u 81920=9 /\ word_at u 81928=0) /\
  check true 146 vi 20%nat (fun u => reg64_at u R10=81920 /\ word_at u (reg64_at u RBP-32)=81920) /\
  check true 197 wi 29%nat live /\ check true 198 li 5%nat live /\ check true 210 wi 32%nat live /\
  check true 220 root 62%nat (fun u => word_at u 144=131344).
Proof. vm_compute. repeat split. Qed.
