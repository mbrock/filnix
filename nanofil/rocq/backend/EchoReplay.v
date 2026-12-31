(** The compiled [[getter]] puts the function object's address in both
    result registers. We run the caller with two providers. One echoes
    the packet and the other stops at the same call. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Asm Amd64Machine SelectRuntime SelectCrossEdge FunctionImage MachineReplay.
From Backend Require Import EchoFiles.
Import ListNotations.
Local Open Scope Z_scope.
Local Abbreviation files := (EchoFiles.files (Some 8)).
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
  check 61 root 242 (fun u => reg64_at u RSI = 4096 /\ target u = 8193 /\ reg64_at u RDX = 8) /\
  check 62 root 243 (fun u => reg64_at u RAX = 0 /\ reg64_at u RDX = 8) /\
  check 74 root 30 (fun u => reg64_at u RDX = 0) /\
  check 129 root 45 (fun u => reg64_at u RSP = reg64_at s RSP).
Proof. vm_compute. repeat split. Qed.
Example returned : exists log u, reaches files locate relocate root first log root 45 u /\ reg64_at u RSP = reg64_at s RSP.
Proof. exact (reached 129 root 45 _ (proj2 (proj2 (proj2 (proj2 calls))))). Qed.

From Backend Require Import Amd64File Amd64Flow Amd64Memory Amd64Step.
From Backend Require Provider EchoDeliver.
Local Abbreviation rejecting := (EchoFiles.files None).
Example aborted : exists log u,
  reaches rejecting locate relocate root first log root 242 u /\
  nth_error (code (rejecting root)) 242 = Some generic_line /\
  Provider.stopped EchoDeliver.rejection impl u 8 LibraryAbort /\
  FunctionImage.step rejecting locate relocate root 242 (fun _ => false) generic_line u =
    Some (done (RuntimeStop impl LibraryAbort),u).
Proof.
  assert (Run : match replay rejecting locate relocate 61 [] root 5 s with
    | Some (_,i,q,u) => i = root /\ q = 242%nat /\
        Provider.stopped EchoDeliver.rejection impl u 8 LibraryAbort /\
        foreign rejecting locate relocate i generic_line u = None /\
        let p := effective_address (mkAddress RSI 8) u in
        accessible S64 p u = true /\ read_at S64 (bytes u) p = 8193
    | None => False end) by (vm_compute; repeat split).
  destruct (replay rejecting locate relocate 61 [] root 5 s) as [[[[log i] q] u]|] eqn:E; [|contradiction].
  destruct Run as (-> & -> & Stop & Outside & Read & Target). exists log,u. split.
  - refine (MachineReplay.sound rejecting locate relocate root first 61 [] root 5 s _ _ _ _ _ E).
    apply begin_at. reflexivity.
  - split; [reflexivity|]. split; [exact Stop|]. unfold FunctionImage.step. rewrite Outside.
    rewrite (indirect_external (addr (rejecting root)) (fun _ => false) 242
      (routed_line rejecting locate relocate root generic_line) (mkAddress RSI 8) u impl
      eq_refl Read ltac:(rewrite Target; reflexivity) ltac:(rewrite Target; reflexivity)). reflexivity.
Qed.
