(** The body and the adapter both use the stack below the saved sender.
    We check the words that must survive until the sender resumes. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketTrace PacketIR.
From Backend Require SelectRetained.
Lemma fixed_body : fixed body_state.
Proof. apply checked; [vm_compute; reflexivity|intro; reflexivity]. Qed.
Lemma fixed_ret : fixed v.
Proof. apply checked; [vm_compute; reflexivity|intro; reflexivity]. Qed.
Definition same_stack s := forallb (fun i => let x := 132064 + Z.of_nat i in bytes s x =? bytes start x) (seq 0 368).
Lemma same_frame s : same_stack s = true -> (forall x, mapped s x = true) -> frame_unchanged D' start s.
Proof.
  intros Same M x X. split; [|apply M]. change (132064 <= x < 132432) in X.
  unfold same_stack in Same. apply forallb_forall with (x:=Z.to_nat (x-132064)) in Same; [|rewrite in_seq; lia].
  rewrite Z2Nat.id,Z.eqb_eq in Same by lia. replace (132064+(x-132064)) with x in Same by lia. exact Same.
Qed.
Lemma ok_ret : frame_ok v.
Proof. split; [exact fixed_ret|]. split; [intro; reflexivity|vm_compute; easy]. Qed.
Lemma ok_body : frame_ok body_state.
Proof. split; [exact fixed_body|]. split; [intro; reflexivity|vm_compute; easy]. Qed.
Lemma saved_ret : same_stack v = true.
Proof. vm_compute; reflexivity. Qed.
Lemma saved_body : same_stack body_state = true.
Proof. vm_compute; reflexivity. Qed.
Definition low_check s := forallb (fun i => let x := Z.of_nat i in bytes s x =? PacketImage.grant x) (seq 0 96).
Lemma low_bytes s : low_check s = true -> forall x, 0 <= x < 96 -> bytes s x = PacketImage.grant x.
Proof. intros C x X. unfold low_check in C. apply forallb_forall with (x:=Z.to_nat x) in C; [|rewrite in_seq; lia]. now rewrite Z2Nat.id,Z.eqb_eq in C by lia. Qed.
Lemma grant_body : low_check body_state = true.
Proof. vm_compute; reflexivity. Qed.
Lemma grant_ret : low_check v = true.
Proof. vm_compute; reflexivity. Qed.
