(** The same stack word can belong to the sender but lie outside the
    adapter's frame. The instruction check tracks which function owns the
    stack at each step. *)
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
From Backend Require Import PacketReplay PacketInputs PacketHeld PacketSurvive PacketDelivery PacketIR Amd64NativeHeap.
From Backend Require SelectRetained SelectGenericSend SelectFramed OpenIR LinkedRows.
From Backend Require Import PacketAccounts PacketPost.
From Backend Require Import PacketPermission.
Inductive phase := Home | Getter | Leaf.
Definition adapter_phase d := match d with Leaf => true | _ => false end.
Definition permit d i s a n r := permits (adapter_phase d) i a n r &&
  (negb (adapter_phase d && (a =? 8)) || readable s).
Definition test d i s a := match a with Some (x,n,r0) => permit d i s x n r0 | None => true end.
Definition audit d i s o := match o with
 | Extra (LoadLinked name off _) => match linked_word (rt (pair i)) name off with Some x => permit d i s x 8 Read | _ => false end
 | Extra (Indirect a) => test d i s (attempted o s) && test d i s (push_access s)
 | _ => test d i s (attempted o s) end.
Definition check d i l s := match file_decode (code (pair i)) l with Some o => audit d i s o | _ => false end.
Definition transfer (n:nat) d i pc j q : option phase := match d with
 | Home => if Fin.eq_dec i src then if Fin.eq_dec j dst then
   if (n =? 94)%nat && (pc =? 201)%nat && (q =? 48)%nat then Some Getter else
   if (n =? 154)%nat && (pc =? 296)%nat && (q =? 54)%nat then Some Leaf else None else None else None
 | _ => None end.
Fixpoint cert (fuel n:nat) d i pc s : Prop := match fuel with
 | O => False
 | S fuel' => match nth_error (code (pair i)) pc with
   | Some (Label (LSym _)) => (match d with Getter => False | _ => True end) /\ cert fuel' (S n) d i (S pc) s
   | Some (Ins _ _ _ as l) => check d i l s = true /\ forall h, match step pair locate relocate i pc h l s with
     | Some (next j q None,t) => cert fuel' (S n) d j q t
     | Some (next j q (Some (into _ _ _ _ _)),t) => match transfer n d i pc j q with
         Some d' => cert fuel' (S n) d' j q t | None => False end
     | Some (next j q (Some (back _ _ _ _)),t) => j = src /\
         (match d with Home => False | Getter => q = 202%nat | Leaf => n = 243%nat /\ q = 297%nat end) /\ cert fuel' (S n) Home j q t
     | Some (done (Procedure (Returned x)),_) => d = Home /\ x = 0 /\ n = 261%nat /\ pc = 64%nat
     | _ => False end
   | _ => False end end.
Lemma certified : cert 262 0 Home src 5 input.
Proof. vm_compute. repeat constructor. Qed.
Lemma audited d i s o x n r0 : audit d i s o = true -> file_attempted (addr (pair i)) o s x n r0 -> authorized (adapter_phase d) i s x n r0.
Proof.
  assert (Sound : forall a n r, permit d i s a n r = true -> authorized (adapter_phase d) i s a n r).
  { intros a z r. unfold permit. rewrite andb_true_iff. intros [H G]. split; [exact H|]. intros Eq ->. rewrite Eq,Z.eqb_refl in G. exact G. }
  assert (Opt : forall a, test d i s a = true -> a = Some (x,n,r0) -> authorized (adapter_phase d) i s x n r0).
  { intros a G Eq. subst a. apply Sound. exact G. }
  destruct o as [op|j|op]; [apply Opt|apply Opt|]. destruct op; try apply Opt.
  - intros H [Row [-> ->]]. unfold audit in H. rewrite Row in H. apply Sound,H.
  - intros H [A|[_ A]]; apply andb_true_iff in H as [X Y]; [exact (Opt _ X A)|exact (Opt _ Y A)].
Qed.
