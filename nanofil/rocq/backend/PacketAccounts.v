(** Different IR calls can put the same bits in the argument buffer. In
    this example the bits force all nine arguments to be null pointers. *)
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
Definition asked hs site0 b vs m0 C th D := SelectLibrary.generic_ask shared md PacketImage.caller imports first site0 b vs m0 p (before hs) C th D.
Lemma shape hs site0 b vs m0 C th D : asked hs site0 b vs m0 C th D ->
  b = binding /\ site_name site0 = name /\ site_args site0 = args /\ site_result site0 = CVoid /\ m_regions m0 = [].
Proof.
  intros (Found & _ & (f & block & [Fn|[]] & Block & Inst) & _ & (_ & _ & [H|[_ Head]]) & _);
    destruct (row src _ _ Found) as [_ [N B]]; injection Fn as <-; destruct Block as [<-|[]]; destruct Inst as [Eq|[]]; injection Eq as R Nm Args.
  - split; [assumption|]. split; [assumption|]. split; [symmetry; exact Args|]. split; [symmetry; exact R|exact (proj1 H)].
  - specialize (Head 0 ltac:(lia)). vm_compute in Head. discriminate Head.
Qed.
Lemma asked_authorized hs site0 b vs m0 C th D : asked hs site0 b vs m0 C th D -> authorized shared (kept C).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & _).
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & Heap & _).
  destruct (shadows _ _ _ _ _ _ _ Heap) as (_ & _ & _ & Auth & _). exact Auth.
Qed.
Lemma zero_cap K m0 ro s cap : authorized shared K -> m_regions m0 = [] -> home_lower shared K m0 ro s 0 cap -> cap = CNone.
Proof.
  intros Auth Empty [[[Root _]|(b & r0 & Row & _)]|[(n & _ & Pin & _)|[(b & _ & _ & Bad & _)|(kind & i & _ & _ & Held)]]];
    [|rewrite Empty in Row; discriminate|destruct (pin empty_frame _ _ Pin); discriminate|contradiction|contradiction (Auth kind i Held)].
  inversion Root; [reflexivity|]. match goal with H : object_region _ _ = _ |- _ => rewrite Empty in H; discriminate end.
Qed.
Lemma equal_nulls s K m0 ro i n vs : authorized shared K -> m_regions m0 = [] ->
  SelectGenericSend.packet_at s (home_lower shared K m0 ro (call_machine s)) (call_machine s) i (repeat (Arg P (Tmp (TAtom "p"))) n) vs ->
  SelectGenericSend.packet_at s (home_lower shared K m0 ro (call_machine s)) (call_machine s) i (repeat (Arg P (Tmp (TAtom "p"))) n) (repeat null n) -> vs = repeat null n.
Proof.
  intros Auth Empty. revert i vs. induction n; intros i [|val vs] H J; try contradiction; [reflexivity|].
  destruct H as ((d & a & [D A] & Desc) & H), J as ((d' & a' & [D' A'] & [Z R]) & J).
  destruct val as [|[addr cap]|]; try contradiction. destruct Desc as [X Y].
  assert (Aux : a' = 0).
  { destruct R as [[[Root _]|(b & r0 & Row & _)]|[(m1 & Bad & _)|[(b & Bad & _)|(kind & key & Bad & _)]]];
      [|rewrite Empty in Row; discriminate|discriminate|discriminate|discriminate].
    inversion Root; [reflexivity|]. match goal with H : object_region _ _ = _ |- _ => rewrite Empty in H; discriminate end. }
  change (d' = 0) in Z. change (d = addr) in X. assert (A0 : a = 0) by congruence. rewrite A0 in Y.
  pose proof (zero_cap _ _ _ _ _ Auth Empty Y) as Eq. change (cap = CNone) in Eq. subst cap.
  replace addr with 0 by congruence. now rewrite (IHn _ _ H J).
Qed.
Lemma values hs site0 vs m0 C th D : asked hs site0 binding vs m0 C th D -> vs = xs.
Proof.
  intro H. destruct (shape _ _ _ _ _ _ _ _ H) as (_ & _ & Args & _ & Empty).
  pose proof (asked_authorized _ _ _ _ _ _ _ _ H) as Auth.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & _).
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Packet).
  rewrite Args in Packet. eapply (equal_nulls (targetcall hs vs m0) (kept C) m0 (readonly C) 0 9 vs Auth Empty); [exact Packet|].
  do 9 (split; [exists 0,0; split; [vm_compute; easy|split; [reflexivity|apply zero_lower]]|]). exact I.
Qed.
Definition check_stack s s0 := forallb (fun i => let x := 132064 + Z.of_nat i in bytes s x =? bytes s0 x) (seq 0 368).
Lemma stack_preserved s s0 : frame_ok s -> frame_ok s0 -> check_stack s s0 = true -> frame_unchanged D' s0 s.
Proof.
  intros Ok Ok0 Same x X. unfold check_stack in Same.
  split; [|rewrite (proj1 (proj2 Ok) x),(proj1 (proj2 Ok0) x); reflexivity]. change (132064 <= x < 132432) in X.
  apply forallb_forall with (x:=Z.to_nat (x-132064)) in Same; [|rewrite in_seq; lia].
  rewrite Z2Nat.id,Z.eqb_eq in Same by lia. replace (132064+(x-132064)) with x in Same by lia. exact Same.
Qed.
Lemma stack_ok hs ks : frame_unchanged D' (pushed hs) (answer ks).
Proof. refine (stack_preserved _ _ (ok_answer ks) (ok_push hs) _). vm_compute; reflexivity. Qed.
