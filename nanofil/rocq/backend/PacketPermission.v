(** A read from the copied argument buffer needs permission from the
    heap. We distinguish those reads from accesses to the stack and the
    thread's inline buffer. *)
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
From Backend Require Import PacketSeed.
Definition readable s := low_check s && forallb (fun j => mapped s (Z.of_nat j)) (seq 0 128).
Definition valid i c ir s x := owns PacketRoot.image_owned (rt (pair i)) (code (pair i)) c ir s x \/ capability_permits ir x.
Definition authorized inside i s a n r := permits inside i a n r = true /\ (inside = true -> a = 8 -> readable s = true).
Definition allowance (inside : bool) (s:machine) c ir :=
  stack (call_machine c) = (if inside then 132056 else 132424) /\
  tls (call_machine c) = 128 /\ limit (call_machine c) = 131072 /\
  (inside = true -> exists m0, m_regions m0 = [] /\ ir = snap m0).
Lemma snapread s c i m0 a : m_regions m0 = [] -> a = 16 \/ a = 24 \/ a = 32 \/ a = 40 ->
   valid i c (snap m0) s (mkMemoryAccess a 8 Read).
Proof.
  destruct m0 as [mem rs aux atom]. cbn [m_regions]. intros -> H. right. right. left.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct H as [->|[->|[->| ->]]]; exists (TAtom "entry"),PacketHeap.id; [exists 0%nat|exists 1%nat|exists 2%nat|exists 3%nat].
  all: split; [reflexivity|]; split; [reflexivity|]; split; [repeat constructor|]; split; [reflexivity|]; split; [reflexivity|];
  split; [reflexivity|]; split; [reflexivity|]; exists PacketHeap.id,obj; split; [now right|now split].
Qed.
Lemma header_read s c i m0 : m_regions m0 = [] -> readable s = true -> valid i c (snap m0) s (mkMemoryAccess 8 8 Read).
Proof.
  destruct m0 as [mem rs aux atom]. cbn [m_regions]. intros -> H. unfold readable in H. apply andb_true_iff in H as [Bytes Map].
  left. left. right. right. right. left. split; [reflexivity|].
  exists K0,ro0,arr0,PacketHeap.id,obj. split.
  - apply blank_heap; [apply PlainHandles.plain_authorized|apply post_blank; reflexivity| | | |reflexivity|reflexivity].
    + intros x I. apply forallb_forall with (x:=Z.to_nat x) in Map; [now rewrite Z2Nat.id in Map by lia|rewrite in_seq; lia].
    + intros x I. apply low_bytes; [exact Bytes|lia].
    + intros x I. rewrite (low_bytes _ Bytes x ltac:(lia)), <- (inside input x) by lia. now apply cleared.
  - split; [reflexivity|]. split; [|vm_compute; easy]. left. left. split; [eapply RegionRoot with (reg:=obj); reflexivity|right; now exists PacketHeap.id].
Qed.
Lemma allowed inside i s c ir a n r0 : allowance inside s c ir -> authorized inside i s a n r0 -> valid i c ir s (mkMemoryAccess a n r0).
Proof.
  intros (Stack & TLS & Lim & IR) [Allow Header]. unfold permits in Allow. cbn zeta in Allow.
  rewrite !orb_true_iff,!andb_true_iff,?orb_true_iff,?Z.eqb_eq,?Z.leb_le,?Z.ltb_lt in Allow.
  destruct Allow as [[[[[Lo Hi]|[[Lo Hi] Wr]]|[[[N Lo] Hi] Al]]|[[Rd N] File]]|[[[In Rd] N] Read0]].
  - left. left. left. rewrite Stack,Lim. unfold stack_slack. destruct r0; cbn [access_address access_size access_rights] in *; intuition try discriminate; lia.
  - left. left. right. left. rewrite TLS. destruct r0; cbn [access_address access_size access_rights] in *; intuition try discriminate; lia.
  - left. left. do 6 right. split; [exact N|]. cbn [access_address]. rewrite TLS. unfold thread_cc_inline_buffer,thread_cc_inline_aux_buffer.
    pose proof (Z.div_mod a 8 ltac:(lia)).
    destruct (Z_lt_ge_dec a 512); [exists (a/8-32)|exists (a/8-64)]; split; [lia|left; lia|lia|right; lia].
  - destruct r0; [|discriminate]. subst n. destruct (either_file i) as [->| ->]; cbn [Fin.eq_dec] in File.
    + left. do 4 right. left. split; [reflexivity|]. split; [reflexivity|]. exists name,41024. split; [reflexivity|].
      change (((a =? 41048) || (a =? 41032) || (a =? 41056)) = true) in File. rewrite !orb_true_iff,!Z.eqb_eq in File. simpl. lia.
    + left. right. left. right. change ((a =? 41472) = true) in File. apply Z.eqb_eq in File. subst a.
      destruct (adapter empty_frame) as (x & E0 & B0 & _). change (Some 41472 = Some x) in E0. injection E0 as <-. exact B0.
  - destruct r0; [|discriminate]. subst n. destruct (IR In) as (m0 & Empty & ->).
    destruct Read0 as [[[[->| ->]| ->]| ->]| ->]; try (apply snapread; [exact Empty|lia]). apply header_read; [exact Empty|now apply Header].
Qed.
