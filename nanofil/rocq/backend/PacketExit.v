(** Several calls could leave the same bits in the buffer. For each
    one we check that the sender gets its registers back and that the
    collector can still read the saved pointers. *)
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
From Backend Require Import PacketAccounts PacketPost PacketRestore PacketReceive PacketResident PacketSeed.
From Backend Require SelectFileExit SelectInv SelectReturn.
From Stdlib Require Import Relations.
Lemma leaf_result hs ks m0 si C th D : asked hs si binding xs m0 C th D ->
  PacketRoot.result E (rebind shared D) (env B) (targetcall hs xs m0) (Returned k) (answer ks) RetVoid (post m0).
Proof.
  intro H. pose proof (shape _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Empty).
  pose proof (asked_authorized _ _ _ _ _ _ _ _ H) as Auth.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Base & _) & _ & Reg).
  change (PacketRoot.generic_file_result E (rebind shared D) (env B) (targetcall hs xs m0) k (answer ks) RetVoid (post m0)).
  split.
  2: { split; [destruct m0 as [mem rs aux atom]; cbn [m_regions] in Empty; subst rs; exact fit|intros [|n a|ds] Eq; try discriminate; now exists []]. }
  exists fr,(-1),(final0 m0),(kept F),(readonly F),(arrays F).
  destruct (ir0 E _ Empty) as (Path & Call & Stop & Free).
  split; [reflexivity|]. split; [lia|]. split; [exact Path|]. split; [exact Call|]. split; [exact Stop|].
  split; [exact I|]. split; [exact Free|]. split; [intros n b Bad; contradiction|].
  split; [vm_compute; reflexivity|]. split; [apply regs_restore|]. split.
  { pose proof (PacketInputs.caller hs D _ (ok_answer ks)) as Chain.
    intros a o P. destruct (Chain _ _ P) as (Lo & TLS & Listed & _ & Next).
    split; [exact Lo|]. split; [exact TLS|]. split; [exact Listed|].
    assert (Head : top_link (pushed hs) (pushed hs) = 132376) by (vm_compute; reflexivity).
    change (frame_chain (answer ks) (top_link (pushed hs) (pushed hs)) (word_at (answer ks) (top_link (pushed hs) (pushed hs)+8)) a o) in P. rewrite Head in P. change (132376+8) with 132384 in P.
    rewrite (proj1 (proj2 (proj2 (proj2 (ok_answer ks))))) in P.
    destruct (only_frame _ _ _ (ok_answer ks) P) as [-> ->]. split; [right|contradiction].
    change (linked_frame (pushed hs) (saved_origin (pushed hs)) 132376 12672). unfold linked_frame,saved_origin. rewrite head_push. change (132376 =? 0) with false. cbn iota. change (132376+8) with 132384. rewrite (proj1 (proj2 (proj2 (proj2 (ok_push hs))))). constructor; discriminate. }
  split.
  - intros [|n a|ds] Sig; try discriminate. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    exists 0,0,CNone. split; [vm_compute; easy|]. split; [apply zero_lower|]. repeat split.
  - split.
    { destruct (retained_answer ks D _ Empty) as [Hist Heap Cache Change Data Private Links Meta].
      constructor; [exact Hist|exact Heap| | | | | |].
      - intros g Bad. contradiction.
      - intros a Map Changed. constructor; intros; contradiction.
      - intros n g flag. discriminate.
      - intros x P b obj Bad. contradiction.
      - apply PlainHandles.empty_shadows.
      - exact (metadata D _ _ (fixed_push hs) (proj1 (ok_answer ks))). }
    split; [reflexivity|]. split.
    { intros x _. transitivity true; [exact (proj1 (proj2 (ok_answer ks)) x)|symmetry; exact (proj1 (proj2 (ok_push hs)) x)]. }
    split; [vm_compute; reflexivity|]. split.
    + change (context_slots (rebind shared D) (pushed hs) (kept F) (post m0) (answer ks) (stack (answer ks))).
      assert (SP : stack (answer ks) = 132064) by (vm_compute; reflexivity). rewrite SP.
      apply scan; [apply ok_answer|vm_compute; reflexivity|vm_compute; reflexivity].
    + exact (PacketRestore.outside hs ks D C th m0 Auth Empty Base Reg).
Qed.
