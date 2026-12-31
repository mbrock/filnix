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
From Backend Require Import PacketAccounts PacketPost.
From Backend Require Import PacketRestore.
Lemma regs_restore hs ks m0 : SelectFramed.restored (targetcall hs xs m0) k (answer ks).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros reg [<-|[<-|[<-|[<-|[<-|[]]]]]]|]; vm_compute; reflexivity.
Qed.
Lemma slots hs ks D C m0 : authorized shared (kept C) -> outer C = input -> m_regions m0 = [] ->
  returned_slots (rebind shared D) C (targetcall hs xs m0) (answer ks) (kept F) (post m0).
Proof.
  intros Auth Base Empty. unfold returned_slots. cbn zeta. rewrite Base. split.
  - assert (Sp : stack (answer ks) = 132064) by (vm_compute; reflexivity). rewrite Sp.
    assert (Top : top_link input (answer ks) = 132376) by (vm_compute; reflexivity).
    destruct (scan D input _ (kept F) (post m0) (ok_answer ks) eq_refl Top) as (Shape & Words & _). exact (conj Shape Words).
  - split.
    + intros b Fr i r0 A0 Keep Found. change (object_region i (m_regions m0) = Some r0) in Found. rewrite Empty in Found. discriminate.
    + intros kind i Fr Held. contradiction (Auth kind i Held).
Qed.
Lemma receive hs ks site0 b vs m0 C th D : asked hs site0 b vs m0 C th D ->
  generic_receives lookup A B shared D C (targetcall hs vs m0) k site0 vs m0 (answer ks).
Proof.
  intro H. destruct (shape _ _ _ _ _ _ _ _ H) as (-> & N & Args & R & Empty).
  pose proof (values _ _ _ _ _ _ _ H) as Eq. subst vs.
  pose proof (asked_authorized _ _ _ _ _ _ _ _ H) as Auth.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & (_ & _ & Base & _) & Enter & Reg).
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Can & _).
  exists RetVoid,(post m0). split; [|exact (accept _ _ Empty Can N R Args)].
  exists fr,(-1),(final0 m0),(kept F),(readonly F),(arrays F).
  destruct (ir0 E _ Empty) as (Path & Call & Stop & Free).
  split; [reflexivity|]. split; [lia|]. split; [exact Path|]. split; [exact Call|]. split; [exact Stop|].
  split; [exact I|]. split; [exact Free|]. split; [intros n b Bad; contradiction|].
  split; [symmetry; exact Cont|]. split; [apply regs_restore|]. split; [rewrite Base; exact (PacketInputs.caller hs D _ (ok_answer ks))|].
  split.
  - intros [|n a|ds] Sig; try discriminate. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    exists 0,0,CNone. split; [vm_compute; easy|]. split; [apply zero_lower|]. repeat split.
  - split; [rewrite Base; apply retained_answer; exact Empty|]. split; [reflexivity|].
    split; [intros x _; rewrite Base; exact (proj1 (proj2 (ok_answer ks)) x)|]. split; [rewrite Base; vm_compute; reflexivity|].
    split; [apply slots; assumption|exact (PacketRestore.outside hs ks D C th m0 Auth Empty Base Reg)].
Qed.
