(** The private body receives a pointer to a new object. We show that
    the collector can find that object while the sender remains suspended. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossEdge PacketImage PacketFixture PacketHeap PacketStates PacketTrace PacketIR PacketFirst PacketBodyCut.
From Backend Require OpenLocated SelectMap SelectForwardWindow.
From Stdlib Require Import Relations.
From Backend Require Import PacketSeed PacketScan PacketHeld PacketSurvive PacketDelivery.
Lemma blank_t : blank t.
Proof. apply blank_snap; [do 9 (constructor; [now right|]); constructor|apply blank_alloc; reflexivity]. Qed.
Lemma priv : private_heap start K0 t ro0 arr0 body_state.
Proof.
  intros s M Change. assert (Low : forall x, 0 <= x < 96 -> bytes s x = PacketImage.grant x).
  { intros x I. rewrite <- (low_bytes _ grant_body x I). apply Change.
    change (~ (98304 <= x < 132056 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia. }
  apply blank_heap; [apply PlainHandles.plain_authorized|exact blank_t|intros x X; rewrite M; exact (proj1 (proj2 ok_body) x)| | |reflexivity|reflexivity].
  - intros x X. apply Low. lia.
  - intros x X. rewrite Low by lia. rewrite <- (inside input x) by lia. apply cleared; exact X.
Qed.
Lemma above_protected x : protected_word W start K0 t arr0 body_state x -> 96 <= x.
Proof.
  intros [Res|Meta|Frame|n g flag Cache|g Pend|s b obj a lw Ch K Found Ptr NZ].
  - change (98304 <= x < 132064 \/ 128 <= x < 152 \/ 256 <= x < 768) in Res. lia.
  - pose proof (metadata_range D' x Meta). lia.
  - destruct Frame as (p0 & o & _ & Floor & [[X|(i & [I _] & X)]|(q0 & Aux & X)]); change (132064 <= p0) in Floor; try lia.
    pose proof (storage_floor start (stack start+8) p0 o q0 96 ltac:(change (96 <= 132064); lia) ltac:(lia) Aux). lia.
  - discriminate.
  - contradiction.
  - contradiction NZ. reflexivity.
Qed.
Lemma sep x : 96 <= x -> forall b r0, K0 b -> object_region b (m_regions t) = Some r0 ->
    96 = r_end r0 /\ ~ in_array arr0 b r0 x /\ forall a q, box_at t arr0 body_state b a q -> x < q \/ q+16 <= x.
Proof.
  intros X b r0 _ R. destruct (only _ _ R) as [-> ->]. split; [reflexivity|].
  split; [intros [Bad _]|intros a q0 (o & _ & _ & Bad & _)]; contradiction Bad; reflexivity.
Qed.
Lemma kept0 : SelectRetained.retained_on W other child entered body_state K0 ro0 arr0.
Proof.
  constructor.
  - exact (post_history _ ok_body grant_body).
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - exact priv.
  - intros n g flag. discriminate.
  - intros x X b r0 K R. pose proof (above_protected _ X) as H. destruct (sep x H b r0 K R) as [_ Other].
    destruct (only _ _ R) as [-> ->]. split; [right; exact H|exact Other].
  - apply PlainHandles.plain_shadow. split; [intros lw b flag|split; intros lw n]; intros (d & r0 & a & _ & _ & _ & NZ & _); contradiction NZ; reflexivity.
  - exact (PacketDelivery.metadata D' _ _ fixed_start fixed_body).
  - apply holds; [exact ok_body|exact saved_body|intros x cap Bad; contradiction|].
    apply PlainHandles.plain_separated.
    intros x X b r0 K R. destruct (sep x (high_D x X) b r0 K R) as [Eq Other]. split; [right; rewrite <- Eq; exact (high_D x X)|exact Other].
  - intros b Bad. contradiction.
Qed.
Local Opaque body_state.
Lemma top_body : top_link start body_state = 132376.
Proof. vm_compute; reflexivity. Qed.
Lemma resident : body_resident W other child entered body_state.
Proof.
  exists K0,ro0,arr0. split; [exact kept0|]. split; [intros x n b Bad; contradiction|]. split; [exact incoming0|].
  split; [|split]; try (intros a b ptr (_ & _ & [H|[H|[H|[H|[H|[H|[]]]]]]] & _); discriminate H).
  split; [exists []; split; [constructor|vm_compute; reflexivity]|]. split; [|reflexivity].
  assert (Top : top_link start body_state = 132376) by (vm_compute; reflexivity).
  destruct (scan D' start body_state K0 t ok_body eq_refl Top) as (_ & Words & Aux).
  split; [intros x _; exact (proj1 (proj2 ok_body) x)|exact (conj Words Aux)].
Qed.
