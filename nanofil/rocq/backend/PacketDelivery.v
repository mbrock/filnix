(** The adapter must restore the sender's registers and report a
    void return. We match the result in the buffer to the IR return after
    promotion. *)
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
From Backend Require Import PacketHeld PacketSurvive.
From Backend Require SelectFramed SelectGenericSend SelectFileExit.
Lemma metadata D base s : fixed base -> fixed s -> metadata_kept (rebind shared D) base s.
Proof. intros L R x X. pose proof (metadata_range D x X) as I. destruct (L x I), (R x I). split; congruence. Qed.
Lemma post_history s : frame_ok s -> low_check s = true -> PacketHeap.history s t.
Proof.
  intros (Fix & Map & _) Grant. split; [intros x _; apply Map|]. split; [exact Fix|right].
  split; [reflexivity|intros x X; apply low_bytes; [exact Grant|lia]].
Qed.
Lemma post_retained base : fixed base -> retained W base t v (kept F) (readonly F) (arrays F).
Proof.
  intro Fix. constructor.
  - exact (post_history _ ok_ret grant_ret).
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros a Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - exact (metadata D' _ _ Fix fixed_ret).
Qed.
Lemma restored : SelectFramed.restored child k v.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [intros reg [<-|[<-|[<-|[<-|[<-|[]]]]]]|]; vm_compute; reflexivity.
Qed.
Lemma result_regs : get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 8 /\ SelectGenericSend.cell_at start v 0 0 0.
Proof. vm_compute; easy. Qed.
Lemma deliver C (test : tracked -> Prop) : continuation C = k -> fixed (outer C) -> stack (outer C) >= 132392 \/ outer C = start ->
  tls (outer C) = 128 -> limit (outer C) = 131072 -> (forall x, mapped (outer C) x = true) ->
  test (kept F) -> PacketRoot.packet_delivery E test C W (env B) child k v RetVoid t.
Proof.
  intros Cont Fix Base TLS Lim Map Test. exists fr,(-1),finish,(kept F),(readonly F),(arrays F).
  split; [reflexivity|]. split; [lia|]. split; [apply steps|]. split; [reflexivity|]. split; [exact stopped|].
  split; [exact I|]. split; [reflexivity|]. split; [intros n b Bad; contradiction|].
  split; [symmetry; exact Cont|]. split; [exact restored|]. split; [exact (callers D' _ _ ok_ret Base)|].
  split.
  - intros [|n a|ds] Eq; try discriminate. destruct result_regs as (R & X & C0). split; [exact R|]. split; [exact X|].
    exists 0,0,CNone. split; [exact C0|]. split; [apply zero_lower|]. repeat split.
  - split; [exact (post_retained _ Fix)|]. split; [reflexivity|]. split; [intros x _; rewrite Map; reflexivity|].
    split; [rewrite TLS,Lim; vm_compute; reflexivity|]. split; [exact Test|].
    apply holds; [exact ok_ret|exact saved_ret|intros x cap Bad; contradiction|].
    apply PlainHandles.plain_separated. intros x X b r0 Bad. contradiction.
Qed.
Lemma delivered : PacketRoot.packet_delivery E (fun K => returned_slots W F child v K t) F W (env B) child k v RetVoid t.
Proof.
  apply deliver; [reflexivity|exact (proj1 (proj2 initial))|left; vm_compute; easy|reflexivity|reflexivity|intros; reflexivity|].
  destruct (scan D' input v (kept F) t ok_ret eq_refl ltac:(vm_compute; reflexivity)) as (S & T & _).
  split; [exact (conj S T)|]. split; [intros b Fr i r0 A0 Bad; contradiction|auto].
Qed.
Lemma file_result : PacketRoot.result E W (env B) child (Returned k) v RetVoid t.
Proof.
  change (PacketRoot.generic_file_result E W (env B) child k v RetVoid t). split.
  - apply deliver; [vm_compute; reflexivity|exact fixed_start|right; reflexivity|reflexivity|reflexivity|intros; reflexivity|].
    assert (Sp : stack v = 132064) by (vm_compute; reflexivity). rewrite Sp.
    assert (Tp : top_link start v = 132376) by (vm_compute; reflexivity).
    exact (scan D' start v (kept F) t ok_ret eq_refl Tp).
  - split; [exact fit|intros [|n a|ds] Eq; try discriminate; now exists []].
Qed.
