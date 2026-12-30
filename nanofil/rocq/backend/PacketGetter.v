(** The sender calls a [[getter]] in the other file to find the function
    object. The sender still owns its stack while the getter runs. *)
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
From Backend Require Import PacketMode PacketReceive ImageGetter ImagePoint.
Definition account := explains pair locate units (ImageViews.constant shared) lookup src first.
Definition base_frame (f : @suspended 2) resume0 := owner f = src /\ resume f = resume0 /\ FunctionImage.saved f = empty_frame /\ parent f = first.
Definition get_state pc s (receive : machine -> Prop) := exists State : nat -> machine -> Prop,
  State pc s /\ forall j u, State j u ->
    forall l h a v, nth_error (code B) j = Some l -> step pair locate relocate dst j h l u = Some (a,v) ->
       (exists t, a = next dst t None /\ State t v) \/ (a = next src 202 (Some (back dst src 202 v)) /\ receive v).
Lemma next_get pc s receive l h a v : get_state pc s receive -> nth_error (code B) pc = Some l ->
  step pair locate relocate dst pc h l s = Some (a,v) ->
  (exists t, a = next dst t None /\ get_state t v receive) \/ (a = next src 202 (Some (back dst src 202 v)) /\ receive v).
Proof.
  intros (S & Here & All) At Run. destruct (All _ _ Here _ _ _ _ At Run) as [(t & -> & Next)|Result]; [left; exists t; split; [reflexivity|now exists S]|now right].
Qed.
Lemma get_fixed hs : fixed (get_in hs).
Proof. apply checked; [vm_compute; reflexivity|intros x; reflexivity]. Qed.
Lemma push_only u l s h : foreign pair locate relocate src l u = Some (dst,r) -> step pair locate relocate src 201 h l u = Some (next dst r (Some (into src 201 u dst r)),s) -> push_address u (address_of (addr A) 202) = s.
Proof. intros Hit Step. unfold step in Step. rewrite Hit in Step. unfold enter_local in Step. destruct (_ && _); [|discriminate]. injection Step as Eq. exact Eq. Qed.
Lemma begin_get hs n receive h l s : getter_route pair locate src dst r n -> getter_request pair shared src dst n (get_in hs) receive ->
  nth_error (code A) 201 = Some l -> step pair locate relocate src 201 h l (get_in hs) = Some (next dst r (Some (into src 201 (get_in hs) dst r)),s) -> get_state r s receive.
Proof.
  intros Route Request At Step. assert (N : n = name).
  { destruct Request as [b [(Out & _)|(g & (_ & flag & _ & Row & _) & _)]]; [exact (proj2 (external src n Out))|discriminate]. }
  subst n.
  assert (Unique : unique_line pair locate src 202) by (split; [reflexivity|intros i Ne; destruct (either_file i) as [->| ->]; [contradiction|reflexivity]]).
  assert (Hist : represents_memory shared (get_in hs) m) by (split; [intros x X; reflexivity|split; [apply get_fixed|left; vm_compute; easy]]).
  assert (Bind : getter_binding pair shared src dst name).
  { left. exists 41168. split; [exact PacketLinks.outside|]. repeat split. }
  assert (Provider : provider_row pair shared shared src dst name) by (intros g flag _ Row; discriminate).
  pose proof (ImageGetter.getter pair locate relocate (ImageViews.constant shared) src empty_frame first dst r name 201%nat (get_in hs) m receive (build dst)
    (runtime_ok empty_frame dst ltac:(intros x Bad; contradiction)) (cache_clear _ _ _ (or_introl first_ready)) Route Bind Provider Hist Request Unique
    ltac:(split; [vm_compute; lia|split; [vm_compute; easy|vm_compute; reflexivity]]) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;easy) ltac:(vm_compute;easy)) as (State & Init & More).
  assert (Hit : foreign pair locate relocate src l (get_in hs) = Some (dst,r)).
  { change (Some (ins0 "call" [plt "pizlonated_leaf"]) = Some l) in At. injection At as <-. reflexivity. }
  pose proof (push_only _ _ _ _ Hit Step) as Eq. subst s.
  exists State. split; [exact Init|intros j u State0; exact (proj2 (proj2 (proj2 (proj2 (More _ _ State0)))))].
Qed.
