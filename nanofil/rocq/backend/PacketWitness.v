(** We check each memory access on every execution of the two files.
    Both files use the same view, so this example does not test a change
    of names on return. *)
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
From Backend Require Import PacketMode PacketReceive ImageGetter.
From Backend Require Import PacketGetter.
From Backend Require Import PacketExplain PacketTrace.
From Backend Require Import PacketProgress PacketPermission.
From Stdlib Require Import Relations.
Lemma ir_allowed d pc s rest j D c : describes d pc s rest j D c ->
  exists ir, ir_reaches E (env (pair j)) c ir /\ allowance (adapter_phase d) s c ir.
Proof.
  assert (Start : exists ir, ir_reaches E (env A) first ir /\ allowance false s first ir).
  { eexists. split; [eexists; exists (-1); split; [reflexivity|apply rt_refl]|]. repeat split; discriminate. }
  destruct d.
  - intros (_ & -> & _ & ->). exact Start.
  - intros (-> & -> & _). exact Start.
  - intros (-> & hs & m0 & f & _ & _ & -> & Empty & _). exists (snap m0). split.
    + exists fr,(-1). split; [reflexivity|now apply snapshot].
    + split; [apply sp_push|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intro. now exists m0.
Qed.
From Backend Require Import FileCuts ImagePoint ImagePolicy ImageEnter.
From Backend Require PacketAsk.
Local Abbreviation views := (ImageViews.constant shared).
Definition current i D c pc s := (i = src /\ D = empty_frame /\ c = first) \/
  exists log rest, reach log i pc s /\ account log rest i i D c.
Local Opaque execute_n.
Lemma observed i D c pc s : active pair locate relocate i c (current i D c) pc s ->
  exists log rest, reach log i pc s /\ account log rest i i D c.
Proof.
  intros [[(-> & -> & ->)|H] (log & Run & Depth)]; [|exact H].
  destruct (walk _ _ _ _ Run) as (fuel & n & hs & d & Tail & Hist & J).
  pose proof (proj1 J) as Which. destruct d; [|discriminate|discriminate]. exists log,[]. split; [exact Run|exact (host _ _ _ J)].
Qed.
Lemma away_case i D c pc s l j t : active pair locate relocate i c (current i D c) pc s ->
  nth_error (code (pair i)) pc = Some l -> foreign pair locate relocate i l s = Some (j,t) ->
  i = src /\ D = empty_frame /\ c = first /\ j = dst /\ exists hs,
   (pc = 201%nat /\ t = r /\ s = get_in hs) \/ (pc = p /\ t = q /\ s = before hs).
Proof.
  intros Active At Away. destruct (observed _ _ _ _ _ Active) as (log & rest & Run & Why).
  destruct (walk _ _ _ _ Run) as (fuel & n & hs & d & Tail & Hist & J).
  cbn [cert] in Tail. rewrite At in Tail. destruct l as [[nm|]| |op suf ops|]; try contradiction; try discriminate.
  specialize (proj2 Tail quiet) as Test. unfold step in Test. rewrite Away in Test.
  destruct (enter_local _ _ _ _) as [[[a|why] v]|]; try contradiction.
  destruct d; try contradiction. unfold transfer in Test. destruct (Fin.eq_dec i src) as [->|]; [|contradiction].
  destruct (Fin.eq_dec j dst) as [->|]; [|contradiction].
  destruct (proj2 (proj2 J) _ _ _ _ Why) as (_ & _ & -> & ->).
  do 4 (split; [reflexivity|]). exists hs. rewrite (replay_state _ _ _ _ _ Hist).
  destruct (_ && _)%bool eqn:X.
  - rewrite !andb_true_iff,!Nat.eqb_eq in X. destruct X as [[-> ->] ->]. left. repeat split.
  - destruct ((n =? 154)%nat && (pc =? 296)%nat && (t =? 54)%nat) eqn:Y; [|contradiction].
    rewrite !andb_true_iff,!Nat.eqb_eq in Y. destruct Y as [[-> ->] ->]. right. repeat split.
Qed.

Local Transparent execute_n.
Lemma thunk i D c : thunk_cut pair locate relocate views lookup i D c (current i D c).
Proof.
  intros pc s l a j t Active At Decode Away.
  destruct (away_case _ _ _ _ _ _ _ _ Active At Away) as (-> & -> & -> & -> & hs & [(-> & -> & ->)|(-> & -> & ->)]).
  - change (Some (ins0 "call" [plt "pizlonated_leaf"]) = Some l) in At. injection At as <-. discriminate Decode.
  - change (Some SelectIndirectLink.generic_line = Some l) in At. injection At as <-.
    split. { clear -hs. split; [vm_compute; lia|]. split; [vm_compute; easy|vm_compute; reflexivity]. }
    right. split; [reflexivity|]. exists site,binding,xs,m,F,input,D',r.
    split; [exact (PacketInputs.ask hs)|]. split; [exact (proj1 (proj2 PacketAsk.packet_entry))|].
    split; [exact (proj1 (proj2 (proj2 PacketAsk.packet_entry)))|]. intros v _. left. repeat split.
Qed.
Lemma getter i D c : getter_cut pair locate relocate views i D c (current i D c).
Proof.
  intros pc s l nm j t Active At Local Form Away.
  destruct (away_case _ _ _ _ _ _ _ _ Active At Away) as (-> & -> & -> & -> & hs & [(-> & -> & ->)|(-> & -> & ->)]).
  2: { change (Some SelectIndirectLink.generic_line = Some l) in At. injection At as <-. discriminate Form. }
  change (Some (ins0 "call" [plt "pizlonated_leaf"]) = Some l) in At. injection At as <-.
  split. { clear -hs. split; [vm_compute; lia|]. split; [vm_compute; easy|vm_compute; reflexivity]. }
  split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|]. split; [vm_compute;easy|]. split; [vm_compute;easy|].
  exists name,m. eexists. split; [now injection Form|]. split; [exact (proj1 (proj2 PacketAsk.packet_entry))|].
  split; [split; [intros x X; reflexivity|split; [apply get_fixed|left; vm_compute; easy]]|].
  split; [eapply getter_pair_request with (b:=41040); left; split; [left; exact PacketLinks.outside|]; repeat split|].
  intros v _. left. repeat split.
Qed.
