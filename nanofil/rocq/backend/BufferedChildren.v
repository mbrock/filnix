(** A packet send transfers control to another file. We follow the
    machine step to the child's entry and record how the caller will
    receive a result at its own continuation. *)
From Backend Require ColdRequest DirectManifest NextChoice BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  SelectReturn Joint LibraryOffer JointInvariant JointFamilies BufferedChildDirect BufferedChildPacket
  BufferedBridge DirectEntry PacketManifest Ownership BufferedAccess BufferedChildFixed
  FixedActivation DirectGrants PacketRoot MissEntry.
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Pass : JointFamilies.checked_calls arms raw locate units relocate V providers library provide mark.
Hypothesis Scan : PacketManifest.providers_ok raw units V providers locate relocate = true.
Hypothesis Built : forall i, built (files i).
Hypothesis Place : placed files locate units relocate.
Hypothesis Load : Joint.PacketLoad raw V providers locate relocate.
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first.
Section History.
Context {loader : option ColdRequest.snapshot}.
Let why := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Hypothesis Honesty : Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first.

(** The child starts with the return address that the machine pushed.
    The extended history records which caller supplied its arguments. *)
Lemma access_with i D c how :
  (FixedActivation.entry (active_world V i D) (files i) c how -> DirectGrants.frame first (call_machine c) ->
    BufferedAccess.ready (active_world V i D) (program (files i)) c /\ BufferedChildFixed.stores V D i (program (files i)) c) ->
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how.
Proof.
  intros Access log p u j q v rest site b xs m F thread d r A B w k child receive Cross Why Entry Ask Get Def Route Unique Account.
  destruct Cross as (Run & _ & _ & op & suf & args & h & At & Step).
  destruct Entry as (Called & _ & Act & Honest & _ & Anchor & Frame & Space & _).
  destruct (Access Act Frame) as [Public Law].
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Machine : v = call_machine child).
  { fold owner files in Step. unfold FunctionImage.step in Step. rewrite Away in Step. unfold enter_local in Step.
    destruct (_ && _)%bool; [now inversion Step|discriminate]. }
  pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & _ & Enter & _).
  assert (Pc : SelectReturn.caller_pc (call_machine child) = k) by exact (eq_trans (proj1 Enter) Cont).
  split; [exact Machine|]. split; [exact Pc|].
  assert (Event : BufferedEvent.buffered_call_roots (extra:=extra) files locate units V L i p u j q D c how d child receive).
  { eapply BufferedEvent.named_packet; [exact (proj1 Public)|eassumption..]. }
  assert (Next : why (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child BufferedOrigin.ordinary).
  { eapply ImageExtended.buffered_call; eassumption. }
  split; [exact Next|].
  assert (Reached : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child BufferedOrigin.ordinary).
  { do 2 eexists. exists q. split; [rewrite <- Machine; exact (execute files locate relocate start first log i p u op suf args h j q (Some (into i p u j q)) v Run At Step)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 Route))))|exact Next]. }
  apply child_facts in Account as [Account Roots].
  destruct (BufferedChildPacket.receive raw locate units relocate V providers library provide mark first Pass Scan Built Load Laws Check
    i j D c how site b xs m p u F thread d q r Public Law Honest Anchor Frame Space Ask Get Def Route Account)
    as (Source & Anchor2 & Frame2 & Space2 & Window & Link).
  split; [exact Reached|]. split; [exact Account|]. split; [exact Source|]. split.
  - apply (Honesty i D c how p u j q d child Frame Called); [|exact Reached].
    right. right. now exists receive.
  - split; [|exact (conj Anchor2 (conj Frame2 (conj Space2 (conj Window (conj (fun _ => Link) Roots)))))].
    change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None). rewrite Pc. exact (proj2 Unique j (proj1 Get)).
Qed.

Lemma push_with i D c how : BufferedOrigin.fixed_buffer c = true -> JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how.
Proof.
  intro Fixed. apply access_with. intros Act _.
  destruct (BufferedChildDirect.source _ _ _ _ Act Fixed) as [Public Law].
  exact (conj (BufferedAccess.ordinary _ _ _ Public) (or_introl Law)).
Qed.

(** A converted parent can send a named packet using the same stack loan
    and store permissions that it uses for a direct call. *)
Theorem converted_with i D c K ro site ys words rc :
  FixedActivation.admission (at_file V start) (files start) first ->
  PacketRoot.adapter c = true -> MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc ->
  JointFamilies.PacketRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c
    (BufferedOrigin.packet ys (call_arguments c)).
Proof.
  intros Initial Test Entry. apply access_with. intros _.
  exact (BufferedChildDirect.converted_access raw V providers start first i D c K ro site ys words rc Initial Test Entry).
Qed.

End History.
Definition push_access := @access_with None Runtime.
Definition push := @push_with None Runtime.
Definition converted := @converted_with None Runtime.
Theorem children : BufferedBridge.children (extra:=extra) raw locate units relocate V providers start first.
Proof.
  intros i D c how _ Fixed. split; [|exact (push i D c how Fixed)].
  exact (BufferedChildDirect.direct (extra:=extra) raw locate units relocate V providers start first Built Place Laws Check Runtime i D c how Fixed).
Qed.
End Image.
End PrivateRoots.
