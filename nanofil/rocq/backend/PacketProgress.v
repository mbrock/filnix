(** The instruction check follows each transfer to the next listing. We
    show that every reachable state has a corresponding step in the checked
    run. *)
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
Definition returns d n (pc:nat) := match d with Home => False | Getter => pc = 202%nat | Leaf => n = 243%nat /\ pc = 297%nat end.
Lemma replay_state n hs i pc v : execute_n n hs = (i,pc,v) -> v = state n hs.
Proof. intro Eq. unfold state. now rewrite Eq. Qed.
Local Opaque execute_n.
Lemma returning n d log i pc s l h t v hs : justified d log i pc s ->
  nth_error (code (pair i)) pc = Some l -> step pair locate relocate i pc h l s = Some (next src t (Some (back i src t v)),v) ->
  returns d n t -> execute_n (S n) hs = (src,t,v) ->
  forall rest j D c, account log rest i j D c -> exists f, rest = [f] /\ base_frame f t /\ accepts f v.
Proof.
  intros (-> & _ & All) At Step Place Hist rest j D c Why. specialize (All _ _ _ _ Why).
  destruct d; [contradiction| |].
  - destruct All as (_ & _ & f & Eq & Base & Get). destruct (next_get _ _ _ _ _ _ _ Get At Step) as [(a & Bad & _)|[_ Ok]]; [discriminate|].
    change (t = 202%nat) in Place. subst t. now exists f.
  - destruct All as (_ & ks & m0 & f & Eq & Base & _ & _ & _ & Receive). destruct Place as [-> ->].
    exists f. split; [exact Eq|]. split; [exact Base|]. rewrite (replay_state _ _ _ _ _ Hist). exact (Receive hs).
Qed.
Lemma resumed log i t v : (exists rest j D c, account log rest i j D c) ->
  (forall rest j D c, account log rest i j D c -> exists f, rest = [f] /\ base_frame f t /\ accepts f v) ->
  justified Home (back i src t v :: log) src t v.
Proof.
  intros (rest & j & D & c & Why) All. destruct (All _ _ _ _ Why) as (f & -> & (Own & Pc & Saved & Parent) & Accept).
  split; [reflexivity|]. split.
  - pose proof (FunctionImage.pop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Why Accept) as Out. rewrite Own,Pc in Out. do 4 eexists. exact Out.
  - intros tail a D0 c0 Acc. destruct (inspect _ _ _ _ _ _ Acc) as (f0 & j0 & D1 & c1 & Prev & -> & -> & ->).
    destruct (All _ _ _ _ Prev) as (g & Eq & (X & _ & Y & Z) & _). injection Eq as -> ->. now repeat split.
Qed.
Local Transparent execute_n.
Lemma walk log i pc s : reaches pair locate relocate src first log i pc s ->
  exists fuel n hs d, cert (S fuel) n d i pc s /\ execute_n n hs = (i,pc,s) /\ justified d log i pc s.
Proof.
  intro Run. induction Run as [pc At|log i pc s nm Run (fuel & n & hs & d & Tail & Hist & J) At|
    log i pc s op suf args h j t change v Run (fuel & n & hs & d & Tail & Hist & J) At Step].
  - change (Some 5%nat = Some pc) in At. injection At as <-. exists 261%nat,O,[],Home. split; [exact certified|]. split; [reflexivity|].
    split; [reflexivity|]. split; [do 4 eexists; apply FunctionImage.initial|intros rest j D c Why; exact (inspect _ _ _ _ _ _ Why)].
  - cbn [cert] in Tail. rewrite At in Tail. destruct Tail as [Mode Tail]. destruct fuel; [contradiction|].
    exists fuel,(S n),(quiet :: hs),d. split; [exact Tail|]. split; [cbn [execute_n tl]; now rewrite Hist,At|]. destruct d; [exact J|contradiction|exact J].
  - cbn [cert] in Tail. rewrite At in Tail. specialize (proj2 Tail h) as More. rewrite Step in More.
    assert (Next : execute_n (S n) (h::hs) = (j,t,v)) by (cbn [execute_n tl hd]; rewrite Hist,At; cbn [hd]; now rewrite Step).
    destruct (event_of pair locate relocate _ _ _ _ _ _ _ _ _ Step) as [[-> ->]|[->| ->]].
    + destruct fuel; [contradiction|]. exists fuel,(S n),(h::hs),d. split; [exact More|]. split; [exact Next|]. destruct d; [exact J| |exact J].
      destruct J as (-> & Has & All). split; [reflexivity|]. split; [exact Has|]. intros rest a D c Why.
      destruct (All _ _ _ _ Why) as (-> & -> & f & -> & Base & Get).
      destruct (next_get _ _ _ _ _ _ _ Get At Step) as [(z & Eq & Get')|[Bad _]]; [|discriminate]. injection Eq as <-.
      split; [reflexivity|]. split; [reflexivity|]. now exists f.
    + destruct d; try contradiction. unfold transfer in More. destruct (Fin.eq_dec i src) as [->|]; [|contradiction]. destruct (Fin.eq_dec j dst) as [->|]; [|contradiction].
      destruct (_ && _) eqn:X.
      * apply andb_true_iff in X as [X T]. apply andb_true_iff in X as [N P]. apply Nat.eqb_eq in N,P,T. subst n pc t.
        destruct fuel; [contradiction|]. exists fuel,95%nat,(h::hs),Getter. split; [exact More|]. split; [exact Next|].
        assert (Eq : s = get_in hs) by exact (replay_state _ _ _ _ _ Hist). subst s. exact (getting _ _ _ _ _ J At Step).
      * destruct ((n =? 154)%nat && (pc =? 296)%nat && (t =? 54)%nat) eqn:Y; [|contradiction]. apply andb_true_iff in Y as [Y T]. apply andb_true_iff in Y as [N P]. apply Nat.eqb_eq in N,P,T. subst n pc t.
        destruct fuel; [contradiction|]. exists fuel,155%nat,(h::hs),Leaf. split; [exact More|]. split; [exact Next|].
        assert (Eq : s = before hs) by exact (replay_state _ _ _ _ _ Hist). subst s. now apply entering.
    + destruct More as (-> & Place & More). destruct fuel; [contradiction|]. exists fuel,(S n),(h::hs),Home. split; [exact More|]. split; [exact Next|].
      exact (resumed _ _ _ _ (proj1 (proj2 J)) (returning n _ _ _ _ _ _ _ _ _ _ J At Step Place Next)).
Qed.
