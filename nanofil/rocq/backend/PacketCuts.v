(** The sender calls the [[getter]] and then the variadic function.
    We use the instruction trace to recover the arguments at each call
    and the machine state that each return delivers. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketLinks PacketFirst
  PacketStates PacketReplay PacketInputs PacketIR PacketAccounts PacketPost PacketMode PacketGetter
  PacketExplain PacketTrace PacketProgress PacketPermission FileCuts ImagePoint ImagePolicy ImageEnter
  PacketWitness PacketExit PacketHost.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink PacketAsk SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Abbreviation views := (ImageViews.constant shared).
Local Opaque state.

Lemma local_run i D c : called pair locate units relocate views lookup src first i D c ->
  inside_cut pair locate relocate views lookup i D c (current i D c).
Proof.
  intros (log0 & rest0 & pc0 & Run0 & Label & Account). split.
  { intros pc Eq. rewrite Label in Eq. injection Eq as <-. right. now exists log0,rest0. }
  intros pc s Active. destruct (observed _ _ _ _ _ Active) as (log & rest & Run & Why).
  destruct (walk _ _ _ _ Run) as (fuel & n & hs & d & Tail & Hist & J).
  pose proof (proj2 (proj2 J) _ _ _ _ Why) as Shape. cbn [cert] in Tail. split.
  - intros op suf args At. rewrite At in Tail. destruct Tail as [Test _]. unfold check in Test.
    destruct (file_decode _ _); [eexists; reflexivity|discriminate].
  - split.
    { intros op suf args At h. rewrite At in Tail. specialize (proj2 Tail h) as More.
      destruct (step _ _ _ _ _ _ _ _) as [[a v]|]; [now exists a,v|contradiction]. }
    split.
    { destruct (ir_allowed _ _ _ _ _ _ _ Shape) as (ir & Reach & Allow). exists ir. split; [exact Reach|].
      intros [x z need] (op & suf & args & effect & At & Decode & Attempt). rewrite At in Tail.
      destruct Tail as [Test _]. unfold check in Test. rewrite Decode in Test.
      exact (allowed _ _ _ _ _ _ _ _ Allow (audited _ _ _ _ _ _ _ Test Attempt)). }
    split.
    { intros nm At. right. exists log,rest. split; [eapply FunctionImage.skip; eassumption|exact Why]. }
    intros op suf args h l At Local. unfold l in *. split.
    { intros t v Go. right. exists log,rest. split; [|exact Why].
      eapply FunctionImage.execute with (change:=None) (h:=h); [exact Run|exact At|].
      unfold step. now rewrite Local,Go. }
    intros x v Halted. rewrite At in Tail. specialize (proj2 Tail h) as More.
    unfold step in More. rewrite Local,Halted in More. destruct (locate x) as [[j t0]|] eqn:Hit.
    + destruct More as (-> & Place & _). destruct d; [contradiction| |].
      { destruct Shape as [Eq _]. rewrite (proj1 J) in Eq. discriminate. }
      assert (Next : execute_n (S n) (h::hs) = (src,t0,v)).
      { cbn [execute_n tl hd]. rewrite Hist,At. cbn [hd]. unfold step. now rewrite Local,Halted,Hit. }
      destruct Place as [-> ->]. destruct Shape as (-> & ks & m0 & f & _ & _ & -> & _ & (si & C & th & Ask) & _).
      pose proof (proj1 layout _ _ _ Hit) as Addr. apply Amd64File.located in Addr as [_ Addr]. change (k = x) in Addr. subst x.
      split; [vm_compute; reflexivity|]. exists RetVoid,(post m0). rewrite (replay_state _ _ _ _ _ Next).
      exact (leaf_result ks (h::hs) m0 si C th D Ask).
    + destruct More as (-> & -> & -> & ->). destruct Shape as (_ & -> & -> & ->).
      change (Some (Ins "ret" None []) = Some (Ins op suf args)) in At. injection At as <- <- <-.
      rewrite (replay_state _ _ _ _ _ Hist) in Halted. split; [reflexivity|]. exists RetVoid,t.
      assert (Exit : at_exit hs h = v).
      { exact (f_equal (fun z : option (_ * machine) => match z with Some (_,s0) => s0 | None => input end) Halted). }
      rewrite <- Exit. exact (terminal hs h).
Qed.

Theorem leaf_cuts i D c : called pair locate units relocate views lookup src first i D c ->
  exists inv, cuts pair locate units relocate views lookup i D c inv.
Proof.
  intro Called. exists (current i D c). split.
  { intros pc s l nm j t0 _ _ _ Bad. contradiction (no_override _ _ _ _ Bad). }
  split; [apply PacketWitness.thunk|]. split; [apply PacketWitness.getter|]. split; [now apply local_run|].
  intros pc s l j t0 Active At Away.
  destruct (away_case _ _ _ _ _ _ _ _ Active At Away) as (-> & -> & -> & -> & hs & [(-> & -> & ->)|(-> & -> & ->)]).
  - change (Some (ins0 "call" [plt "pizlonated_leaf"]) = Some l) in At. injection At as <-.
    destruct (PacketWitness.getter src empty_frame first 201%nat (get_in hs) (ins0 "call" [plt "pizlonated_leaf"]) "pizlonated_leaf" dst r Active eq_refl eq_refl eq_refl Away)
      as (Push & Align & Limit & Slack & Upper & n & mem & acc & Eq & Route & Hist & Request & Continue).
    split; [exact Push|]. exists acc. split; [|exact Continue].
    eapply getter_call with (n:=n) (m:=mem); [reflexivity|now rewrite <- Eq|exact Away|exact Route|exact Align|exact Limit|exact Slack|exact Upper|exact Hist|exact Request].
  - change (Some SelectIndirectLink.generic_line = Some l) in At. injection At as <-.
    assert (Decode : exists a, file_decode (code A) SelectIndirectLink.generic_line = Some (Extra (Indirect a))) by (eexists; reflexivity).
    destruct Decode as [a Decode].
    destruct (PacketWitness.thunk src empty_frame first p (before hs) SelectIndirectLink.generic_line a dst q Active eq_refl Decode Away) as (Push & [[Bad _]|[_ (si & b & vs & mem & C & th & D0 & r0 & Ask & Route & Def & Continue)]]); [discriminate Bad|].
    split; [exact Push|]. eexists. split; [eapply generic_call; [exact Ask|exact Route|exact Def|exact Away]|exact Continue].
Qed.
