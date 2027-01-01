(** When the signature matches, the caller pushes a return address
    and enters the implementation directly. The child inherits the
    caller's stack limits and must return through the same address. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require PointerRuntime DirectInventory LinkedIR LinkedPacket ColdRequest.
From Backend Require BufferedAccess BufferedChildDirect BufferedChildFixed MissEntry.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent NativeEntry LinkedRows SelectReturn
  DirectEntry DirectGrants Ownership StackWindow EntryCarry JointFamilies FixedActivation JointInvariant
  PointerTarget PointerReady FastEvent FixedSender Indirect PacketRoot PointerBinding.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis PlainBinding : JointFamilies.binding_ok (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Good : forall i, built (files i).
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.
Lemma sender_with {loader} i D c how : PointerBinding.valid c how ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  FixedSender.ready (active_world V i D) (program (files i)) c how.
Proof.
  intros Binding (_ & _ & Act & _). split; [exact (proj1 Act)|].
  destruct (BufferedOrigin.fixed_buffer c) eqn:B; [exact (proj2 (proj2 Act B))|].
  rewrite (Binding B). exact I.
Qed.
Definition sender_for := @sender_with None.
Lemma sender i D c how : JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  FixedSender.ready (active_world V i D) (program (files i)) c how.
Proof.
  intro Entry. exact (sender_for _ _ _ _ (PlainBinding _ _ _ _ (proj1 Entry)) Entry).
Qed.

(** A pointer can name a provider without a direct call to its symbol.
    We check the file that supplies the matching function and use only
    that function's frame bound. *)
Definition targets i c how := forall j cfg site b q,
  i <> j -> BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env (files i)) c cfg ->
  indirect_site (env (files i)) cfg site -> LinkedPacket.matched site (callee b) = true ->
  direct_route L (files i) (files j) site b q -> In (IFunc (callee b)) (program (files j)) ->
  DirectInventory.check (at_file V j) (program (files j)) (call_machine first) = true /\
  DirectEntry.target (shared_world V) (program (files j)) (IFunc (callee b)) = true.

Lemma checked_targets i c how : targets i c how.
Proof.
  intros j cfg site b q _ _ _ _ _ Member.
  pose proof (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)) as Test.
  apply Bool.andb_true_iff in Test as [Inventory All].
  exact (conj Inventory (proj1 (forallb_forall _ _) All _ Member)).
Qed.

Section History.
Context {loader : option ColdRequest.snapshot}.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
(** The caller may have converted its own arguments before making this
    call. Both entry rules preserve the stack and the registered roots. *)
Lemma fast_by_with (Run : PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first)
    i D c how (Targets : targets i c how) p u j q site b xs ys m F thread d :
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b ys m u k in
  entry i D c how -> (FixedSender.ready w (program A) c how \/
    BufferedAccess.ready w (program A) c /\ BufferedChildFixed.stores V D i (program A) c) ->
  pushable files i p u -> i <> j -> unique_line files locate i (S p) ->
  limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) ->
  FastEvent.fast_ask_roots extra L w A B c how site b xs ys m p u F thread d q ->
  child_account files V L first extra j child BufferedOrigin.ordinary -> called j d child BufferedOrigin.ordinary ->
  SelectReturn.caller_pc (call_machine child) = k /\ locate k = Some (i,S p) /\ BufferedOrigin.buffered child = false /\ entry j d child BufferedOrigin.ordinary.
Proof.
  intros A B w k child Entry Ready Room Ne Unique Floor Ask Account Reached.
  destruct Entry as (Called & _ & _ & Honest & _ & Anchor & Frame & Space & _).
  pose proof Ask as (Match & _ & _ & (cfg & Reach & _ & Site & _) & _ & Found & Route & _ & _ & _ & _ &
    (Cont & _ & Context & [(Valid & _ & Base & Loan & Less & Links & Rows & Map) Args] & _ & Wire & Enter) & _ & Reg & _).
  pose proof (find_fn_in _ _ _ Found) as Member.
  change (In (IFunc (callee b)) (ge_module (env (files j)))) in Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))) in Member.
  destruct (Targets j cfg site b q Ne Reach Site Match Route Member) as [Inventory Target].
  destruct Route as (_ & _ & Label).
  apply child_facts in Account as [Account Roots].
  destruct (proj1 Account) as [Local Global].
  assert (Access : FixedSender.ready w (program A) c how \/ BufferedAccess.ready w (program A) c) by tauto.
  destruct (PointerTarget.cross V first L i j D c how A B site b xs ys m p u F thread d q
    Inventory Target Member Anchor Ask Access Honest Floor (proj1 (proj2 Room))
    (EntryCarry.pending files V j D child Global) (requirements files V j D child (Laws j) Member Local)) as [Cross Anchor2].
  assert (Fixed : ready (active_world V j d) (program B) child).
  { destruct Context as (_ & _ & _ & _ & Words). rewrite Base in Words.
    destruct Ready as [R|[R Stores]].
    - exact (PointerReady.cross_ready_without_sites V D i j (program A) (program B) c how F child thread d (rt A)
        Valid R Honest Cross Base Loan Less Wire Enter Links Rows (conj Map Words) Args Reg).
    - exact (BufferedChildFixed.cross_ready_without_sites V D i j (program A) (program B) c F child thread d (rt A)
        Valid R Stores Honest Cross Base Loan Less Wire Enter Links Rows (conj Map Words) Args Reg). }
  fold k child in Enter,Less,Cont. pose proof Enter as (PC & Low & Align & _ & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
  split; [exact (eq_trans PC Cont)|]. split; [exact (proj1 Unique)|].
  pose proof (BufferedEvent.fixed _ _ _ Fixed) as Off. pose proof Off as Adapter.
  split; [exact Off|].
  unfold BufferedOrigin.buffered in Adapter. apply Bool.orb_false_iff in Adapter as [Ad _].
  split; [exact Reached|]. split; [exact Account|]. split; [exact (FixedActivation.initial _ B child (FixedActivation.fast_admission _ B child Fixed))|].
  split; [exact (Run i j q D d child F thread BufferedOrigin.ordinary Honest Label (or_introl Reg) Reached)|]. split.
  - change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None). rewrite PC,Cont. exact (proj2 Unique j Ne).
  - split; [exact Anchor2|]. split; [exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|].
    unfold BufferedOrigin.lender at 1. rewrite Off. split.
    { eapply (DirectEntry.inherit_space _ (active_world V j d) _ _ (BufferedOrigin.lender c) Enter); [now rewrite StackWindow.machine_of_lender|now rewrite StackWindow.machine_of_lender|reflexivity|reflexivity|exact Space]. }
    split; [|split; [congruence|exact Roots]].
    unfold BufferedOrigin.lender at 2. rewrite Off. eapply StackWindow.child; [exact Fixed|rewrite StackWindow.machine_of_lender; exact (proj1 Anchor2)|exact Enter|exact Base|exact Less|].
    rewrite StackWindow.machine_of_lender.
    destruct Frame as [->|(_ & _ & [_ High] & _)]; lia.
Qed.

Lemma fast_with (Run : PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first)
    i D c how p u j q site b xs ys m F thread d :
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b ys m u k in
  entry i D c how -> FixedSender.ready w (program A) c how ->
  pushable files i p u -> i <> j -> unique_line files locate i (S p) ->
  limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) ->
  FastEvent.fast_ask_roots extra L w A B c how site b xs ys m p u F thread d q ->
  child_account files V L first extra j child BufferedOrigin.ordinary -> called j d child BufferedOrigin.ordinary ->
  SelectReturn.caller_pc (call_machine child) = k /\ locate k = Some (i,S p) /\ BufferedOrigin.buffered child = false /\ entry j d child BufferedOrigin.ordinary.
Proof.
  intros A B w k child Entry Ready.
  exact (fast_by_with Run i D c how (checked_targets i c how) p u j q site b xs ys m F thread d Entry (or_introl Ready)).
Qed.

(** The tag match selects a fixed child. The child returns to the
    instruction after the call even when the parent entered by packet. *)
Definition FastRow_with i D c how := forall p u j q site b xs zs m F thread d,
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b zs m u k in
  PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first ->
  entry i D c how -> pushable files i p u -> i <> j -> unique_line files locate i (S p) ->
  limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b))) ->
  FastEvent.fast_ask_roots extra L w A B c how site b xs zs m p u F thread d q ->
  child_account files V L first extra j child BufferedOrigin.ordinary -> called j d child BufferedOrigin.ordinary ->
  SelectReturn.caller_pc (call_machine child) = k /\ locate k = Some (i,S p) /\ entry j d child BufferedOrigin.ordinary.

Theorem converted_at_with i D c K ro site ys words rc :
  targets i c (BufferedOrigin.packet ys (call_arguments c)) ->
  FixedActivation.admission (at_file V start) (files start) first ->
  PacketRoot.adapter c = true ->
  MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc ->
  FastRow_with i D c (BufferedOrigin.packet ys (call_arguments c)).
Proof.
  intros Targets Initial Test Miss p u j q out b xs zs m F thread d A B w k child Run Entry Room Ne Unique Floor Ask Account Reached.
  pose proof Entry as (_ & _ & _ & _ & _ & _ & Frame & _).
  pose proof (BufferedChildDirect.converted_access raw V providers start first i D c K ro site ys words rc Initial Test Miss Frame) as Access.
  destruct (fast_by_with Run i D c _ Targets p u j q out b xs zs m F thread d Entry (or_intror Access)
    Room Ne Unique Floor Ask Account Reached) as (Pc & Here & _ & Child).
  exact (conj Pc (conj Here Child)).
Qed.

Theorem converted_with i D c K ro site ys words rc :
  FixedActivation.admission (at_file V start) (files start) first ->
  PacketRoot.adapter c = true ->
  MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc ->
  FastRow_with i D c (BufferedOrigin.packet ys (call_arguments c)).
Proof. exact (converted_at_with i D c K ro site ys words rc (checked_targets i c _)). Qed.
End History.
Definition fast_by := @fast_by_with None.
Definition fast := @fast_with None Runtime.
Definition FastRow := @FastRow_with None.
Definition converted_at := @converted_at_with None.
Definition converted := @converted_with None.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.
From Backend Require Import Amd64Procedure.
From Backend Require Push HitCursor HitMachine Hit HitReturn JointReceipt ViewTransport SharedExit SelectFileExit ExitHistory.
Import ListNotations.
Variable ptr : JointInvariant.test count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := JointInvariant.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services.
Hypothesis Select : JointInvariant.select (extra:=extra) ptr raw locate units relocate V providers start first Linked Services.
Hypothesis Envs : LinkedRows.environments L.
Lemma push log i p u j q v rest D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  pushable files i p u -> unique_line files locate i (S p) ->
  JointInvariant.checked raw locate V providers i u -> Push.fast (extra:=extra) files locate relocate V L first inv i p u j q v rest D c how.
Proof.
  intros (Run & _ & _ & op & suf & args & h & At & Step) Parent Entry Room Unique Tag d child receive Event Account.
  destruct Event as [i D c how p u j q site b xs ys m F thread d A B w k C Route Ask].
  pose proof Ask as (_ & _ & _ & _ & _ & _ & (_ & _ & Label) & (t & _ & _ & Lower & Obj & Word) & _ & Addr & Conv &
    (_ & _ & _ & [Prov _] & Line & _) & _ & _ & Scalar).
  unfold A in Line. rewrite Line in At. injection At as <- <- <-.
  destruct (HitMachine.crossing files locate relocate i _ _ _ _ _ _ Step) as (_ & _ & Pushed & Ne & Where).
  assert (Both : compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result site)) /\
    limit u <= stack u + SelectReservation.reservation (Abi.fast_params (fn_params (callee b)))).
  { destruct Tag as (o & names & ret & args & tag & Agree & Complete & CheckTag & Sig & Value & Enough).
    rewrite Value in Word. subst t. rewrite Addr in Where.
    pose (s := mkCallSite (site_label site) ret (site_name site) args (site_rest site) (site_jump site)).
    destruct (Hit.sound files o V locate i L true names s tag _ j q Agree CheckTag (Complete _ _ Lower) Sig Obj Where Ne)
      as (b' & Tab' & _ & _ & _ & _ & OK).
    pose proof Ask as (_ & _ & _ & _ & Tab & _). change (table A (site_name site) = Some b') in Tab'.
    rewrite Tab in Tab'. injection Tab' as <-. split; [exact (HitCursor.compatible _ _ _ _ (Hit.returns _ _ OK) Scalar Conv)|].
    rewrite (proj1 (SelectIndirectWords.matching_layout _ _ (Hit.words _ _ OK))). exact Enough. }
  destruct Both as [Match Floor].
  change (v = call_machine C) in Pushed. subst v.
  assert (Reached : called j d C BufferedOrigin.ordinary).
  { exists (into i p u j q::log),((Suspend i (S p) D c (FastEvent.fast_receives_roots extra L A B w d F C k site xs m),how)::rest),q.
    split; [exact (execute files locate relocate start first log i p u _ _ _ h j q (Some (into i p u j q)) _ Run Line Step)|].
    split; [exact Label|]. eapply fast_call; [exact Parent|econstructor; [exact Route|exact Ask]|exact Account]. }
  destruct (fast i D c how p u j q site b xs ys m F thread d Entry (sender _ _ _ _ Entry) Room Ne Unique Floor Ask Account Reached) as (Pc & Here & Off & Child).
  left. split; [reflexivity|]. split.
  - split; [exact I|]. split; [exact Pc|]. exists []. split; [apply begin_at; exact Label|constructor].
  - split; [exact Child|]. split; [|exact (Select j d C _ q Child Label)].
    intros y Actual. change (SelectReturn.caller_pc (call_machine C) = k) in Pc. change (locate k = Some (i,S p)) in Here.
    rewrite Pc,Here. intro Full. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|intro; exact Actual].
    destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
    destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
    destruct Actual as (o & last & Exit). unfold SharedExit.at_label in Exit. cbn zeta in Exit.
    change (BufferedOrigin.buffered C = false) in Off.
    unfold BufferedOrigin.buffered in Off. apply Bool.orb_false_iff in Off as [Ad Buf].
    unfold BufferedOrigin.fixed_buffer in Exit. rewrite Buf,Ad,Pc in Exit. destruct Exit as (ls & [Result Clean] & Book).
    assert (Moved : SelectFileExit.cleanup_result (LinkedIR.E_link_roots extra L) (rebind w d) (env B) ls C (Returned k) y o last).
    { split; [exact Result|]. intros z Eq. destruct (Clean _ Eq) as (t0 & Delivery & Rest). exists t0.
      exact (conj (ViewTransport.transport V d j i _ _ _ _ _ _ _ Delivery) Rest). }
    destruct (HitReturn.through (extra:=extra) L w A B c how site b xs ys m p u F thread d q y o last ls m Envs Ask Match Loan
      (Within y Full) (ExitHistory.begin _ _ m) (Book k eq_refl) Moved) as (t0 & Given & Accepted & _).
    exists o,t0. now split.
Qed.
End Image.
