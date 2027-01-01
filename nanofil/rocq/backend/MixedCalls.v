(** A function may call a variadic neighbour by name and also call
    through a pointer. A fast pointer call can return before the caller
    saves the result's [[lower]]. A named call must finish that work
    before it reaches the next instruction. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require PointerRuntime.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64File SelectTerms SelectCrossEdge FunctionImage ImageViews SelectDriver.
From Backend Require Joint JointFamilies Indirect LocalRule LocalRows LocalSafety Rows
  LibraryOffer Sites SiteMarks MarkRoute BufferedComplete.
From Backend Require PacketPointerRows PacketPointerSegment PacketLocalJoin PointerLocal PacketFixed
  SendCut PushPlan RemoteConsumer RemoteSelect AdapterSplit AdapterEntry JointInvariant JointCallProof
  BufferedOrigin DirectManifest NextChoice DirectGrants SharedExit PacketRoot PointerBinding RemoteJoint.
From Backend Require Fixed JointFixed GetterVisit FixedExternal JointSend JointReceipt JointPacketReceipt LiveReturn.
Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable pointer : JointFamilies.test count.
Variable abort : Indirect.decoder.
Let local := LocalRule.arm raw units relocate V providers.
Definition arms := JointFamilies.Tests count local pointer abort.
Let both := JointFamilies.dyn arms.
Hypothesis Need : Indirect.requires_roots raw locate V providers extra marks abort pointer.

(** The pointer test may accept fewer calls than the inventory permits.
    We need its inventory only when the test accepts a call. *)
Lemma inventory i os x : pointer i os x = true ->
  exists T, Sites.full raw V providers locate marks T i os x = true.
Proof.
  intro Hit. destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x Hit)))) as (T & _ & _ & _ & _ & Check).
  exists T. exact (proj1 (Check i os x Hit)).
Qed.

(** The pending alternative in [Rows.fixed] requires the pointer test
    on the very same item. The result type alone cannot enable it. *)
Lemma separate i os x : local i os x = true -> pointer i os x = false.
Proof.
  intro Named. destruct (pointer i os x) eqn:Hit; [|reflexivity].
  destruct (inventory i os x Hit) as [T Test].
  rewrite (LocalRule.separate raw units relocate V providers i os x locate marks T Named) in Test. discriminate.
Qed.

Hypothesis Gates : LocalRule.Gates_by raw locate units relocate V providers marks library provide both.
Lemma conditions : JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide marks.
Proof.
  destruct Gates as [Good Checked]. split.
  - split; [exact Checked|]. intros i os n d args a idx p f pl rc ord eb off Act Miss.
    unfold JointFamilies.dyn. apply orb_false_iff. split; [eapply LocalRule.missing; eassumption|].
    change (pointer i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = false).
    destruct (pointer _ _ _) eqn:Hit; [|reflexivity].
    destruct (inventory _ _ _ Hit) as [T Test].
    pose proof (SiteMarks.named raw locate V providers marks T abort i os n d args a idx p f pl rc ord eb off Act Miss) as No.
    cbn [JointFamilies.dyn JointFamilies.local JointFamilies.ptr Joint.disabled orb] in No. congruence.
  - split; [exact (LocalRule.raw_call raw units relocate V providers)|].
    split; [|exact (conj separate Need)]. apply MarkRoute.combine.
    + exact (LocalRule.routed raw units relocate V providers marks Good).
    + intros i os n op a idx p f pl rc ord eb off k Act Hit Own Absent.
      destruct (inventory _ _ _ Hit) as [T Test].
      exact (SiteMarks.routed raw locate V providers marks T _ _ _ Test _ _ Own Absent).
Qed.

Variable start : id.
Variable first : function_call.
Hypothesis Words : LocalSafety.words raw units relocate V providers.

(** The local call never leaves its file. Its proof uses only the
    destination part of the policy, so it can share either return
    convention with the pointer call. *)
Theorem packets_by (Local : LocalRule.Gates_by raw locate units relocate V providers marks library provide both) linked services evidence :
  Rows.adapter_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence pointer /\
  Rows.buffered_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence pointer ->
  Rows.adapter_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence both /\
  Rows.buffered_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence both.
Proof.
  intros [PA PB]. split.
  - pose proof (LocalRows.adapter_by (extra:=extra) raw locate units relocate V providers marks library provide start first linked services
      pointer both Local Words evidence) as A.
    intros i D c Test os U md ge w Entry Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply A|eapply PA]; eassumption.
  - pose proof (LocalRows.buffered_by (extra:=extra) raw locate units relocate V providers marks library provide start first linked services
      pointer both Local Words evidence) as B.
    intros i D c how os U Entry Test Ready Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply B|eapply PB]; eassumption.
Qed.

Lemma fixed_by (Local : LocalRule.Gates_by raw locate units relocate V providers marks library provide both) linked services evidence :
  Rows.fixed_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence pointer ->
  Rows.fixed_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence both.
Proof.
  intro PF. pose proof (LocalRows.fixed_by (extra:=extra) raw locate units relocate V providers marks library provide start first linked services
    pointer both Local Words evidence) as F.
  intros i D c os U md ge w Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit.
  apply orb_true_iff in Hit as [Hit|Hit]; [eapply F|eapply PF]; eassumption.
Qed.

(** The pointer proof supplies only the calls its own test accepts.
    All three caller entries use that test for the return cursor, even
    when the instruction dispatcher also accepts named calls. *)
Theorem handlers linked services :
  Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services pointer ->
  Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services both.
Proof.
  intros [PF Packets]. split.
  - exact (fixed_by Gates linked services (PushPlan.actual (extra:=extra) raw V providers) PF).
  - exact (packets_by Gates linked services (PushPlan.actual (extra:=extra) raw V providers) Packets).
Qed.

(** The image proof needs the call rules before it can construct the
    return cursor. The buffered case supplies the last step once the
    loader and the runtime have met their other obligations. *)
Theorem combine :
  (forall linked services, Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services pointer) ->
  JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide marks /\
  (forall linked services, Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services both) /\
  (JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
   JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first).
Proof.
  intro Pointer. pose proof (fun linked services => handlers linked services (Pointer linked services)) as All.
  split; [exact conditions|]. split; [exact All|]. intro Early.
  exact (BufferedComplete.fixed (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Early
    (fun linked services => proj2 (proj2 (All linked services)))).
Qed.

Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Variable shared : Z -> option string.
Hypothesis Named : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Checks : PacketFixed.checks (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first.
Hypothesis Runtime : forall i os x, pointer i os x = true -> PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Current : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x)
  (PacketPointerRows.grant (extra:=extra) (arms:=arms) raw locate V providers shared i).
Variable linked : image_linked files locate units relocate.
Variable services : direct_services files locate V.

(** Each pointer call supplies its own target and service evidence.
    The named calls use the same policy when they resume. *)
Theorem packets :
  Rows.adapter_by (extra:=extra) pointer raw locate units relocate V providers start first linked services portable both /\
  Rows.buffered_by (extra:=extra) pointer raw locate units relocate V providers start first linked services portable both.
Proof.
  pose proof Named as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  exact (packets_by (conj Good Pass) linked services portable
    (PacketPointerRows.packets (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      shared Named Checks Runtime Current linked services)).
Qed.

Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let cursor i D c := JointInvariant.cur_by (extra:=extra) pointer raw locate units relocate V providers start first linked services
  portable (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c.

Lemma getters i D : JointSend.getters (extra:=extra) (arms:=arms) raw units V providers locate relocate i D start first linked services portable.
Proof.
  intros c pc n u accept. apply (RemoteConsumer.unchanged (extra:=extra) raw locate units relocate V providers start first arms i D BufferedOrigin.ordinary c pc).
  discriminate.
Qed.

(** A named call enters its provider with ordinary arguments even
    when the caller uses a packet. Its receipt restores the caller's
    own frame at the continuation selected by the instruction. *)
Lemma external (Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first) :
  Fixed.external_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first linked services portable.
Proof.
  pose proof Named as (Good & _ & _ & Targets & _ & _ & _ & Calls & _).
  refine (FixedExternal.external_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services
    (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks)
    (JointReceipt.direct (extra:=extra) raw locate units relocate V providers start first)
    (JointPacketReceipt.packet (extra:=extra) raw locate units relocate V providers library provide marks start first Good Calls)
    (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first) _
    (JointCallProof.redirect (extra:=extra) raw locate units relocate V providers library marks) portable Named Supply _ getters).
  - intros i D c l site xs o t. exact (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o t Targets).
  - intros frame prev j d child t Reply. exact (Reply (fun _ => eq_refl)).
Qed.

(** An ordinary entry uses the physical argument slots. The body can
    suspend at a pointer call without changing the caller's exit or
    assuming that every other call uses an ordinary binding. *)
Theorem direct
    (Grants : DirectGrants.guarded_grants files V first locate relocate)
    (Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first)
    (Pointer : Rows.fixed_by (extra:=extra) pointer raw locate units relocate V providers start first linked services portable pointer)
    i D c p : BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  entry i D c BufferedOrigin.ordinary -> label_pc (code (files i)) (call_label c) = Some p ->
  cursor i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intros Plain Fast Entry At. pose proof Entry as (_ & _ & [Ready _] & _).
  unfold BufferedOrigin.source in Ready. rewrite Plain,Fast in Ready.
  pose proof Named as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  refine (JointFixed.start_by (extra:=extra) (pointer:=pointer) raw locate units relocate V providers start first linked services i D c portable p
    _ (Good i) Grants (JointCallProof.helpers raw locate relocate V providers first) Entry Ready At).
  refine (Fixed.fixed_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services portable
    Named Supply (fixed_by (conj Good Pass) linked services portable Pointer)
    (GetterVisit.offer (extra:=extra) raw locate units relocate V providers start first) getters (external Supply)).
Qed.

(** The two packet entries share the dynamic rows. Only the variadic
    adapter needs a separate proof for the other body instructions. *)
Theorem select
    (Grants : DirectGrants.guarded_grants files V first locate relocate)
    (Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first) :
  (forall i D c how p, BufferedOrigin.fixed_buffer c = true -> entry i D c how ->
    label_pc (code (files i)) (call_label c) = Some p -> cursor i D c how p (call_machine c)) /\
  (JointFamilies.Helpers raw locate relocate V providers first ->
    AdapterSplit.cases_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services portable ->
    forall i D c p, entry i D c BufferedOrigin.ordinary -> PacketRoot.adapter c = true ->
    label_pc (code (files i)) (call_label c) = Some p -> cursor i D c BufferedOrigin.ordinary p (call_machine c)).
Proof.
  destruct packets as [Adapter Buffered]. split.
  - exact (RemoteSelect.select (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      linked services Named Grants Supply Buffered).
  - intros Helpers Cases. exact (AdapterEntry.adapter_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks
      start first linked services portable Named Grants Supply Helpers
      (AdapterSplit.restart_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
        linked services portable Named Supply Adapter (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks) Cases)).
Qed.

(** The history tells us whether this particular call has an ordinary
    binding. A converted variadic packet still needs its own return
    proof. A direct entry needs a separate rule for its fixed frame. *)
Theorem standard
    (Grants : DirectGrants.guarded_grants files V first locate relocate)
    (Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first)
    (Helpers : JointFamilies.Helpers raw locate relocate V providers first)
    (Cases : AdapterSplit.cases_by (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services portable)
    (Direct : forall i D c p, BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
      entry i D c BufferedOrigin.ordinary -> label_pc (code (files i)) (call_label c) = Some p ->
      cursor i D c BufferedOrigin.ordinary p (call_machine c))
    rest i D c how p : PointerBinding.valid c how -> entry i D c how ->
  JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how ->
  label_pc (code (files i)) (call_label c) = Some p ->
  RemoteJoint.body (extra:=extra) pointer raw locate units relocate V providers start first linked services
    (SharedExit.at_label (extra:=extra) raw V providers) rest i D c how p (call_machine c).
Proof.
  intros Valid Entry Finish At.
  refine (RemoteConsumer.standard (extra:=extra) raw locate units relocate V providers start first linked services arms
    rest i D c how p (call_machine c) Valid Entry Finish _).
  destruct (select Grants Supply) as [Buffered Adapter].
  destruct (BufferedOrigin.fixed_buffer c) eqn:B; [exact (Buffered i D c how p B Entry At)|].
  specialize (Valid B). subst how. destruct (PacketRoot.adapter c) eqn:A.
  - exact (Adapter Helpers Cases i D c p Entry A At).
  - exact (Direct i D c p B A Entry At).
Qed.
End Image.
