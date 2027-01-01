(** A variadic function can call another file while its [[fast-generic-convention|adapter]]
    waits for the result. The file check identifies the instruction
    family and the entry account supplies the runtime grant for that site. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require AdapterEntry Joint JointFamilies JointInvariant LinkedIR BufferedOrigin PacketRoot NextChoice DirectManifest LibraryOffer
  RootKind RootCut SelectInv OpenLocated Ledger ProviderDelivery BufferEntry ImageLocalBindings DirectGetter Dispatch ImageLibraryLines
  ImageRedirect SelectFree PacketChoice LibraryMixed Redirect.
From Backend Require AdapterCases JointItems BufferedTarget Rows PacketShim JointPolicy SendCut PushPlan.
Import ListNotations.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended SelectRouting OpenLocated
  Amd64Compiled Amd64AuditCompiler SelectDriver.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint PacketRoot RootProvider JointFamilies JointInvariant
  JointPolicy ProviderCursor PacketDriver LinkedIR ImageOrigin ImagePolicy RootKind RootPaths RootPosition ProviderDelivery
  LibraryOffer SelectFastCall Ownership.
From Backend Require AdapterRows AdapterStart SendCut PushPlan DirectGrants.
From Backend Require ColdRows ColdRequest ColdChosen ColdSafety SharedExit RemoteActual Frozen ImageEnvironment
  JointCallProof AdapterSplit StackWindow.
From Backend Require ColdLinked ColdCrossing ColdRestart.
From Backend Require ColdEntryHistory.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let E := ColdLinked.framed extra L.
Let shared := ColdCrossing.shared (extra:=extra) raw V providers.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let carries := ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs storage frames gs.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Let cursor i D c := ColdSafety.cursor (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr actual Linked Services (shared i D c) i D c.
Let checks := SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Let supply := Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library plain marks start first.
Hypothesis Checked : checks.
Hypothesis Supplied : supply.
Hypothesis Calls : ColdRows.adapter (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services (JointFamilies.dyn arms).
Hypothesis Cases : ColdRows.cases (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first T data hs storage frames gs Linked Services.
Section Rows.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let sites := RootKind.support w md os a m.
Let rep := AdapterCases.either E w md os a ge m c.
Let run := run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) (cuts os md).
Let post := PacketShim.post os md c (AdapterCases.state E w md os a ge m c []).
(** The driver finishes return moves separately. Each instruction
    family therefore starts at the beginning of an emitted item. *)
Definition row_effect effect after (P:plan_item -> Prop) := forall x l p u inner,
  site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  RootCut.current w md os a ge true sites [] c inner l p u ->
  OpenLocated.open_reached effect md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> P x ->
  run_by m (OutsideStep:=effect) BufferEntry.owned (ProviderDelivery.result effect w ge) ge (layout_of md) (cuts os md) (after x) c false l p u.
Definition row_by := row_effect E.
(** The call's entry account supplies the loans for getters and named
    calls. The free rule turns its grant into the runtime links needed
    to release an object. *)
Lemma normal : checks -> supply -> row_by (fun x => post (JointFamilies.ptr arms i os x = true) rep)
  (fun x => JointFamilies.dyn arms i os x = true) -> JointFamilies.Free (extra:=extra) raw locate units relocate V providers library marks ->
  entry i D c BufferedOrigin.ordinary -> carries i BufferedOrigin.ordinary c -> force_pieces (module_code_allocated md) = Some os -> ColdRows.branches (extra:=extra) raw locate units relocate V providers library provide plain marks T data hs storage frames gs i D c os a m ->
  forall l p u, reaches m c p u -> AdapterCases.at_cut E w md os a ge m c c l p u ->
    run (post (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) rep) c false l p u.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & _ & _ & FreeOp) Supply Dynamic Free
    (Called & _ & Source & _ & _ & _ & Frame & _) Held Built
    (Pending & Resume & _ & Plain & Return & Get & Call & Release & Named) l p u Prefix
    (_ & Cut & [(x & Site & Empty & inner & Now & Path & Bank)|(x & d & Site & inner & Now & Path & Bank)]).
  2: { apply PacketShim.lift. exact (Pending d x l p u inner Site Cut Prefix I Now Path Bank). }
  destruct (AdapterCases.position w md os a ge m c inner l p u Now) as [Start|Suffix];
    [|apply PacketShim.lift; exact (Resume x l p u inner Site Cut Prefix Suffix Now Path Bank)].
  destruct (Supply i D c _ Called Frame (proj1 Source)) as (Provide & _ & Grants).
  pose proof (Grants x (proj1 Site)) as Grant.
  destruct (JointItems.active_by raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Pass i os Built x (proj1 Site) Empty)
    as [Hit|[Step|[[Ret Stay]|[Getter|[Local|Other]]]]];
    [|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift].
  - eapply settle_by; [|exact (Dynamic x l p u inner Site Cut Prefix Start Now Path Bank Hit)].
    intros last j v _ [Done|[On Rest]].
    + exists last. split; [apply Relations.Relation_Operators.rt_refl|now left].
    + exists last. split; [apply Relations.Relation_Operators.rt_refl|]. right. split; [exists x; exact (conj (proj1 Site) On)|exact Rest].
  - exact (Plain x l p u inner Site Cut Prefix Start Now Path Bank Step).
  - exact (Return x l p u inner Site Cut Prefix Start Now Path Bank (conj Ret (ImageLibraryLines.plain m _ Stay))).
  - exact (Get x l p u inner Site Cut Prefix Start Now Path Bank (conj Getter (conj Provide Held))).
  - exact (Call x l p u inner Site Cut Prefix Start Now Path Bank Local).
  - apply (BufferedTarget.split_named (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary os x _ (proj1 Site) Grant Other).
    + intros NoneLeft Route Ok. destruct (Free i D c _ x Route Grant) as [Away Links].
      exact (Release x l p u inner Site Cut Prefix Start Now Path Bank (conj Ok (conj NoneLeft (conj Away (conj (FreeOp i) Links))))).
    + exact (Named x l p u inner Site Cut Prefix Start Now Path Bank).
Qed.
End Rows.
(** The body proof must accept the state that the prologue constructs.
    Whenever the machine reaches another cut in that state relation,
    the proof must supply the next segment of execution. *)
Lemma restart : forall i D c (test:PacketRoot.adapter c = true) os,
  let A := files i in let w := active_world V i D in let md := program A in
  entry i D c BufferedOrigin.ordinary -> carries i BufferedOrigin.ordinary c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
  let sites := RootKind.support w md os a m in
  exists rep, (forall l p u, RootPaths.executing l -> RootPosition.body E w md os a (env A) c test true sites [] c l p u ->
    exists next, Located.lreachable (env A) (layout_of md) l next /\ rep c next p u) /\
  forall l p u, reaches m c p u -> rep c l p u -> run_by m (OutsideStep:=E) BufferEntry.owned
    (ProviderDelivery.result E w (env A)) (env A) (layout_of md) (cuts os md) rep c false l p u.
Proof.
  intros i D c test os A w md Entry Held Built a m Eq Policy sites.
  pose proof (Cases i D c test os Entry Built a m Eq Policy) as Rows.
  pose proof (proj1 (proj2 (proj2 Rows))) as Silent.
  exists (PacketShim.post os md c (AdapterCases.state E w md os a (env A) m c [])
    (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) (AdapterCases.at_cut E w md os a (env A) m c)). split.
  - intros l p u Exec Body. destruct (AdapterCases.include E w md os a (env A) m c test Silent l p u Exec Body) as (next & Path & Ready).
    exists next. split; [exact Path|now left].
  - eapply PacketShim.again; [exact Built|exact (AdapterCases.settle E w md os a (env A) m c Silent)| |].
    + intros x l p u Site State. split; [reflexivity|]. split; [now exists x|now left].
    + exact (normal i D c os a m Checked Supplied (Calls i D c test os Entry Built a m Eq Policy) (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks) Entry Held Built Rows).
Qed.
Section Entry.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let route := mode i D BufferedOrigin.ordinary.
(** The helper borrows no incoming stack slots. Erasing the arguments
    preserves the entry label and the machine that reaches the helper. *)
Lemma loans (test : PacketRoot.adapter c = true) :
  ImagePolicy.selected_sites files locate relocate w i (BufferedOrigin.lender c) ->
  sites_for_by (fun p u => SelectRouting.needs (code:=code A) w p /\ reaches route c p u /\
    forall line, nth_error (code A) p = Some line -> stays route line u)
    (fun x => locate x = None) w (program A) (ImageOrigin.lender c) (addr A).
Proof.
  unfold BufferedOrigin.lender,BufferedOrigin.buffered. rewrite test. cbn [orb].
  fold (PacketTransfer.physical c). replace (PacketTransfer.physical c) with (ImageOrigin.lender c)
    by (unfold ImageOrigin.lender; now rewrite test).
  intros Sites p l n u m H Built Out (Need & (log & Run & Depth) & Stay).
  exact (Sites p l n u m H Built Out (conj Need (conj (ex_intro _ log
    (conj (reach_lender files locate relocate i c log i p u Run) Depth)) Stay))).
Qed.

(** The adapter can stop before it calls the body. On the other path,
    the first body state supplies the initial [[frame]] for the IR run. *)
Lemma handoff p (test : PacketRoot.adapter c = true) :
  RootProvider.selected E w (program A) (rt A) (env A) c test p (code A) (addr A) route ->
  cursor i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intro Selected. destruct (RootProvider.handoff _ _ _ _ _ _ _ _ _ _ _ Selected) as (cut & rep & Restart & Begin).
  refine (JointPolicy.enter (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary
    (policy i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => shared i D c)
    (JointInvariant.initial raw V providers i c) cut rep p (call_machine c) _ _);
    unfold cursor,ColdSafety.cursor,shared,ColdCrossing.shared,SharedExit.at_label_by,BufferedOrigin.fixed_buffer; rewrite test,Bool.andb_false_r; [apply ColdRestart.again; exact Restart|].
  clear Selected. revert Begin. generalize (call_machine c). revert p. fix IH 3. intros p u H.
  destruct H as [p u [Reach [l [Actual Tree]]]|p u op suf args x Here Stay Access Step].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists l. split; [|apply ColdRestart.forget; exact Tree].
    destruct (ColdRestart.project extra L _ _ c l Actual) as (fuel & init & s & Neg & (fr & st & Frame & Load & _ & Eq) & Path).
    exists s. split; [|exact Path]. exists fr,st,fuel. split; [exact Neg|]. split; [exact Frame|]. now split.
  - eapply ProviderCursor.local; [exact Here|exact Stay|exact Access|].
    intro h. destruct (Step h) as [(q & v & Go & More)|Stop]; [|now right].
    left. exists q,v. split; [exact Go|exact (IH q v More)].
Qed.
End Entry.

(** The prologue may stop before reaching the body. On the other path,
    its first body state establishes the initial cut. *)
Theorem adapter : DirectGrants.guarded_grants files V first locate relocate ->
  forall i D c p, entry i D c BufferedOrigin.ordinary -> carries i BufferedOrigin.ordinary c -> PacketRoot.adapter c = true ->
  label_pc (code (files i)) (call_label c) = Some p ->
  cursor i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intros Grants i D c p Entry Held Test At.
  pose proof Checked as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  pose proof (JointCallProof.helpers raw locate relocate V providers first) as Helpers.
  pose proof Entry as (Called & _ & Source & Honest & Out & _ & Frame & Space & _ & Link & _).
  pose proof (proj1 (proj2 (Supplied i D c _ Called Frame (proj1 Source)))) as Loans.
  destruct Source as [Source _]. unfold BufferedOrigin.source,BufferedOrigin.fixed_buffer in Source.
  rewrite Test,Bool.andb_false_r in Source.
  apply (proj1 (StackWindow.physical_space (active_world V i D) c ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Test,Bool.andb_false_r))) in Space.
  pose proof (Helpers i D c Grants Frame (proj1 (PacketRoot.Generic.initial_call _ _ _ Source)) Loans) as Help.
  pose proof (loans i D c Test Help) as Sites.
  destruct (Good i) as (Valid & [Plain Reads] & (os & Build & Code & Unique) & Env).
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as Check.
  unfold Joint.file_check_with in Check. apply andb_true_iff in Check as [_ Check]. fold owner files in Check,Build.
  rewrite Build in Check. apply andb_true_iff in Check as [_ Rows].
  destruct (AdapterRows.find_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Source) as (x & X & Fn & Act & Ok).
  apply (handoff i D c p Test).
  refine (AdapterEntry.listing E (files i) _ c Test p os _ _ Code Out Sites Sites _).
  intros a m Eq Policy Outside Site Support. fold owner files in Code,Unique,Link. rewrite Code in At,Unique.
  specialize (Link Test). rewrite Eq in Link.
  assert (Local : forall u target, line_at a (word_at u (get_reg Amd64Word.S64 RSI u)) = Some target -> stays m SelectFastCall.indirect_line u).
  { intros u target Hit. unfold stays. rewrite Policy. apply (AdapterRows.local_body files locate relocate i u target).
    rewrite Eq. exact Hit. }
  destruct (AdapterRows.prepared raw V providers i os _ _ _ a m _ c _ _ p x Code eq_refl Source Space Support Honest
    (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Build Unique At Outside Site X Fn Act Ok Link Local)
    as (b & bs & im & ws & res & address & Ready).
  destruct (restart i D c Test os Entry Held Build a m Eq Policy) as (rep & Include & Again).
  exact (RootProvider.select E _ _ _ _ c Test p os a m true _ x b bs im ws res address _ rep Ready Include Again).
Qed.
End Image.
