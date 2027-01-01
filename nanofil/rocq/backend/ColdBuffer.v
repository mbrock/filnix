(** A private function can call a helper or another file while the public
    adapter waits for its result. We keep the caller’s binding across every
    cut and use the public exit contract when control leaves the adapter. *)
From Backend Require JointFamilies JointInvariant JointPolicy FixedSender LinkedIR BufferedOrigin NextChoice DirectManifest
  LibraryOffer ImageLocalBindings JointItems ImageLibrary SelectRun Joint Rows SharedExit BufferEntry
  BufferedBase BufferedItems DirectGetter ImageRedirect PacketChoice LibraryMixed Redirect SelectFree
  BufferedTarget ImageLibraryLines BufferedSettle BufferedSilent BufferedWide BufferedPointer PacketShim.
From Stdlib Require Import List String Bool ZArith Relations.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews SelectDriver SelectRouting SelectFamilies.
From Backend Require Import Amd64ProcedureLoop.
Import ListNotations.
From Backend Require JointFamilies JointInvariant JointCallProof Joint BufferedOrigin DirectManifest
  NextChoice NativeEntry LibraryOffer DirectGrants BufferedRestart Rows BufferedBegin BufferedHandoff
  JointItems FixedActivation JointPolicy SharedExit LinkedIR ImagePolicy SelectScope BufferedBase
  PacketTransfer PushPlan.
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Import Asm Amd64File Amd64Compiled Amd64ProcedureLoop Amd64AuditCompiler Located Gimso
  SelectFamilies SelectRouting SelectImport.
From Backend Require ColdRows ColdRequest ColdChosen ColdSafety RemoteActual Frozen ImageEnvironment SendCut BufferedBridge.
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
Let dyn := JointFamilies.dyn arms.
Hypothesis Checks : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Supply : Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library plain marks start first.
Hypothesis Dynamic : ColdRows.buffered (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services dyn.
Hypothesis External : ColdRows.packet (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide plain marks start first T data hs storage frames gs Linked Services.

(** The adapter keeps its original packet even after a getter returns.
    A pending pointer store and a wide return each resume at their own cut. *)
Lemma restart : forall i D c how os, let A := files i in let w := active_world V i D in let md := program A in
  entry i D c how -> carries i how c -> BufferedOrigin.fixed_buffer c = true -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D how) ->
  exists rep, (forall l p u, cuts os md p = true -> BufferedBase.either w md os a how E (env A) m c c l p u ->
    exists next, lreachable (env A) (layout_of md) l next /\ rep c next p u) /\
  forall l p u, reaches m c p u -> rep c l p u -> run_by m (OutsideStep:=E) BufferEntry.owned
    (shared i D c) (env A) (layout_of md) (cuts os md) rep c false l p u.
Proof.
  intros i D c how os A w md Entry Held Fixed Built a m Eq Policy.
  pose proof Checks as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _ & _ & _ & FreeOp).
  pose proof (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks) as Free.
  destruct (External i D c how os Entry Fixed Built a m Eq Policy) as (Get & Release & Named).
  pose proof Entry as (Called & _ & [Source Target] & Honest & _ & _ & Frame & _).
  pose proof (Supply i D c how Called Frame Source) as (Provide & _ & Grants).
  pose proof (Dynamic i D c how os Entry Fixed (conj Source (proj2 (Target Fixed))) Built a m Eq Policy) as DynamicRow.
  destruct (Good i) as (Valid & [Plain Keep] & (out & Build & Code & Unique) & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  assert (Test : BufferedOrigin.buffered c = true).
  { unfold BufferedOrigin.fixed_buffer in Fixed. apply andb_true_iff in Fixed as [On _].
    unfold BufferedOrigin.buffered. now rewrite On,orb_true_r. }
  pose proof (linked_origins _ _ Honest) as Links.
  pose proof (BufferedSilent.silent how E w md os a (env A) m c Test Built) as Silent.
  assert (Same : shared i D c c = BufferedBase.result E w (env A) c).
  { unfold shared,ColdCrossing.shared,SharedExit.at_label_by,BufferedBase.result. cbv zeta. rewrite Fixed. reflexivity. }
  set (ready := PacketShim.post os md c (BufferedBase.state w md os a how E (env A) m c [])
    (exists x, In x (items md) /\ JointFamilies.ptr arms i os x = true) (BufferedSettle.at_cut E w md os a (env A) m c how)).
  pose proof (BufferedSettle.settle E w md os a (env A) m c how Silent) as Settle.
  exists ready. split.
  - intros l p u Cut State. destruct (Settle l p u Cut State) as (next & Path & At).
    exists next. split; [exact Path|now left].
  - intros l p u Prefix At. apply as_tree.
    eapply SelectRun.carry_path with (root:=l) (E:=E) (result:=BufferedBase.result E w (env A))
      (rep:=ready); [auto|auto|now rewrite Same| |apply rt_refl].
    apply as_tree. unfold ready in *. eapply PacketShim.again; [exact Built|exact Settle| | |exact Prefix|exact At].
    { intros x last j v Site State. split; [reflexivity|]. split; [now exists x|now left]. }
    clear l p u Prefix At. intros l p u Prefix
      (_ & Cut & [(x & Site & Active & inner & Now & Path & Bank)|(x & d & Site & inner & Now & Path & Bank)]).
    2: { apply PacketShim.lift. exact (BufferedPointer.pointer how E w md os a (env A) m c d Test Links x l p u inner Site Cut Prefix I Now Path Bank). }
    destruct (BufferedSettle.position w md os a (env A) m c how inner l p u Now) as [Start|Suffix].
    2: { apply PacketShim.lift. exact (BufferedWide.resume how E w md os a (env A) m c Test Links Built x l p u inner Site Cut Prefix Suffix Now Path Bank). }
    pose proof (Grants x (proj1 Site)) as Grant.
    destruct (JointItems.active_by raw units V providers locate relocate library provide marks (JointFamilies.dyn arms)
      (JointFamilies.local arms) Pass i os Built x (proj1 Site) Active) as [Hit|[Step|[[Ret Stay]|[Getter|[[Call Lines]|Other]]]]];
      [|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift|apply PacketShim.lift].
    + specialize (DynamicRow x l p u inner Site Cut Prefix Start Now Path Bank Hit).
      apply as_tree in DynamicRow. apply as_tree.
      eapply SelectRun.carry_path with (root:=l); [| | |exact DynamicRow|apply rt_refl]; [auto| |auto].
      intros last j v _ [Done|[On Rest]]; [now left|]. right. split; [exists x; exact (conj (proj1 Site) On)|exact Rest].
    + exact (BufferedItems.dispatch E w md os a (env A) m how c Honest Built Unique Test Valid Plain Keep
        x l p u inner Site Cut Prefix Start Now Path Bank Step).
    + exact (BufferedItems.exit E w md os a (env A) m how c Honest Built Unique Fixed
        x l p u inner Site Cut Prefix Start Now Path Bank (conj Ret (ImageLibraryLines.plain m _ Stay))).
    + exact (Get x l p u inner Site Cut Prefix Start Now Path Bank (conj Getter (conj Provide Held))).
    + pose proof (JointItems.family raw units V providers locate relocate library provide marks (JointFamilies.dyn arms)
        (JointFamilies.local arms) Pass i os Built) as All.
      apply (BufferedItems.call E w md os a (env A) m how c Honest Built Unique Test All x l p u inner Site Cut Prefix Start Now Path Bank).
      split; [exact Call|]. intros line InLine v. apply forallb_forall with (x:=line) in Lines; [|exact InLine].
      destruct line as [| |op suf args|]; try discriminate. unfold ImageLocalBindings.local_line in Lines.
      destruct (String.eqb_spec op "call") as [->|Diff]; [|now apply ordinary_here].
      destruct suf, args as [|arg tail]; try discriminate.
      destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
      destruct tail; [|discriminate]. destruct (label_pc _ _) as [q|] eqn:Label; [|discriminate].
      rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Lines. destruct Lines as [Range Strong].
      assert (No : ~ In (Dir (DWeak (LSym name))) (code A)).
      { intro Present. assert (Found : existsb (ImageLocalBindings.weak name) (code A) = true).
        { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Present|apply String.eqb_refl]. }
        discriminate (eq_trans (eq_sym Found) Strong). }
      unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name q v Linked
        (ImageLocalBindings.no_override files units i name No) (ImageLocalBindings.no_outside files locate units relocate i name No) Label Range).
    + apply (BufferedTarget.split_named (extra:=extra) raw locate units relocate V providers library marks i D c how os x _ (proj1 Site) Grant Other).
      * intros Empty Route Ok. destruct (Free i D c how x Route Grant) as [Away Support].
        exact (Release x l p u inner Site Cut Prefix Start Now Path Bank (conj Ok (conj Empty (conj Away (conj (FreeOp i) Support))))).
      * exact (Named x l p u inner Site Cut Prefix Start Now Path Bank).
Qed.

(** The public entry lends the packet stack to each helper. The private
    body inherits that loan when it takes its first step. *)
Theorem buffered i D c how p : DirectGrants.guarded_grants files V first locate relocate ->
  BufferedOrigin.fixed_buffer c = true -> entry i D c how -> carries i how c -> label_pc (code (files i)) (call_label c) = Some p ->
  ColdSafety.cursor (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs ptr actual Linked Services
    (shared i D c) i D c how p (call_machine c).
Proof.
  intros Grants Fixed Entry Held At. pose proof Checks as (Good & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  set (A := files i) in *. set (w := active_world V i D). set (m := mode i D how).
  pose proof Entry as (Called & _ & Source & Honest & Out & _ & Frame & _).
  destruct (FixedActivation.activation _ _ _ _ Source Fixed) as [Target Ready].
  pose proof Ready as (_ & site & xs & (Member & _) & _).
  pose proof (proj1 (proj2 (Supply i D c how Called Frame (proj1 Source)))) as Loans.
  pose proof (JointCallProof.helpers raw locate relocate V providers first i D c Grants Frame Member Loans) as Help.
  assert (Sites : sites_for_by (service_prefix m w c) (fun x => locate x = None) w (program A) (BufferedOrigin.lender c) (addr A)).
  { intros q l n u mem H Built Outside (Need & (log & Run & Depth) & Stay).
    pose proof (BufferedBridge.physical raw locate relocate V providers i c log i q u Run) as Trace.
    exact (Help q l n u mem H Built Outside (conj Need (conj (ex_intro _ log (conj Trace Depth)) Stay))). }
  destruct (Good i) as (Valid & [Plain Reads] & (os & Build & Code & Unique) & Env).
  rewrite Code in Unique. destruct (BufferedBridge.listing A os Code) as [a Eq].
  pose proof (JointItems.family raw units V providers locate relocate library provide marks dyn (JointFamilies.local arms) Pass i os Build) as Family.
  assert (Local : forall t, foreign files locate relocate i fast_line t = None -> stays m fast_line t).
  { intros t NoneHere. change (ImagePolicy.leaves files locate relocate i fast_line t = false).
    unfold ImagePolicy.leaves. now rewrite NoneHere. }
  unfold ColdSafety.cursor,JointPolicy.cursor.
  refine (BufferedHandoff.enter files locate relocate i w c how os (family_with true true) p m _ (Good i) Build Unique
    (eq_ind _ (fun test => test = true) Family _ (SelectScope.all_functions _ _)) Honest Target Ready Fixed At Local a Eq _).
  intros inner q K ro Private Anchor Packet Fast Reach.
  set (result := shared i D c).
  assert (Same : result c = BufferedBase.result E w (env A) c).
  { unfold result,shared,ColdCrossing.shared,SharedExit.at_label_by,BufferedBase.result. cbv zeta. rewrite Fixed. reflexivity. }
  destruct (BufferedBegin.begin_run E result w c how inner q A m os K ro Code Build Unique Family
    (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Honest Private
    (conj (proj1 Source) (proj2 (proj2 Source Fixed))) Fixed Packet Out Sites (ex_intro _ p At) Fast Same a Eq Anchor
    (restart i D c how os Entry Held Fixed Build)) as (cut & rep & fr & st & Again & First & Load & Run).
  split; [exact Reach|]. exists cut,rep,(mkLConfig (Located.placed fr st) [] (call_memory c) (-1)).
  split; [apply ColdRestart.again; exact Again|]. split; [|apply ColdRestart.forget; exact Run]. eexists. split; [|apply rt_refl].
  exists fr,st,(-1)%Z. split; [lia|]. split; [exact First|]. now split.
Qed.
End Image.
