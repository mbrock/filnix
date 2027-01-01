(** The fixed adapter takes a packet at its label and calls a private
    function. Its caller may later suspend that function at either kind
    of named call. Both suspensions retain the original packet binding. *)
From Backend Require JointFamilies JointInvariant JointCallProof Joint BufferedOrigin DirectManifest
  NextChoice NativeEntry LibraryOffer DirectGrants BufferedRestart Rows BufferedBegin BufferedHandoff
  JointItems FixedActivation JointPolicy SharedExit LinkedIR ImagePolicy SelectScope BufferedBase
  PacketTransfer PushPlan.
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import SelectTerms SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Import Asm Amd64File Amd64Compiled Amd64ProcedureLoop Amd64AuditCompiler Located Gimso
  SelectFamilies SelectRouting SelectImport.
Import ListNotations.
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
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let pointer := JointFamilies.ptr arms.
Let dyn := JointFamilies.dyn arms.
Let restart := BufferedRestart.restart (extra:=extra) (arms:=arms) raw locate units relocate V providers start first.
Let old := PushPlan.actual (extra:=extra) raw V providers.
Definition children := forall i D c how,
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  BufferedOrigin.fixed_buffer c = true ->
  JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers start first i D c how /\
  JointFamilies.PacketRow (extra:=extra) raw locate units relocate V providers start first i D c how.
Definition bridge := (forall i, built (files i)) ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn (JointFamilies.local arms) = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  (forall linked services, restart linked services old) -> children ->
  JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first.

Lemma listing A os : code A = output_lines os ->
  exists a, A = File (program A) (output_lines os) (rt A) a (env A) (table A).
Proof. destruct A. cbn. intros ->. eexists. reflexivity. Qed.

(** A helper borrows the packet's stack, even if the private function
    has stack arguments. Replaying the same machine steps shows that
    the helper sees the public entry label and the original machine. *)
Lemma physical i c log j p u : FunctionImage.reaches files locate relocate i c log j p u ->
  FunctionImage.reaches files locate relocate i (BufferedOrigin.lender c) log j p u.
Proof.
  unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered c); [|easy].
  intro Run. induction Run; try (econstructor; eassumption).
  exact (begin_at files locate relocate i (PacketTransfer.physical c) p H).
Qed.

Theorem select linked services evidence i D c how p :
  (forall i, built (files i)) ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn (JointFamilies.local arms) = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  restart linked services evidence -> BufferedOrigin.fixed_buffer c = true ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  label_pc (code (files i)) (call_label c) = Some p ->
  JointInvariant.cur_by (extra:=extra) pointer raw locate units relocate V providers start first linked services evidence
    (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c how p (call_machine c).
Proof.
  intros Good Pass Grants Supply Restart Fixed Entry At.
  set (A := files i) in *. set (w := active_world V i D).
  set (m := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D) linked (services i)).
  set (E := LinkedIR.E_link_roots extra L).
  pose proof Entry as (Called & _ & Source & Honest & Out & _ & Frame & _).
  destruct (FixedActivation.activation _ _ _ _ Source Fixed) as [Target Ready].
  pose proof Ready as (_ & site & xs & (Member & _) & _).
  pose proof (proj1 (proj2 (Supply i D c how Called Frame (proj1 Source)))) as Loans.
  pose proof (JointCallProof.helpers raw locate relocate V providers first i D c Grants Frame Member Loans) as Help.
  assert (Sites : sites_for_by (service_prefix m w c) (fun x => locate x = None) w (program A) (BufferedOrigin.lender c) (addr A)).
  { intros q l n u mem H Built Outside (Need & (log & Run & Depth) & Stay).
    pose proof (physical i c log i q u Run) as Trace.
    exact (Help q l n u mem H Built Outside (conj Need (conj (ex_intro _ log (conj Trace Depth)) Stay))). }
  destruct (Good i) as (Valid & [Plain Reads] & (os & Build & Code & Unique) & Env).
  rewrite Code in Unique. destruct (listing A os Code) as [a Eq].
  pose proof (JointItems.family raw units V providers locate relocate library provide marks dyn (JointFamilies.local arms) Pass i os Build) as Checks.
  assert (Local : forall t, foreign files locate relocate i fast_line t = None -> stays m fast_line t).
  { intros t NoneHere. change (ImagePolicy.leaves files locate relocate i fast_line t = false).
    unfold ImagePolicy.leaves. now rewrite NoneHere. }
  unfold JointInvariant.cur_by,JointPolicy.cursor.
  refine (BufferedHandoff.enter files locate relocate i w c how os (family_with true true) p m _ (Good i) Build Unique
    (eq_ind _ (fun test => test = true) Checks _ (SelectScope.all_functions _ _)) Honest Target Ready Fixed At Local a Eq _).
  intros inner q K ro Private Anchor Packet Fast Reach.
  set (result := SharedExit.at_label (extra:=extra) raw V providers i D c).
  assert (Same : result c = BufferedBase.result E w (env A) c).
  { unfold result,SharedExit.at_label,BufferedBase.result. cbv zeta. rewrite Fixed. reflexivity. }
  destruct (BufferedBegin.begin_run E result w c how inner q A m os K ro Code Build Unique Checks
    (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))) Honest Private
    (conj (proj1 Source) (proj2 (proj2 Source Fixed))) Fixed Packet Out Sites (ex_intro _ p At) Fast Same a Eq Anchor
    (Restart i D c how os Entry Fixed Build)) as (cut & rep & fr & st & Again & First & Load & Run).
  split; [exact Reach|]. exists cut,rep,(mkLConfig (Located.placed fr st) [] (call_memory c) (-1)).
  split; [exact Again|]. split; [|exact Run]. eexists. split; [|apply rt_refl].
  exists fr,st,(-1)%Z. split; [lia|]. split; [exact First|]. now split.
Qed.

Theorem cursor : bridge.
Proof.
  intros Good Pass Grants Supply Restart Children i D c how Called Fixed. split; [|exact (Children i D c how Called Fixed)].
  intros linked services p. exact (select linked services old i D c how p Good Pass Grants Supply (Restart linked services) Fixed).
Qed.

(** We assemble the cursor before building the gates. The image supplies
    the free operation and the route checker supplies its two links. *)
Lemma inputs : (forall i, built (files i)) ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn (JointFamilies.local arms) = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  (forall i, ge_free (env (files i)) = Memory.free_res) ->
  (forall linked services, Rows.buffered (extra:=extra) pointer raw locate units relocate V providers start first linked services dyn) ->
  (forall linked services, BufferedRestart.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services old) ->
  children -> JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first.
Proof.
  intros Good Pass Grants Supply Free Dynamic External Children.
  apply (cursor Good Pass Grants Supply); [|exact Children].
  intros linked services. exact (BufferedRestart.assemble (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first linked services old Good Pass Supply Free
    (JointCallProof.free (extra:=extra) raw locate units relocate V providers library marks)
    (Dynamic linked services) (External linked services)).
Qed.
End Image.
