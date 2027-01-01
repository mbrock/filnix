(** A table [[getter]] that the ordinary provider refused must use the checked table route. The caller keeps the path to the exact frame whose roots the getter borrows. *)
From Backend Require ColdChosen.
From Stdlib Require Import Bool List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeHeap Located Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ColdPolicy ColdAlternative ColdCarry ColdDispatch ColdJoint ColdLocks ColdGetter ColdLinked
  ColdExclusive ColdProvider DirectManifest DirectGetter DirectProvider DirectGrants NextChoice
  JointPolicy JointInvariant JointAudit ImagePolicy LinkedStack NativeEntry BufferedOrigin Push BufferEntry ImageHistory
  SelectCold SelectRetained SelectGetterRoots SelectHelper SelectRun Ownership Frozen FrozenCold ImageEnvironment
  ImageExtended Spine StackWindow ColdRequest PushPlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Policy.
Context {count : nat} {extra : list Values.ptr}.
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
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let check := ColdGetter.check files locate relocate V T data hs s frames gs.
Let provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Let line n := ins0 "call" [plt (DirectProvider.sym_of n)].
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Variable pointer : JointInvariant.test count.
Variable evidence : @suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Let policy := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D pointer evidence.
Let saved := ColdPolicy.saved (extra:=extra) raw locate relocate V providers T data hs s frames gs i.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D.

(** Only a reached table call can demand history. The saved predicate
    asks for the entry bytes and exclusive range only on a cache miss. *)
Definition history how c := entry c how -> forall n j q g a its p u,
  DirectGetter.provided files locate relocate V i n = false -> provide i n = true ->
  check i n = Some (j,q,g,a,its) -> nth_error (code A) p = Some (line n) ->
  foreign files locate relocate i (line n) u = Some (j,q) ->
  ImagePolicy.prefix files locate relocate i c p u -> saved how c n j q u.

Theorem send how c p u n l K ro arr :
  history how c -> entry c how -> ImagePolicy.prefix files locate relocate i c p u ->
  environment_of (program A) (rt A) (env A) -> honest w (rt A) ->
  DirectGetter.provided files locate relocate V i n = false -> provide i n = true ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  label_pc (code A) (getter_symbol (name_text n)) = None ->
  nth_error (code A) p = Some (line n) -> (S p < List.length (code A))%nat ->
  ImagePolicy.leaves files locate relocate i (line n) u = true ->
  ColdCarry.path extra raw V providers i how c l ->
  room c u -> SelectRetained.retained_on w (program A) c l u K ro arr -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall z, ~ (limit (call_machine c) - stack_slack <= z < stack u) -> bytes t z = bytes u z) ->
    SelectCold.intact w (BufferedOrigin.lender c) u t) ->
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how policy c p (line n) u
    (SelectGetterRoots.getter_return w (program A) (env A) (BufferedOrigin.lender c) n u l K ro).
Proof.
  intros History Entry Prefix Env Honest Old New Kind Missing At Size Leaves Path Room State Roots Keep.
  unfold ImagePolicy.leaves in Leaves.
  destruct (foreign files locate relocate i (line n) u) as [[j q]|] eqn:Hit.
  2: { unfold outside_call in Leaves. cbn [line helper_form ins0 plt] in Leaves. unfold A in Missing. unfold DirectProvider.sym_of in Leaves. rewrite Missing in Leaves. discriminate. }
  pose proof New as Test. unfold provide,ColdAlternative.provided in Test.
  pose proof Old as Before. unfold DirectGetter.provided in Before.
  apply orb_false_iff in Before as [Lib No]. rewrite Lib in Test. apply andb_true_iff in Test as [Agree Passed].
  rewrite Agree in No. cbn [andb] in No.
  destruct (ColdAlternative.resolved files locate relocate V T data hs s frames gs i D n u j q Passed Env Honest Kind Hit)
    as (_ & _ & _ & _ & [Bad|(_ & g & a & its & Checked & _)]); [rewrite No in Bad; discriminate|].
  exact (ColdChosen.send (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D pointer evidence
    how c p u n j q l K ro arr At Size Hit Kind Old New Path (History Entry n j q g a its p u Old New Checked At Hit Prefix) Room State Roots Keep).
Qed.
End Policy.
