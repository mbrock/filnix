(** Several calls may explain the same crossing. The caller must
    justify the arguments and memory of the child whose receipt it
    will use on return. A [[getter]] instead keeps the caller's frame. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeHeap Located Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require ColdAlternative ColdCarry ColdLinked ColdHistory ColdPolicy
  DirectManifest DirectGetter DirectProvider DirectGrants NextChoice JointPolicy JointInvariant
  ImagePolicy LinkedStack BufferedOrigin Push BufferEntry ImageHistory SelectCold SelectRetained
  SelectGetterRoots Frozen ImageEnvironment ImageExtended StackWindow ColdRequest.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Ordinary.
Context {extra : list Values.ptr}.
Context {count:nat}.
Variable ptr : JointInvariant.test count.
Local Abbreviation id := (Fin.t count).
Local Abbreviation binding := BufferedOrigin.binding.
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owners := DirectManifest.owner providers.
Let files := NextChoice.image raw owners V.
Let L := NextChoice.links files owners.
Let why loader := ImageExtended.explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Let prefix := ImagePolicy.prefix files locate relocate.
Let crossing := Push.crossing files locate relocate start first (BufferedOrigin.lender first).
Let replay := ImageHistory.replay files locate relocate.
Variable evidence : @suspended count -> binding -> id -> id -> footprint -> function_call -> binding -> machine -> Prop.
(** The caller supplies the same history as before. The offer ties
    the handoff to the child that provides the return evidence. *)
Definition offer_with {loader} i D j q how c p (x:line) u (accept:machine -> Prop) :=
  forall log rest v, crossing log i p u j q v -> nth_error (code (files i)) p = Some x ->
  why loader log rest i i D c how ->
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  prefix i c p u ->
  exists receive who d child bound, let frame := Suspend i (S p) D c receive in
    why loader (into i p u j q::log) ((frame,how)::rest) j who d child bound /\
    ColdHistory.pass (extra:=extra) raw V providers i D c how j who d child bound /\
    forall t, receive t -> evidence frame how j who d child bound t -> StackWindow.full (BufferedOrigin.lender first) t ->
      replay i p u i (S p) t -> accept t.
Section History.
Context {loader : option ColdRequest.snapshot}.
Definition selected_with i D j q how c p x u accept :=
  JointInvariant.physical ptr raw locate relocate V providers i D j q how c p x u /\ offer_with (loader:=loader) i D j q how c p x u accept.
Definition remote_with i D how c p x u accept := exists j q,
  foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u /\ selected_with i D j q how c p x u accept.
Definition policy_with i D := JointPolicy.Policy raw locate relocate V providers i
  (fun _ _ _ _ _ _ => False) (remote_with i D) (selected_with i D) (fun _ _ _ _ _ _ => iff_refl _).
End History.
End Ordinary.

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
Let provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Let line n := ins0 "call" [plt (DirectProvider.sym_of n)].
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Let grants := ColdPolicy.loans_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first T data hs s frames gs.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.

Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Variable pointer : JointInvariant.test count.
Variable evidence : @suspended count -> BufferedOrigin.binding -> id -> id -> footprint -> function_call -> BufferedOrigin.binding -> machine -> Prop.
Let prior := selected_with (extra:=extra) (loader:=loader) pointer raw locate units relocate V providers start first evidence i D.
Definition offer j q how c p x u accept := prior j q how c p x u accept \/ ColdPolicy.cut (extra:=extra) raw locate relocate V providers T data hs s frames gs i D j q how c p x u accept.
Definition policy := JointPolicy.Policy raw locate relocate V providers i (fun _ _ _ _ _ _ => False)
  (fun how c p x u accept => exists j q, foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u /\
     offer j q how c p x u accept) offer (fun _ _ _ _ _ _ => iff_refl _).
Let request how := JointPolicy.request (private:=extra) raw locate units relocate V providers i D how policy.

(** Ordinary calls need no table data. Their offers already record
    the handoff, so adding the table arm preserves the request. *)
Lemma previous how c p x u accept :
  JointPolicy.request (private:=extra) raw locate units relocate V providers i D how
    (policy_with (extra:=extra) (loader:=loader) pointer raw locate units relocate V providers start first evidence i D) c p x u accept ->
  request how c p x u accept.
Proof.
  intros [[[Bad _]|(j & q & Away & Push & Offer)]|Local]; [contradiction| |now right].
  left. right. exists j,q. split; [exact Away|]. split; [exact Push|now left].
Qed.

(** The caller can request exactly the postcondition it needs. It
    does not have to predict whether the provider finds a warm cache. *)
Theorem send how c p u n j q l K ro arr :
  nth_error (code A) p = Some (line n) -> (S p < List.length (code A))%nat ->
  foreign files locate relocate i (line n) u = Some (j,q) ->
  (value_only_import (program A) n \/ outside_name (program A) n) ->
  DirectGetter.provided files locate relocate V i n = false -> provide i n = true ->
  ColdCarry.path extra raw V providers i how c l -> ColdPolicy.saved (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c n j q u ->
  room c u -> SelectRetained.retained_on w (program A) c l u K ro arr -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall z, ~ (limit (call_machine c) - stack_slack <= z < stack u) -> bytes t z = bytes u z) ->
    SelectCold.intact w (BufferedOrigin.lender c) u t) ->
  request how c p (line n) u (SelectGetterRoots.getter_return w (program A) (env A) (BufferedOrigin.lender c) n u l K ro).
Proof.
  intros At Size Away Kind Old New Path History Room State Roots Preserve.
  assert (Push : pushable files i p u).
  { destruct Room as ([Low _] & _ & _ & _ & _ & Access). split; [exact Size|]. split; [lia|apply Access; now left]. }
  left. right. exists j,q. split; [exact Away|]. split; [exact Push|]. right.
  exists n,l,K,ro,arr. repeat first [assumption|reflexivity|split].
Qed.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable exit : FileCall.exit_contract.
Let cur c how := JointPolicy.cursor (private:=extra) raw locate units relocate V providers i D how policy
  Linked (Services i) c (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c).
Let history := ColdHistory.account (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.

(** A body receives the arguments that the caller sent. Both warm
    and cold table visits borrow the current frame, so their return
    receipts need no evidence about a new body. *)
Theorem suspend_with how c log rest j q p u v :
  built A -> built (files j) -> ge_free (env A) = free_res -> ColdLinked.targets L ->
  entry i D c how ->
  ImagePolicy.prefix files locate relocate i c p u ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  LinkedStack.on_stack raw V providers start first -> DirectGrants.guarded_grants files V first locate relocate ->
  grants -> history log rest i i D c how -> cur c how p u ->
  exists receive who d child bound, let stack := (Suspend i (S p) D c receive,how)::rest in
    history (into i p u j q::log) stack j who d child bound /\
    forall t, receive t -> evidence (Suspend i (S p) D c receive) how j who d child bound t ->
      StackWindow.full (BufferedOrigin.lender first) t ->
      ImageHistory.replay files locate relocate i p u i (S p) t -> cur c how (S p) t.
Proof.
  intros Caller Build Free Targets Entry Prefix Cross Runtime Grants Loans Parent Current.
  pose proof (ColdHistory.erase raw locate units relocate V providers start first log rest i i D c how Parent) as Why.
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => exit) (JointInvariant.initial raw V providers i c)
    p u op suf args h j q v Current At Step) as (accept & [[Bad _]|[[_ Offer]|Cut]] & Resume); [contradiction| |].
  - destruct (Offer log rest v Cross At Why Entry Prefix)
      as (receive & who & d & child & bound & Child & Pass & Answer).
    exists receive,who,d,child,bound. split.
    + apply ColdHistory.push; assumption.
    + intros t Receipt Report Full Replay. exact (Resume t (Answer t Receipt Report Full Replay) Replay).
  - destruct (ColdPolicy.visit (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs
      i D how c log rest j q p _ u v accept Caller Build Free Targets Entry Prefix Cross Runtime Linked
      (Services j) Grants Loans Cut) as (receive & Request & _ & Answer).
    exists receive,i,D,c,how. split.
    + apply ColdHistory.push; [exact Parent| |left; repeat split].
      exact (ColdPolicy.explain (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs
        i D log rest j q p u c how receive Why Request).
    + intros t Receipt _ _ Replay. exact (Resume t (Answer t Receipt) Replay).
Qed.
End Policy.
