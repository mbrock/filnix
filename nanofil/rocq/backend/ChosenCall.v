(** A caller can keep the reason it chose a child alongside the
    usual continuation. The ordinary policy needs only the continuation. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Amd64AuditRegisters Amd64AuditTransfer Amd64Checks Amd64NativeHeap Located Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require ColdEntry DirectManifest NextChoice JointInvariant JointPolicy
  BufferedOrigin Push ImageHistory ImagePolicy ImageExtended StackWindow ColdRequest.
Definition resume (chosen : bool) (pass continuation : Prop) := if chosen then pass /\ continuation else continuation.
Lemma keep {chosen : bool} {pass continuation : Prop} : (chosen = true -> pass) -> continuation -> resume chosen pass continuation.
Proof. destruct chosen; cbn; auto. Qed.
Definition sent extra (chosen : bool) {count:nat} raw (V : @views count) providers i how c site xs m :=
  chosen = true -> ColdEntry.sent extra raw V providers i how c site xs m.
Section Ordinary.
Context {extra : list Values.ptr}.
Context {count:nat}.
Variable chosen : bool.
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
(** A call extends the caller's actual history. The loader snapshot
    stays fixed across both the prefix and the newly suspended frame. *)
Definition offer_with {loader} i D j q how c p (x:line) u (accept:machine -> Prop) :=
  forall log rest v, crossing log i p u j q v -> nth_error (code (files i)) p = Some x ->
  why loader log rest i i D c how -> JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how -> prefix i c p u ->
  exists receive who d child bound, let frame := Suspend i (S p) D c receive in
    why loader (into i p u j q::log) ((frame,how)::rest) j who d child bound /\
    resume chosen ((who = i /\ d = D /\ child = c /\ bound = how) \/
      (who = j /\ ColdEntry.handoff extra raw V providers i how c j bound child))
    (forall t, receive t -> evidence frame how j who d child bound t -> StackWindow.full (BufferedOrigin.lender first) t ->
      replay i p u i (S p) t -> accept t).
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
