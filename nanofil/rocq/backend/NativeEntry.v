(** A function can start with ordinary arguments or with words that an
    adapter has converted. We keep the binding that explains the actual
    entry so a later call cannot choose a different set of arguments. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require FixedActivation.
From Backend Require Import Asm Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews ImageExtended.
From Backend Require LinkedIR EntryCarry DirectInventory BufferedOrigin ColdRequest.
Section PrivateRoots.
Context {extra : list Values.ptr} {loader : option ColdRequest.snapshot}.
Section Entry.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable start : id.
Variable first : function_call.
(** Earlier visits to a relocated table stay in the log when a later
    call enters a function. The same snapshot explains the whole log. *)
Definition called_at_with i D c how := exists log rest p,
  reaches files locate relocate start first log i p (call_machine c) /\
  label_pc (code (files i)) (call_label c) = Some p /\
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest i i D c how.

(** A packet fixes both the entry label and the arguments that the
    adapter converted. The proof cannot substitute a different packet. *)
Lemma binding_with i D c how : called_at_with i D c how -> tied c how.
Proof. intros (log & rest & p & _ & _ & Why). exact (proj1 (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Why)). Qed.

(** A function needs space for its locals and access to imported data.
    This statement requires neither [pinned] nor [flat]. Instead, the
    proof that explains each call must show that the callee has both.

    A call into another file might leave too little space for the
    callee's locals. The caller must show that they fit when it selects
    the callee. For a leaf with locals, [LocalOffer.offer] recovers
    the reserve before the callee allocates its first object. *)
Lemma resources_with i D c how : FixedActivation.admission (at_file V start) (files start) first ->
  globals files V (call_memory first) -> view_laws files V i ->
  In (IFunc (call_function c)) (program (files i)) -> called_at_with i D c how ->
  DirectInventory.pending (active_world V i D) (program (files i)) c /\
  local_requirements (active_world V i D) (program (files i)) c.
Proof.
  intros Ready Init Laws Member (log & rest & p & _ & _ & Why).
  destruct (EntryCarry.facts (extra:=extra) files V locate units relocate L start first log rest i i D c how Ready Init Why)
    as [Room Global].
  split; [exact (EntryCarry.pending files V i D c Global)|exact (requirements files V i D c Laws Member Room)].
Qed.
End Entry.
End PrivateRoots.

Definition called_at_roots {extra count} := @called_at_with extra None count.
Definition binding {extra count} := @binding_with extra None count.
Definition resources {extra count} := @resources_with extra None count.
Definition called_at {count : nat} := @called_at_roots nil count.
