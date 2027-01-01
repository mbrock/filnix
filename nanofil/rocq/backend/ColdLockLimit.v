(** Could the loan for the initialization lock follow from an honest
    runtime and [DirectGrants.guarded_grants]? It cannot, and the reason
    is the one that [ColdLoanLimit] gives for the relocation helper. We
    take any image in which a provider reaches the call in a legal state.
    We then build a stricter runtime contract that refuses the stack of a
    function from another file. The stricter contract is still honest and
    still keeps the image theorem's promise, yet [ColdLocks.locks] fails. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine SelectFootprint SelectTerms SelectRep SelectRuntime ImageViews
  SelectCrossEdge FunctionImage FileCuts.
From Backend Require DirectManifest NextChoice DirectGrants BufferedOrigin ColdJoint ColdLocks ColdGetter
  ColdLoan ColdLoanLimit ColdLockLoan StackWindow.
Import ListNotations.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Local Abbreviation image := (NextChoice.image raw (DirectManifest.owner providers)).

(** The stricter contract refuses one helper, in one file, and only when
    the lender comes from elsewhere. It accepts the same arguments. *)
Definition refuse key j := ColdLoanLimit.tighten V (fun _ _ _ => True)
  (fun k a n _ => n = key -> k = j -> ColdLoanLimit.resident raw j a).
Definition keeps key V' := (forall i, image V' i = image V i) /\
  DirectGrants.guarded_grants (image V') V' first locate relocate /\
  (forall i D rt, honest (active_world V i D) rt -> honest (active_world V' i D) rt) /\
  (forall k n v, valid_call (at_file V' k) n v <-> valid_call (at_file V k) n v) /\
  forall k a n v, n <> key \/ ColdLoanLimit.resident raw k a ->
    (borrows (at_file V' k) a n v <-> borrows (at_file V k) a n v).

Lemma kept key j : DirectGrants.guarded_grants (image V) V first locate relocate -> keeps key (refuse key j).
Proof.
  intro Grants. split; [reflexivity|]. split; [|split; [intros k E rt; apply ColdLoanLimit.tight_honest|split]].
  - intros k a n t m w s Local Stay Names Frame Member Memory Site Lock Input.
    destruct (Grants k a n t m Local Stay Names Frame Member Memory Site Lock Input) as [Valid Loan].
    split; [exact (conj Valid I)|]. split; [exact Loan|]. intros _ ->. exists a. split; [exact Member|now left].
  - intros k n t. split; [exact (@proj1 _ _)|exact (fun H => conj H I)].
  - intros k a n t Same. split; [exact (@proj1 _ _)|]. intro Loan. split; [exact Loan|].
    intros Name Eq. destruct Same as [Other|Here]; [contradiction|now rewrite <- Eq].
Qed.

Variables (i j : id) (D : footprint) (c : function_call) (key : string) (p q r : nat) (u v : machine).
Hypothesis Grants : DirectGrants.guarded_grants (image V) V first locate relocate.
Hypothesis Build : built (image V j).
Hypothesis Linked : image_linked (image V) locate units relocate.
Hypothesis Services : services_at (image V) locate V j.
Hypothesis Frame : DirectGrants.frame first (call_machine c).
Hypothesis Name : In key ColdLockLoan.lock_names.
Hypothesis Asks : ColdLockLoan.asks raw locate relocate V providers key i c j p q u r v.
Hypothesis Sound : ColdLockLoan.sound V key j (BufferedOrigin.lender c) v.
Hypothesis Guard : ColdLockLoan.guard V key j (BufferedOrigin.lender c) v.

Theorem loan_undecided : ~ ColdLoanLimit.resident raw j (BufferedOrigin.lender c) ->
  exists V', keeps key V' /\ ~ ColdLocks.locks raw locate relocate V' providers i j D c q p u.
Proof.
  intro Outside. exists (refuse key j). pose proof (kept key j Grants) as Keep. split; [exact Keep|].
  intro Locks. destruct Keep as (_ & Kept & _). destruct Asks as (log & Depth & Run & Line). destruct Sound as ((m & Memory) & Site & Lock).
  assert (Known : In key ColdGetter.helpers) by (destruct Name as [<-|[<-|[]]]; simpl; auto).
  destruct (ColdLockLoan.outside raw locate units relocate V providers key j r v Build Linked Services Known Line) as [Local Stay].
  assert (Loan : borrows (at_file (refuse key j) j) (BufferedOrigin.lender c) key v).
  { destruct (Locks log r key v m Depth Run Line Name Memory Site Lock Guard) as [[_ Here]|(Here & Transfer)]; [exact Here|].
    destruct (ColdLockLoan.accepted raw locate relocate (refuse key j) providers first key j (BufferedOrigin.lender c) r v
      Kept Known Here ltac:(now rewrite StackWindow.machine_of_lender) Line Local Stay Sound Guard) as (_ & e & _ & Machine & Lent).
    exact (Transfer e Machine Lent). }
  exact (Outside (proj2 Loan eq_refl eq_refl)).
Qed.
End Image.
