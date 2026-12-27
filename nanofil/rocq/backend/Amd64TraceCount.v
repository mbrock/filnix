(** We can stop following the countdown loop at any time.
    The writes we have seen form an initial segment of the
    expected countdown. A poll that makes the object read-only
    also limits the number of attempts to execute the store. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureAgreement Amd64ProcedureLoop Amd64ProcedureLoopExamples
  Amd64ProcedureLoopCount Amd64ProcedureLoopPoll Amd64LoopTrace
  Amd64LoopGuard Amd64LoopAttempt Amd64TraceDeterminism.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The prefix of a countdown

    A clear poll lets the loop run to completion. The
    completed run gives the expected writes, so taking
    a prefix preserves permission for every write. *)

Local Opaque repeat_code.

Local Lemma writes_append s tr rest :
  exists later, writes_from s (tr ++ rest) = writes_from s tr ++ later.
Proof.
  revert s. induction tr as [|[i t] tr IH]; intro s.
  - now exists (writes_from s rest).
  - destruct (IH t) as [later Tail]. exists later.
    cbn [app writes_from]. rewrite Tail.
    destruct (nth_error repeat_code _) as [l|]; [destruct (through_rax l)|]; reflexivity.
Qed.

Theorem partial_count_writes hs n tr :
  loop_trace count_linkage hs repeat_entry repeat_code (repeat_machine n) tr ->
  (exists later, visit_stores (back_edges n) =
    writes_from (repeat_machine n) tr ++ later) /\
  Forall permitted_write (writes_from (repeat_machine n) tr).
Proof.
  intro Path. destruct (count_down_all hs n) as (t & full & Run & Seen & _ & Safe & _).
  unfold repeat_run in Run.
  destruct (observed_prefix _ _ _ _ _ _ _ _ _ _ Run Path) as [rest ->].
  destruct (writes_append (repeat_machine n) tr rest) as [later Writes].
  rewrite Writes in Seen, Safe. split.
  - now exists later.
  - now apply Forall_app in Safe as [Allowed _].
Qed.

(** ## A change of permission

    The store appears at one instruction in the generated
    function. Two visits to this instruction would produce
    distinct writes, even if they wrote the same value. *)

Local Lemma store_line : nth_error repeat_code 37 = Some count_store.
Proof. vm_compute. reflexivity. Qed.

Local Lemma store_head s t tr :
  writes_from s ((37,t) :: tr) = payload count_store s t :: writes_from t tr.
Proof.
  cbn [writes_from]. change (Z.to_nat 37) with 37%nat. now rewrite store_line.
Qed.

Local Lemma store_seen s tr i u :
  nth_error tr i = Some (37,u) -> writes_from s tr <> [].
Proof.
  revert s i. induction tr as [|[pc t] tr IH]; intros s [|i] At; try discriminate.
  - injection At as -> _. rewrite store_head. discriminate.
  - cbn [writes_from]. destruct (nth_error repeat_code (Z.to_nat pc)) as [l|]; [destruct (through_rax l)|];
      first [discriminate | exact (IH t i At)].
Qed.

Local Lemma single_store s tr i u j v :
  (List.length (writes_from s tr) <= 1)%nat ->
  nth_error tr i = Some (37,u) -> nth_error tr j = Some (37,v) -> i = j.
Proof.
  revert s i j. induction tr as [|[pc t] tr IH]; intros s [|i] [|j] Bound A B;
    try discriminate; try reflexivity.
  - injection A as -> _. rewrite store_head in Bound.
    exfalso. apply (store_seen t tr j v B). apply length_zero_iff_nil.
    cbn [List.length] in Bound. lia.
  - injection B as -> _. rewrite store_head in Bound.
    exfalso. apply (store_seen t tr i u A). apply length_zero_iff_nil.
    cbn [List.length] in Bound. lia.
  - f_equal. apply (IH t i j); try assumption.
    cbn [writes_from] in Bound. destruct (nth_error repeat_code (Z.to_nat pc)) as [l|]; [destruct (through_rax l)|];
      cbn [List.length] in Bound; lia.
Qed.

Lemma one_protected_write volatile returned_flags hs n :
  exists why t tr,
    run_protected volatile returned_flags hs n = Some (why,t,tr) /\
    writes_from (requested n) tr = [put_count (wrap S64 n)].
Proof.
  destruct (Z.eq_dec (wrap S64 n) 1) as [One|Again].
  - assert (Init : requested n = requested 1).
    { unfold requested, repeat_machine. now rewrite One. }
    unfold run_protected. rewrite Init, One.
    pose proof (one_never_polls volatile returned_flags hs) as Only.
    unfold run_protected in Only.
    destruct (run_loop _ _ _ _ _ _) as [[[why t] tr]|]; [|contradiction].
    exists why,t,tr. split; [reflexivity|].
    destruct why; try contradiction. destruct Only as [Writes _].
    rewrite Amd64ProcedureLoopPoll.all_writes, Writes. reflexivity.
  - destruct (protect_denies_next volatile returned_flags hs n Again)
      as (t & tr & Run & _ & Writes & _).
    eexists. exists t,tr. exact (conj Run Writes).
Qed.

(** The store at line 37 can be reached at most once.
    Even a second attempt that faults would count here. *)

Theorem protected_store_unique volatile returned_flags hs n i u j v :
  arrives (poll_linkage volatile returned_flags) hs repeat_entry repeat_code (requested n) i 37 u ->
  arrives (poll_linkage volatile returned_flags) hs repeat_entry repeat_code (requested n) j 37 v ->
  i = j /\ u = v.
Proof.
  intros First Second.
  destruct (one_protected_write volatile returned_flags hs n)
    as (why & t & tr & Run & Writes).
  unfold run_protected in Run.
  destruct (instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run First store_line) as (A & a & At).
  destruct (instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Second store_line) as (B & b & Bt).
  assert (Same : i = j).
  { eapply (single_store (requested n) tr); [now rewrite Writes|exact At|exact Bt]. }
  subst j. split; [reflexivity|congruence].
Qed.
