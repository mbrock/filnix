(** We distinguish three moments in a procedure's
    execution. The caller can still be waiting for
    allocation, using the new object, or holding its
    identity after [free]. At a join the same row of
    the table must hold in every heap that reaches it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive lifetime :=
| Waiting
| Active (e : allocation)
| Retired (e : allocation) (t : machine).

Definition lifetime_used life :=
  match life with Waiting => false | _ => true end.

Definition lifetime_world w life :=
  match life with
  | Waiting => w
  | Active e => enlarged_world w e
  | Retired e t => released_world w e t
  end.

Definition release_occurred rt hs entry code a w tick e t :=
  extends_intact a w t /\
  exists earlier pc v, (earlier < tick)%nat /\
    allocation_occurred rt hs entry (release_code code) a w earlier e /\
    release_arrives rt hs entry code (initial w) earlier pc v /\
    nth_error code pc = Some release_instruction /\
    release_arguments a w e v /\ call_helper rt release_target v = Some t.

Definition lifetime_history rt hs entry code a w tick life :=
  match life with
  | Waiting => True
  | Active e => allocation_occurred rt hs entry (release_code code) a w tick e
  | Retired e t => release_occurred rt hs entry code a w tick e t
  end.

Definition lifetime_holds rt hs entry code a w tick row v :=
  exists life, has_result row = lifetime_used life /\
    lifetime_history rt hs entry code a w tick life /\
    holds_all (phase_bounds a (lifetime_used life)) (lifetime_world w life)
      (allocation_facts row) v.

Lemma lifetime_weaker rt hs entry code a w tick row next v :
  lifetime_holds rt hs entry code a w tick row v ->
  allocation_weaker row next = true ->
  lifetime_holds rt hs entry code a w tick next v.
Proof.
  intros (life & Phase & Past & Known).
  unfold allocation_weaker. rewrite andb_true_iff, Bool.eqb_true_iff. intros [Same Fits].
  exists life. rewrite <- Same. split; [exact Phase|]. split; [exact Past|].
  exact (weaker_sound _ _ _ _ _ Known Fits).
Qed.

Lemma lifetime_later rt hs entry code a w tick life :
  lifetime_history rt hs entry code a w tick life ->
  lifetime_history rt hs entry code a w (S tick) life.
Proof.
  destruct life; [exact (fun H => H)|apply allocation_later|].
  intros (Safe & earlier & pc & v & Earlier & Rest).
  split; [exact Safe|]. exists earlier,pc,v. split; [lia|exact Rest].
Qed.

(** ## The assumptions at each visit

    The caller supplies one layout and contracts for
    all the helpers. We recover the appropriate layout
    and poll contract from the history of the object.
    This also tells us whether an earlier write claim
    could still be valid. *)

Record release_caller a w rt : Prop := {
  caller_layout : well_placed a w;
  caller_poll : poll_contract a w rt;
  caller_alloc : allocation_contract a w rt;
  caller_release : release_contract a w rt;
  caller_fresh : ~ In RAX (root_registers a)
}.

Theorem lifetime_layout rt hs entry code a w tick life :
  release_caller a w rt -> lifetime_history rt hs entry code a w tick life ->
  let current := phase_bounds a (lifetime_used life) in
  let heap := lifetime_world w life in
  well_placed current heap /\ poll_contract current heap rt.
Proof.
  intros [Layout Poll Alloc Handler Free]. destruct life as [|e|e t].
  - intros _. now split.
  - exact (phase_layout rt hs entry (release_code code) a w tick (Some e)
      Layout Poll Alloc Free).
  - intros (Safe & earlier & pc & v & _ & (Call & Done & _) & _ & _ & Args & Step).
    destruct (Handler _ _ _ Call Done Args Step) as (_ & Result & Polls).
    split; [|exact Polls].
    exact (release_layout _ _ _ _ _ Done Layout
      (allocation_layout _ _ _ Layout (proj1 Call) Done Free) Safe Result).
Qed.

Theorem lifetime_intact rt hs entry code a w tick life v :
  release_caller a w rt -> lifetime_history rt hs entry code a w tick life ->
  intact (phase_bounds a (lifetime_used life)) (lifetime_world w life) v ->
  extends_intact a w v.
Proof.
  intros [Layout _ _ _ Free]. destruct life as [|e|e t].
  - intros _ Safe. now apply intact_extends.
  - intros (Call & Done & _).
    exact (enlarged_intact _ _ _ _ Layout (proj1 Call) Done Free).
  - intros (Safe & earlier & pc & u & _ & (_ & Done & _) & _).
    exact (released_intact _ _ _ _ _ Done Free Safe).
Qed.

Lemma retired_flag w e t v a :
  well_placed (enlarged_bounds a) (released_world w e t) ->
  intact (enlarged_bounds a) (released_world w e t) v ->
  Z.testbit (read_at S8 (bytes v) (allocation_base e - 2)) 2 = true.
Proof.
  intros Layout Safe.
  pose proof (headers_unchanged _ _ _ _ (entry_headers _ _ Layout)
    (keep_headers _ _ _ _ Safe) _ _ (released_new w e)) as Header.
  exact (free_flag _ _ _ _ Header).
Qed.
