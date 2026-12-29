(** We start at one particular returning call to
    [free] and follow its continuation. We keep the
    identity of the allocation fixed while moving
    across labels, branches and loop edges. This lets
    us exclude a later access to the released payload
    even at a join with a path that skipped [free]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect Amd64ReleaseRun Amd64AuditEffectProof Amd64AuditPermit
  Amd64AuditInterface Amd64AuditSafety Amd64AuditAllocCompiler Amd64ReleaseSafety
  Amd64Labels Amd64AuditPiece Amd64AuditX87 Amd64AuditModule Amd64AuditSelected.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive release_suffix rt (hs : nat -> nat -> havoc) entry code s
    tick site before result : nat -> nat -> machine -> Prop :=
| AfterRelease :
    release_arrives rt hs entry code s tick site before ->
    nth_error code site = Some release_instruction ->
    call_helper rt release_target before = Some result ->
    release_suffix rt hs entry code s tick site before result (S tick) (S site) result
| AfterLabel n pc v name :
    release_suffix rt hs entry code s tick site before result n pc v ->
    nth_error code pc = Some (Label (LSym name)) ->
    release_suffix rt hs entry code s tick site before result n (S pc) v
| AfterStep n pc v op suffix args dst t next :
    release_suffix rt hs entry code s tick site before result n pc v ->
    nth_error code pc = Some (Ins op suffix args) ->
    release_step rt (hs n pc) (Ins op suffix args) v = Some (Continue dst,t) ->
    next_pc code pc dst = Some next ->
    release_suffix rt hs entry code s tick site before result (S n) next t.

Lemma suffix_arrives rt hs entry code s tick site before result n pc v :
  release_suffix rt hs entry code s tick site before result n pc v ->
  release_arrives rt hs entry code s n pc v.
Proof.
  intro Path. induction Path.
  - refine (ReleaseNext _ _ _ _ _ _ _ _ _ _ _ None _ _ H H0 _ eq_refl).
    change (option_map (fun t => (Continue None,t)) (call_helper rt release_target before)
      = Some (Continue None,result)). now rewrite H1.
  - eapply ReleaseLabel; eassumption.
  - eapply ReleaseNext; eassumption.
Qed.

Definition retired_row a w e u row v :=
  has_result row = true /\
  holds_all (enlarged_bounds a) (released_world w e u) (allocation_facts row) v.

Lemma retired_enter a w e u code entry cx table pc row v :
  release_table a code entry cx table = true ->
  checked_edge allocation_weaker table row (Some pc) = true ->
  retired_row a w e u row v ->
  exists pre, retired_row a w e u pre v /\ lifetime_certified a code cx table pc pre.
Proof.
  intros Checked Edge [Phase Known].
  destruct (lifetime_edge _ _ _ _ _ _ _ Checked Edge) as (pre & Fits & Certified).
  unfold allocation_weaker in Fits. rewrite andb_true_iff, Bool.eqb_true_iff in Fits.
  destruct Fits as [Same Facts]. exists pre. split; [|exact Certified].
  split; [congruence|]. exact (weaker_sound _ _ _ _ _ Known Facts).
Qed.

(** ## The first instruction after the call

    A clause for a poll or allocator cannot authorize
    the call. The contract rules out an earlier release
    of the same identity. The remaining case supplies
    the region that this exact invocation closed. *)

Lemma returned_release rt hs entry code a w cx table tick pc v t :
  release_caller a w rt -> release_table a code entry cx table = true ->
  release_arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some release_instruction ->
  call_helper rt release_target v = Some t ->
  exists e, allocation_occurred rt hs entry (release_code code) a w tick e /\
    release_arguments a w e v /\ release_result w e v t /\
    read_at S64 (bytes v) (allocation_base e - 16) = allocation_limit e /\
    release_occurred rt hs entry code a w (S tick) e t /\
    exists pre, retired_row a w e t pre t /\ lifetime_certified a code cx table (S pc) pre.
Proof.
  intros Caller Checked Visit Here Call.
  destruct (release_reached _ _ _ _ _ _ _ _ Caller Checked _ _ _ Visit)
    as (row & (life & Phase & Past & Known) & Certified).
  assert (At : nth_error (release_code code) pc = Some (Ins "call" None [plt release_target])).
  { exact (release_nth _ _ _ Here). }
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
    as (op & post & Decode & Accepted & Edges).
  change (Some (Invoke release_target) = Some op) in Decode. injection Decode as <-.
  pose proof (release_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller
    (release_seen _ _ _ _ _ _ _ _ Visit) Past Phase Known Accepted) as Reason.
  destruct Reason as [k stack _ [[Bad _] _] _ _|name _ Eq (_ & _ & _ & Name) _|
    e Identity _ _ Args ->].
  - discriminate.
  - injection Eq as <-. destruct Name as [Bad|[Bad _]]; discriminate.
  - destruct Identity as [->|[old ->]].
    + pose proof Past as (Event & Done & _).
      destruct (caller_release _ _ _ Caller _ _ _ Event Done Args Call) as (_ & Result & _).
      exists e. split; [exact Past|]. split; [exact Args|]. split; [exact Result|]. split.
      * pose proof (proj1 (lifetime_layout rt hs entry code a w tick (Active e) Caller Past)) as Layout.
        exact (end_word _ _ _ _ (headers_unchanged _ _ _ _ (entry_headers _ _ Layout)
          (keep_headers _ _ _ _ (proj1 Known)) _ _ (enlarged_new w e))).
      * split.
        -- split.
           ++ exact (release_intact _ _ _ _ _ (caller_layout _ _ _ Caller) Done
                (lifetime_intact _ _ _ _ _ _ _ (Active e) _ Caller Past (proj1 Known)) Result).
           ++ exists tick,pc,v. split; [lia|]. exact (conj Past (conj Visit (conj Here (conj Args Call)))).
        -- exact (retired_enter _ _ _ _ _ _ _ _ _ _ _ Checked (Edges None (or_introl eq_refl))
             (conj eq_refl (release_reset_sound _ _ _ _ _ _ Done Result Known))).
    + exfalso. exact (released_again _ _ _ _ _ _ _ _ _ _ _ Caller Past (proj1 Known) Args Call).
Qed.
