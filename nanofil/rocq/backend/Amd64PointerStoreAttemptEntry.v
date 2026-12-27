(** A pointer store can call the allocator and the marking
    barrier. We follow a visit to the reload back through those
    calls to the point where the [[check]] succeeded. An attempt
    to store the word can still fault after that visit.

    We need the runtime to preserve the destination only on
    calls that actually ran between the guard and this reload. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt Amd64LoopPointerEntry
  Amd64LoopPointerPath.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Calls during one visit

    The dynamic instruction count increases when an instruction
    succeeds. A label consumes no tick, so several arrivals can
    share the same count. *)

Definition during_visit rt hs entry code s start finish l u :=
  exists tick pc, start <= tick < finish /\
    arrives rt hs entry code s tick pc u /\ nth_error code pc = Some l.

Local Lemma earlier_step rt hs entry code s k n l P :
  carries rt (during_visit rt hs entry code s k (S n)) P l ->
  carries rt (during_visit rt hs entry code s k n) P l.
Proof.
  intros Carry h u action t Step (tick & pc & Range & At & Here).
  apply (Carry _ _ _ _ Step). exists tick,pc. split; [lia|auto].
Qed.

(** ## The prefix that can branch

    We protect the prefix and the first line of the reload.
    That last instruction cannot jump back into the prefix.
    We can therefore recover the entry even if an earlier
    visit took other branches. *)

Local Lemma earlier_line rt h code first prefix last pc l u dst t next :
  let end_pc := first + List.length prefix in
  placed_at code first (prefix ++ [last]) ->
  no_jump last ->
  check_edges code first (S end_pc) 0 code = true ->
  nth_error code pc = Some l ->
  procedure_step rt h l u = Some (Continue dst,t) ->
  next_pc code pc dst = Some next ->
  first < next <= end_pc ->
  first <= pc < end_pc /\ In l prefix.
Proof.
  intros end_pc Here Last Edges Line Step Next Range.
  pose proof (interior_predecessor _ _ _ _ _ _ _ _ _ _ _ Edges Line Step Next ltac:(lia))
    as Inside.
  assert (Before : first <= pc < end_pc).
  { destruct (Nat.eq_dec pc end_pc) as [->|Other]; [|lia].
    assert (At : nth_error code end_pc = Some last).
    { apply Here. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    rewrite At in Line. injection Line as <-.
    destruct dst as [name|].
    - pose proof (Last _ _ _ _ _ Step) as No.
      rewrite (procedure_target _ _ _ _ _ _ Step) in No. discriminate.
    - injection Next as <-. lia. }
  split; [exact Before|]. apply (within_piece code first prefix pc l); [|exact Before|exact Line].
  intros j op At. apply Here. rewrite nth_error_app1; [exact At|].
  apply nth_error_Some. now rewrite At.
Qed.

Theorem visit_prefix rt hs entry code s first prefix last n pc v :
  let end_pc := first + List.length prefix in
  placed_at code first (prefix ++ [last]) ->
  no_jump last ->
  single_entry code entry first (S end_pc) = true ->
  arrives rt hs entry code s n pc v ->
  first <= pc <= end_pc ->
  exists k w,
    k <= n /\ arrives rt hs entry code s k first w /\
    forall P, Forall (carries rt (during_visit rt hs entry code s k n) P) prefix ->
      P w -> P v.
Proof.
  intros end_pc Here Last Single Seen.
  unfold single_entry in Single. fold end_pc in Single.
  destruct (nth_error code first) as [[| |op width args|]|] eqn:First; try discriminate.
  apply andb_true_iff in Single as [Start Edges].
  apply negb_true_iff in Start. unfold enters_inside in Start.
  induction Seen as [pc Entry|n pc v name Prev IH LabelAt
    |n pc v f suffix operands dst t next Prev IH Line Step Next]; intro Inside.
  - rewrite Entry in Start. unfold interior in Start.
    apply andb_false_iff in Start. rewrite !Nat.ltb_ge in Start.
    assert (pc = first) by lia. subst pc.
    exists 0,s. split; [lia|]. split; [now constructor|auto].
  - destruct (Nat.eq_dec first (S pc)) as [->|Other].
    + exists n,v. split; [lia|]. split; [eapply ArriveLabel; eassumption|auto].
    + apply IH. lia.
  - destruct (Nat.eq_dec first next) as [->|Other].
    + exists (S n),t. split; [lia|]. split; [eapply ArriveNext; eassumption|auto].
    + destruct (earlier_line _ _ _ _ _ _ _ _ _ _ _ _ Here Last Edges Line Step Next ltac:(lia))
        as (Before & Member).
      destruct (IH ltac:(lia)) as (k & w & Earlier & Init & Carry).
      exists k,w. split; [lia|]. split; [exact Init|].
      intros P Keep Base. rewrite Forall_forall in Keep.
      apply (Keep _ Member _ _ _ _ Step).
      * exists n,pc. split; [lia|auto].
      * apply (Carry P); [|exact Base]. rewrite Forall_forall.
        intros l InPrefix. now apply earlier_step, Keep.
Qed.
