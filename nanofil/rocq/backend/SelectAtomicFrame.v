(** An atomic load records the current [[origin]] before it calls the
    runtime. This write changes the description of the active frame,
    but leaves every older frame and every root slot intact. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditRegisters Amd64AuditTransfer SelectTerms SelectRep SelectRuntime SelectInv SelectCold
  SelectRetained SelectMapStack SelectMapKeep SelectGetterFrame.
Local Open Scope Z_scope.

Lemma atomic_intact w md c s u t rc :
  let outer := call_machine c in let h := top u in
  SelectRuntime.ready w md c -> callers_linked w outer s u ->
  frame rc s u -> rc_framed rc = true -> tls u = tls s -> tls s = tls outer ->
  limit outer <= stack u -> stack u <= h -> h + 16 <= stack s -> stack s <= stack outer ->
  kept_regs u t caller_saved -> mapped t = mapped u ->
  (forall x, ~ (limit outer - stack_slack <= x < stack u) ->
    (x < h+8 \/ h+16 <= x) -> bytes t x = bytes u x) ->
  intact w c u t.
Proof.
  intros outer h Ready Old Frame Framed Thread TLS Bound Low High Limit Kept Map Bytes.
  pose proof (limit_apart w md c outer outer nil nil Ready ltac:(constructor)) as Space.
  assert (Words : forall x, stack u <= x -> x = h \/ h+16 <= x -> same_word u t x).
  { intros x Lo Place. split; [|unfold accessible; now rewrite Map].
    apply read_at_agree. intros i I. cbn in I. apply Bytes; lia. }
  assert (Rows : rows_kept w u t).
  { intros origin _ p o Link.
    assert (Place : p = h \/ h+16 <= p).
    { apply split_chain in Link; [|induction Link; assumption].
      destruct Link as [[Eq _]|Parent]; [now left|].
      unfold prior_origin in Parent. rewrite (proj2 (previous _ _ _ Frame Framed Thread)) in Parent.
      pose proof (proj1 (Old _ _ Parent)). lia. }
    split; [apply Words; lia|]. split; [intro; apply Words; lia|].
    intros _ i I. unfold ordinary in I. apply Words; lia. }
  constructor; [exact Kept| | | |intros; now rewrite Map| | |exact Rows|].
  - change (top_link outer t = top_link u u). unfold top_link. rewrite Thread,TLS. apply read_at_agree. intros i I. cbn in I.
    unfold thread_top_frame. apply Bytes; unfold outer,stack_slack in *; lia.
  - apply read_at_agree. intros i I. cbn in I. apply Bytes; unfold outer,stack_slack in *; lia.
  - intros origin Bounds p o Link. destruct (Rows origin Bounds p o Link) as [Next [Origin _]].
    split; [exact (proj1 Next)|intro Ne; exact (proj1 (Origin Ne))].
  - intros x _ _ Above Away. apply Bytes; [lia|exact Away].
  - eapply private_metadata; [exact Ready|]. intros x Away. split; [apply Bytes; fold outer in Away; unfold stack_slack in *; lia|now rewrite Map].
  - intros origin Bounds p o Link Hi Lo i Cell Match q Q.
    pose proof (SelectAuxGetter.cell_floor _ _ _ _ _ _ _ Hi Cell Q). apply Words; unfold h; lia.
Qed.
