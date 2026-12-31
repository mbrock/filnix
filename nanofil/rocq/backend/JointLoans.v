(** The initialization helper can release a lock only while the caller
    holds it. Its input condition and the cache invariant together show
    that the lock byte is set. Buffered calls borrow from the same stack. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File Amd64GetterCold
  Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage.
From Backend Require DirectGrants BufferedOrigin LockHeap ViewCold.
From Backend Require Import JointFiles JointWorld JointBase.
Import DirectGrants.
Import ListNotations.
Local Open Scope Z_scope.

Lemma inputs (available : bool) i D c n v m : let s := call_machine c in let w := active_world V i D in
  DirectGrants.frame first s -> In n (DirectGrants.names ((files available) i) w) ->
  represents_memory w v m -> (SelectRuntime.site s n v \/ data_getter_site w c n v) ->
  coherent v (lock_state w (bytes v) (tls s)) -> helper_input w s n v -> valid_call w n v /\ borrows w c n v.
Proof.
  intros s w Frame Names Hist Site Clean Input.
  assert (High : high s).
  { destruct Frame as [->|(Lim & Thread & Bound & _)].
    - vm_compute. easy.
    - unfold high. rewrite Lim,Thread.
      change (98304 + 8 <= stack s < 131400) in Bound.
      change (98304 <= 98304 /\ 128 = 128 /\ 98304 <= stack s). lia. }
  split; [|exact High]. change (permission n v).
  assert (Kind : n = begin_name \/ n = end_name \/ n = "filc_promote_args_to_heap"%string).
  { unfold w in Names. destruct (indices i) as [->|[->|[->| ->]]].
    - change (In n [begin_name;end_name]) in Names. destruct Names as [<-|[<-|[]]]; auto.
    - change (In n ["filc_promote_args_to_heap"%string]) in Names. destruct Names as [<-|[]]; auto.
    - contradiction.
    - contradiction. }
  destruct Kind as [->|[->|P]]; [left; left|left; right|now right].
  - split; [reflexivity|]. split; apply all_mapped_spec; intros k I; change (0 <= k < 8) in I; apply (low v m Hist); left; lia.
  - destruct High as (Low & Id & _).
    destruct Site as [(Range & _ & Thread & _)|[Bad _]]; [|discriminate].
    assert (Arg : reg64_at v RDI = tls s).
    { destruct Thread as [E|[Bad|Bad]]; [exact E| |]; unfold reporter in *; simpl in Bad; intuition discriminate. }
    split; [reflexivity|]. split; [now rewrite Arg|]. split.
    + change (limit s - 32 <= stack v <= stack s) in Range. unfold stack_slack in Low. lia.
    + specialize (Input eq_refl). destruct Input as [Input _]. rewrite Arg,Id in Input. rewrite Id in Clean.
      change (active (ViewCold.lock (bytes v) 128) <> []) in Input.
      change (coherent v (ViewCold.lock (bytes v) 128)) in Clean.
      unfold ViewCold.lock in Input,Clean. destruct (bytes v 40 =? 1) eqn:E; [|contradiction].
      split; [now apply Z.eqb_eq|]. destruct Clean as (_ & _ & _ & Pairs).
      inversion Pairs; subst. tauto.
Qed.

Lemma guarded (available : bool) : guarded_grants (files available) V first locate relocate.
Proof.
  intros i c n v m w s _ _ Names Frame _ Hist Site Clean Input.
  exact (inputs available i empty_frame c n v m Frame Names Hist Site Clean Input).
Qed.
Lemma physical c : DirectGrants.frame first (call_machine c) ->
  DirectGrants.frame first (call_machine (BufferedOrigin.lender c)).
Proof. unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered c); auto. Qed.
