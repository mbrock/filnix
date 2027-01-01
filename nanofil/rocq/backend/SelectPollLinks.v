(** The runtime may change the [[origin]] of the function that
    calls it. It must leave the links and origins of older frames
    alone. We follow the old links from the current frame to show
    that the new chain still names the same callers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Poll Located SelectTerms SelectRep SelectStack SelectRuntime SelectInv SelectPoll SelectReturn.
From Backend Require SelectSuspended.
Local Open Scope Z_scope.

Lemma poll_links w c s rc u t v :
  callers_linked w (call_machine c) s u -> frame rc s u -> rc_framed rc = true ->
  tls s = tls (call_machine c) -> tls u = tls s -> top u <> 0 ->
  stack u <= top u -> top u + 16 <= stack s ->
  frame_storage w c poll_helper u t -> metadata_kept w u v ->
  (forall x, stack s + 8 <= x -> bytes v x = bytes t x) ->
  callers_linked w (call_machine c) s v.
Proof.
  intros Old Frame Framed TLS Thread Nonzero Low High Storage Meta Same.
  unfold callers_linked in *. set (head := top_link s s) in *.
  destruct Storage as [Storage _]. rewrite <- TLS, <- Thread in Storage.
  assert (Prev : word_at u (top u) = head).
  { change (read_at S64 (bytes u) (top_link u u) = head).
    replace (top_link u u) with (top_link s u) by (unfold top_link; now rewrite Thread).
    rewrite (frame_top _ _ _ Frame),Framed. destruct Frame as (_ & _ & _ & _ & Saved).
    apply Saved. unfold saved. rewrite Framed. right. right. right. right. right. now left. }
  assert (Older : forall p o, frame_chain u head (word_at u (head+8)) p o -> linked_frame u 0 p o).
  { intros p o Path. induction Path as [NZ|p o Path IH NZ].
    - pose proof (parent _ _ _ _ _ (current u (top u) 0 Nonzero) ltac:(now rewrite Prev)) as First.
      now rewrite Prev in First.
    - exact (parent _ _ _ _ _ IH NZ). }
  assert (Word : forall p o, frame_chain u head (word_at u (head+8)) p o ->
    word_at v p = word_at u p /\ word_at v (p+8) = word_at u (p+8)).
  { intros p o Path. pose proof (proj1 (Old _ _ Path)) as Above.
    destruct (Storage _ _ _ (Older _ _ Path) ltac:(lia)) as [[Link _] [Origin _]].
    assert (Eq : forall x, p <= x -> word_at v x = word_at t x).
    { intros x X. apply read_at_agree. intros i I. cbn in I. apply Same. lia. }
    rewrite !Eq by lia. split; [exact Link|]. assert (Apart : p <> top u) by lia.
    exact (proj1 (Origin (or_introl Apart))). }
  assert (Lift : forall p o, frame_chain v head (word_at v (head+8)) p o ->
    frame_chain u head (word_at u (head+8)) p o).
  { intros p o C. induction C as [NZ|p o C IH NZ].
    - pose proof (current u head (word_at u (head+8)) NZ) as First.
      rewrite (proj2 (Word _ _ First)). exact First.
    - rewrite (proj1 (Word _ _ IH)) in NZ. pose proof (parent _ _ _ _ _ IH NZ) as Next.
      rewrite (proj1 (Word _ _ IH)), (proj2 (Word _ _ Next)). exact Next. }
  intros p o Path. destruct (Old _ _ (Lift _ _ Path)) as (Above & Away & Listed & Node).
  split; [exact Above|]. split; [exact Away|]. split; [|rewrite (proj1 (Word _ _ (Lift _ _ Path))); exact Node].
  replace (word_at v o) with (word_at u o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I. apply Meta.
  right. left. exists o,(word_at u o). split; [exact Listed|left; lia].
Qed.

(** The helper borrows the stack above its arguments. Its only
    writable word there lies below the return address. The instruction
    that restores the origin writes that same word. *)
Theorem poll_callers w md rt c s rc cs ls u t origin :
  let v := restore (rc_cx rc) t origin in let outer := call_machine c in
  ready w md c -> honest w rt -> valid_call w poll_helper u -> borrows w c poll_helper u ->
  call_helper rt poll_helper u = Some t -> chain md outer cs s u ls ->
  Forall2 (SelectSuspended.caller md rt u) cs ls -> callers_linked w outer s u ->
  frame rc s u -> rc_framed rc = true -> tls u = tls s -> top u <> 0 ->
  limit outer <= stack u -> stack u <= top u -> top u + 16 <= stack s ->
  (stack outer + 8 <= tls outer \/ tls outer + 24 <= stack u) ->
  effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) u = top u + 8 ->
  Forall2 (SelectSuspended.caller md rt v) cs ls /\ callers_linked w outer s v.
Proof.
  intros v outer Ready H Valid Loan Call Chain Callers Links Frame Framed Thread NZ Bound Low High Sep Addr.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Above & _ & TLS).
  destruct (borrowed_ok _ _ H _ poll_helper _ _ Valid Loan Call) as (_ & Keep & _ & _ & Meta & Frames & _).
  destruct (poll_ok _ _ H (SelectFootprint.plain (fun _ => False)) _ _ Valid Call) as [Conv _].
  destruct (restore_call (rc_cx rc) _ _ origin Conv Addr ltac:(change (top u + 16 <= tls u + 16 \/ tls u + 24 <= top u + 8); lia)) as [Eq _].
  assert (Same : forall x, x < top u + 8 \/ top u + 16 <= x -> bytes v x = bytes t x).
  { intros x X. unfold v,restore. rewrite Eq. apply write_bytes_outside.
    change (x < top u + 8 \/ top u + 8 + 8 <= x). lia. }
  split.
  - eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|]. intros x X. rewrite Same by lia.
    apply Keep; [apply lent_stack; fold outer; unfold stack_slack; lia|fold outer; lia|].
    change (stack u + 0 <= x /\ (x < top u + 8 \/ top u + 8 + 8 <= x) /\ True). intuition lia.
  - eapply poll_links; try eassumption; [|intros; apply Same; lia].
    intros x M. destruct (Meta x M) as [Bytes Map]. split; [|exact Map].
    pose proof (proj2 (proj2 (initial_origins _ _ _ Ready)) x M) as [_ Away].
    unfold reserved,stack_slack in Away. fold outer in Away. now rewrite Same by lia.
Qed.
