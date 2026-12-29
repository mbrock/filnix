(** The adapter puts the caller's RBX between two return addresses.
    The body receives the thread pointer in RBX. The collector sees
    the caller's frame directly because the adapter adds no link. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectAdapterFrame.
Import ListNotations.
Local Open Scope Z_scope.

Theorem adapter_chain md c cs parent before links lf pd pl rc u addr pop :
  let outer := call_machine c in let sy := Abi.module_symbols md in let f := lf_fn lf in
  let entry := push_address u addr in
  chain md outer cs parent before links -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc parent (lf_store lf) before ->
  inline_space c -> limit outer - stack_slack <= stack u - 8 ->
  0 <= pop <= 480 -> pop mod 16 = 0 ->
  stack before <= stack parent -> 8 <= stack u -> stack u + pop = stack before - 16 -> tls u = tls parent ->
  (forall p, (p < stack u \/ stack before <= p) -> ~ cc outer p -> bytes u p = bytes before p) ->
  get_reg S64 RBP u = get_reg S64 RBP before -> get_reg S64 RBX u = tls parent ->
  read_at S64 (bytes u) (stack u+pop) = get_reg S64 RBX before ->
  (forall r, In r callee_saved_hregs -> r <> HRbx -> get_reg S64 (home_register r) u = get_reg S64 (home_register r) before) ->
  (stack outer + 8 <= tls parent \/ tls parent + 24 <= stack u - 8) ->
  read_at S64 (bytes before) (tls parent) = limit parent ->
  (forall a, private_word rc parent a -> stack before <= a /\ a <= stack parent) ->
  (rc_framed rc = true -> frame_link rc parent <> 0 /\ frame_link rc parent <> tls parent + 16) ->
  adapter_link md outer cs parent before links rc entry pop /\
  chain md outer ((lf,pd)::cs) entry entry (if rc_framed rc then frame_link rc parent :: links else links).
Proof.
  intros outer sy f entry Chain Plan Ctx State Space Low Size Align Range SP Pos TLS Bytes BP BX Saved Regs Apart Limit Slots Link.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & _ & Thread).
  assert (Small : wrap S64 (stack u - 8) = stack u - 8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Floor : stack entry = stack u - 8) by (apply pushed_stack; lia).
  assert (Same : forall p, (p < stack u - 8 \/ stack before <= p) -> ~ cc outer p -> bytes entry p = bytes before p).
  { intros p Outside Away. rewrite <- (Bytes p ltac:(lia) Away). unfold entry,push_address. rewrite Small.
    apply write_bytes_outside. cbn. lia. }
  assert (Above : forall p, stack before <= p < stack outer + 8 -> bytes entry p = bytes before p).
  { intros p Bound. apply Same; [lia|]. intro Hit. apply (proj2 (proj2 Space p Hit)). fold outer. lia. }
  assert (Parents : chain md outer cs parent entry links) by (eapply chain_above; [exact Chain|intros; apply Above; lia]).
  assert (Private : SelectRep.intact rc parent before entry) by (intros p H i Hi; specialize (Slots p H); apply Above; lia).
  assert (Top : top_link parent entry = top_link parent before).
  { apply read_at_agree. intros i Hi. change (0 <= i < 8) in Hi. apply Same; [lia|unfold cc,cc_at; lia]. }
  split.
  - split.
    + split; [exact Parents|]. split; [exact Private|]. split.
      { change (stack entry + 8 <= stack parent /\ stack entry + 8 <= stack before). lia. }
      split; [exact Above|]. split; [exact Slots|]. split; [exact TLS|]. split; [exact Top|].
      split; [exact BP|]. intros r R. destruct R as [<-|[<-|[<-|[<-|[<-|[]]]]]].
      * change (get_reg S64 RBX (set_reg S64 RBX (get_reg S64 RBX before) entry) = get_reg S64 RBX before).
        rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
      * exact (Regs HR12 ltac:(cbn; auto) ltac:(discriminate)).
      * exact (Regs HR13 ltac:(cbn; auto) ltac:(discriminate)).
      * exact (Regs HR14 ltac:(cbn; auto) ltac:(discriminate)).
      * exact (Regs HR15 ltac:(cbn; auto 6) ltac:(discriminate)).
    + split; [exact Size|]. split; [exact Align|]. split; [lia|]. split; [exact BX|].
      rewrite Floor. replace (stack u-8+pop+8) with (stack u+pop) by lia.
      unfold entry,push_address. rewrite Small. cbn [bytes set_reg set_bytes].
      rewrite read_write_at_apart; [exact Saved|cbn; lia].
  - eapply chain_cons with (before:=before) (pl:=pl) (parent:=parent); try eassumption; try lia; try solve [intros; reflexivity].
    + unfold limit at 1. rewrite pushed_tls,TLS,<- Limit. apply read_at_agree. intros i Hi. change (0 <= i < 8) in Hi.
      apply Same; [lia|unfold cc,cc_at; lia].
    + left. split; [exact BP|]. intros r R. destruct R as [<-|Other].
      * right. rewrite <- Pos. auto with zarith.
      * left. apply Regs; [now right|intros ->; cbn in Other; intuition discriminate].
Qed.
