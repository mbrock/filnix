(** The collector must still be able to scan the stack when a thread
    resumes. We show that restoring the caller's [[origin]] after a
    slow [[poll]] leaves every ordinary slot untouched. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Amd64File Amd64Poll Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectStack SelectReturn SelectRetained SelectInv SelectMap SelectMapStack SelectMapKeep SelectMapHelper SelectPoll.
Local Open Scope Z_scope.
From Backend Require Import SelectMapPoll.
From Backend Require BufferedAccess BufferedBase FixedSender BufferedScan PacketTransfer SelectAuxKeep.

(** Restoring the origin changes one word outside the scanned slots. *)
Lemma slow_map w md os rt (a : addresses rt (output_lines os)) c inner s l u K ro arrays pl rc ls next loc flags t origin :
  let base := call_machine c in let f := lf_fn (lc_frame l) in
  let arg := set_reg S64 RSI loc (tested u (tls base) flags) in let v := restore (rc_cx rc) t origin in
  validated md -> BufferedAccess.setup w md c inner -> honest w rt -> FixedSender.backed c u -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  active_frame w md os a inner s l u -> retained_on w md c l u K ro arrays -> mapped_slots w base K (lc_mem l) u ->
  chain md (call_machine inner) (lc_callers l) s u ls -> frame rc s u -> rc_framed rc = true ->
  valid_call w poll_helper arg -> borrows w (PacketTransfer.physical c) poll_helper arg -> call_helper rt poll_helper arg = Some t ->
  limit base <= stack arg <= stack base -> top arg <> 0 ->
  effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) arg = top arg+8 -> top arg+8+8 <= stack s ->
  (stack base+8 <= tls base \/ tls base+24 <= stack arg) ->
  metadata_kept w u v -> FixedSender.backed c v -> lf_fn (lc_frame next) = f -> active_frame w md os a inner s next v ->
  mapped_slots w base K (lc_mem l) v.
Proof.
  intros base f arg v Valid Setup H Back Fn Plan Ctx State Heap Scanned Chain Frame Framed Call Loan Run Range NZ Addr High Sep Meta Map Eq After.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & _ & Saved & _).
  fold base in Below,T,Saved.
  destruct (argument_top base u flags loc) as [Thread Top]. fold arg in Thread,Top.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Limit & _ & TLS).
  assert (Link : top_link base u = frame_link rc s).
  { unfold top_link. rewrite <- T,<- TLS. fold (top_link s u). now rewrite (frame_top _ _ _ Frame),Framed. }
  assert (Low : stack arg <= top arg).
  { change (stack u <= top arg). rewrite Top,Link,(proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed)). unfold frame_link,at_slot. lia. }
  destruct (borrowed_ok _ _ H _ poll_helper _ _ Call Loan Run) as (_ & _ & _ & _ & _ & Storage & _).
  destruct (poll_ok _ _ H K _ _ Call Run) as [Conv _].
  destruct (restore_call (rc_cx rc) _ _ origin Conv Addr ltac:(change (top arg+16 <= tls arg+16 \/ tls arg+24 <= top arg+8); lia)) as [Store _].
  pose proof (linked_origins _ _ H) as Origins.
  pose proof (proj1 (BufferedScan.active_shape_access _ _ _ _ a inner c s l u K ro arrays Valid Setup Origins Back Fn State Heap (proj1 Scanned))) as Shape.
  eapply (resume_map_by w md os rt a c inner s l u v K ro arrays pl rc next K Preserve Origins T Shape Fn Plan Ctx Framed State Heap Scanned);
    [|exact Meta| | | |exact Eq|exact After|auto|auto].
  - unfold helper_prefix. cbn zeta. fold base.
    assert (SP : stack u = stack arg) by reflexivity. split; [lia|]. split; [lia|]. split; [lia|].
    exists ls. pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Prefix.
    rewrite Framed in Prefix. unfold top_link in Prefix,Saved. rewrite TLS,T,Saved in Prefix. exact Prefix.
  - assert (Same : top_link (call_machine inner) u = top_link base u) by (unfold top_link; now rewrite T).
    fold base. rewrite <- Same. apply (restore_rows w inner s u arg t rc origin (links _ _ _ _ _ _ _ _ State) Frame Framed
      (eq_trans Same Link) eq_refl eq_refl); rewrite ?Same.
    + lia.
    + lia.
    + unfold frame_storage. rewrite T. exact Storage.
    + now rewrite <- Top.
  - apply (BufferedScan.stack_word_access w md c _ _ Ready Map); unfold stack_slack; fold base; lia.
  - fold base. intros p o Path Above Listed q Cell Away.
    assert (Hi : top arg <= p).
    { rewrite Top. apply split_chain in Path; [|lia]. destruct Path as [[-> _]|Old]; [lia|].
      assert (Prev : word_at u (top_link base u) = top_link s s) by (rewrite Link; exact (frame_parent _ _ _ Frame Framed)).
      unfold prior_origin in Old. rewrite Prev in Old.
      pose proof (proj1 (links _ _ _ _ _ _ _ _ State _ _ Old)). lia. }
    assert (Lo : top arg+16 <= q) by (eapply storage_floor; [| |exact Cell]; lia).
    assert (Before : aux_storage arg (stack arg) p o q).
    { destruct Cell as (i & I & Good & Q). exists i. split; [exact I|]. split; [|exact Q].
      eapply SelectAuxKeep.lower_floor; [|exact Good]. lia. }
    assert (ArgPath : frame_chain arg (top_link base u) (word_at u (top_link base u+8)) p o).
    { clear Hi Cell Above Listed Before. induction Path as [N|r a' Past IH N]; [now constructor|].
      exact (parent _ _ _ _ _ IH N). }
    destruct (proj2 Storage p o ArgPath Above Listed q Before Away) as [Word Read].
    unfold v,restore,same_word. rewrite Store. split; [|exact Read].
    unfold word_at. cbn [bytes set_bytes]. rewrite read_write_at_apart; [exact Word|].
    change (q+8 <= top arg+8 \/ top arg+8+8 <= q). lia.
Qed.
