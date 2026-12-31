(** The collector must still be able to scan the stack when a thread
    resumes. We show that restoring the caller's [[origin]] after a
    slow [[poll]] leaves every ordinary slot untouched. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64StaticUsesLines Amd64File Amd64Poll Amd64AuditCompiler Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectStack SelectReturn SelectRetained SelectInv SelectMap SelectMapStack SelectMapKeep SelectMapHelper SelectPoll.
From Backend Require SelectTrace SelectAuxKeep.
Local Open Scope Z_scope.

Lemma argument_top base u h loc :
  let v := set_reg S64 RSI loc (tested u (tls base) h) in
  tls v = tls base /\ top v = top_link base u.
Proof.
  intro v. assert (Thread : tls v = tls base).
  { change (get_reg S64 RDI (set_reg S64 RDI (tls base) u) = tls base).
    rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  split; [exact Thread|]. change (top_link v v = top_link base u). unfold top_link. now rewrite Thread.
Qed.

Lemma restore_rows w c s u arg t rc origin :
  let base := call_machine c in let h := top_link base u in
  callers_linked w base s u -> frame rc s u -> rc_framed rc = true -> h = frame_link rc s ->
  bytes arg = bytes u -> mapped arg = mapped u -> stack arg <= h -> h+16 <= stack s ->
  frame_storage w c poll_helper arg t -> effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) t = h+8 ->
  row_storage w u (restore (rc_cx rc) t origin) h (word_at u (h+8)).
Proof.
  intros base h Old Frame Framed Head B M Low High Storage Addr p o Link.
  assert (Path : frame_chain arg h (word_at u (h+8)) p o).
  { induction Link as [NZ|q r Path IH NZ]; [now constructor|].
    pose proof (parent _ _ _ _ _ IH ltac:(unfold word_at; rewrite B; exact NZ)) as Next.
    unfold word_at in Next. now rewrite B in Next. }
  assert (Place : p = h \/ h+16 <= p).
  { apply split_chain in Link; [|clear Path; induction Link; assumption].
    destruct Link as [[Eq _]|Earlier]; [now left|].
    assert (Prev : word_at u h = top_link s s) by (rewrite Head; exact (frame_parent _ _ _ Frame Framed)).
    unfold prior_origin in Earlier. rewrite Prev in Earlier. pose proof (proj1 (Old _ _ Earlier)). lia. }
  unfold frame_storage in Storage.
  assert (Eq : word_at arg (tls (call_machine c) + thread_top_frame) = h) by (unfold word_at; now rewrite B).
  rewrite Eq in Storage. destruct (proj1 Storage _ _ _ Path ltac:(lia)) as (Next & Saved & Slots).
  assert (Keep : forall x, x+8 <= h+8 \/ h+16 <= x -> same_word arg t x -> same_word u (restore (rc_cx rc) t origin) x).
  { intros x Apart [Word Map]. unfold restore,same_word. rewrite Addr. split.
    - unfold word_at in Word |- *. cbn [bytes set_bytes]. rewrite read_write_at_apart; [now rewrite Word,B|].
      change (x+8 <= h+8 \/ h+8+8 <= x). lia.
    - unfold accessible in *. now rewrite <- M. }
  split; [apply Keep; [lia|exact Next]|]. split.
  - intro Ne. apply Keep; [lia|apply Saved; now left].
  - intros Listed i I. apply Keep; [unfold ordinary in I; lia|]. apply Slots; unfold ordinary,word_at in *; now rewrite B.
Qed.

(** A poll does not move the frame. We use the old frame pointer to
    locate the write and the new one to recover the saved origin. *)
Lemma slow_map w md os rt (a : addresses rt (output_lines os)) c s l u K ro arrays pl rc ls next loc flags t origin :
  let base := call_machine c in let f := lf_fn (lc_frame l) in
  let arg := set_reg S64 RSI loc (tested u (tls base) flags) in let v := restore (rc_cx rc) t origin in
  validated md -> ready w md c -> honest w rt -> backed c u -> In (IFunc f) md ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  active_frame w md os a c s l u -> retained_on w md c l u K ro arrays -> mapped_slots w base K (lc_mem l) u ->
  chain md base (lc_callers l) s u ls -> frame rc s u -> rc_framed rc = true ->
  valid_call w poll_helper arg -> borrows w c poll_helper arg -> call_helper rt poll_helper arg = Some t ->
  limit base <= stack arg <= stack base -> top arg <> 0 ->
  effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) arg = top arg+8 -> top arg+8+8 <= stack s ->
  (stack base+8 <= tls base \/ tls base+24 <= stack arg) ->
  metadata_kept w u v -> backed c v -> lf_fn (lc_frame next) = f -> active_frame w md os a c s next v ->
  mapped_slots w base K (lc_mem l) v.
Proof.
  intros base f arg v Valid Ready H Back Fn Plan Ctx State Heap Scanned Chain Frame Framed Call Loan Run Range NZ Addr High Sep Meta Map Eq After.
  destruct (argument_top base u flags loc) as [Thread Top]. fold arg in Thread,Top.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Limit & _ & TLS).
  assert (Link : top_link base u = frame_link rc s).
  { unfold top_link. rewrite <- TLS. fold (top_link s u). now rewrite (frame_top _ _ _ Frame),Framed. }
  assert (Low : stack arg <= top arg).
  { change (stack u <= top arg). rewrite Top,Link,(proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed)). unfold frame_link,at_slot. lia. }
  destruct (borrowed_ok _ _ H _ poll_helper _ _ Call Loan Run) as (_ & _ & _ & _ & _ & Storage & _).
  destruct (poll_ok _ _ H K _ _ Call Run) as [Conv _].
  destruct (restore_call (rc_cx rc) _ _ origin Conv Addr ltac:(change (top arg+16 <= tls arg+16 \/ tls arg+24 <= top arg+8); lia)) as [Store _].
  eapply (resume_map w md os rt a c s l u v K ro arrays pl rc next K Valid Ready (linked_origins _ _ H) Back Fn Plan Ctx Framed State Heap Scanned);
    [|exact Meta| | | |exact Eq|exact After|auto|auto].
  - unfold helper_prefix. cbn zeta. fold base.
    assert (SP : stack u = stack arg) by reflexivity. split; [lia|]. split; [lia|]. split; [lia|].
    exists ls. pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Prefix.
    rewrite Framed in Prefix. unfold top_link in Prefix. rewrite TLS in Prefix. exact Prefix.
  - apply (restore_rows w c s u arg t rc origin (links _ _ _ _ _ _ _ _ State) Frame Framed Link eq_refl eq_refl);
      [fold base; lia|fold base; lia|exact Storage|fold base; now rewrite <- Top].
  - apply (SelectTrace.stack_word w md c _ _ Ready Map); unfold stack_slack; fold base; lia.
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
