(** Reading back an address and a [[lower]] is not enough if unlinking
    the frame changed the header at that lower. We protect the headers
    named by the source tuple and read the result in the returned state. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64AllocatedHome
  Amd64Frame Amd64Procedure SelectTerms SelectRep SelectFootprint SelectBuffer
  SelectBufferLoad SelectBufferStore SelectBufferTyped SelectBufferPop SelectBufferLeave.
From Backend Require SelectStoreHeap SetjmpExit SetjmpResult ResultRow ResultArea SelectReturn SelectCrossHeap
  Located SelectRetained SelectStack SelectBufferWrapped.
Import ListNotations.
Local Open Scope Z_scope.
Module W := SelectBufferWrapped.

Definition header rc c lw := rc_framed rc = true ->
  forall x, lw-16 <= x < lw -> off_top (entry c) x.
Definition headers rc c (ks : list class) (zs : list Z) := match ks,zs with
  | [P;P],[_;a;_;b] => header rc c a /\ header rc c b
  | [P;L],[_;a;_] | [L;P],[_;_;a] => header rc c a
  | _,_ => False end.
Definition protected_words T K ro m c n u rt rc ws o ks zs :=
  fn_ret (call_function c) = RTuple ks /\ encoding T K ro m c n u ks o zs /\
  Forall2 (source_at rt rc u) ws zs /\ headers rc c ks zs.
Definition protected T K ro m c n u rt rc ws o := exists ks zs,
  protected_words T K ro m c n u rt rc ws o ks zs.

Lemma carry T K ro m c n u rc t p lw : mapped t = mapped u ->
  (forall x, ~ area c n x -> (rc_framed rc = true -> off_top (entry c) x) -> bytes t x = bytes u x) ->
  carries T K ro m c n u p lw -> header rc c lw -> carries T K ro m c n t p lw.
Proof.
  intros Map Out (Low & Away & Name) Header. split; [|now split].
  eapply SelectStoreHeap.lower_same; [reflexivity|exact Map| |exact Low].
  intros x X. apply Out; [now apply Away|intro F; now apply Header].
Qed.

Lemma words_kept lend t v zs a b : deposited lend t a zs ->
  (forall x, a <= x < b -> bytes v x = bytes t x) ->
  a + 8*Z.of_nat (List.length zs) <= b -> deposited lend v a zs.
Proof.
  revert a. induction zs as [|z zs IH]; intros a Done Same Len; [exact I|].
  cbn [List.length] in Len. rewrite Nat2Z.inj_succ in Len. destruct Done as (Grant & Word & More).
  split; [exact Grant|]. split.
  - rewrite <- Word. apply read_at_agree. intros i X. change (0 <= i < 8) in X. apply Same. lia.
  - apply IH; [exact More|intros x X; apply Same; lia|lia].
Qed.

(** The caller gets the same grant and the same mapping. The only
    byte changes outside the loan can be in the runtime's top word. *)
Definition delivered T K ro m c n u rc lend t o :=
  mapped t = mapped u /\ read_at S8 (bytes t) (base c) = 0 /\ payload T K ro m c n t o /\
  (forall x, area c n x -> lend x /\ mapped t x = true) /\
  (forall x, ~ area c n x -> (rc_framed rc = true -> off_top (entry c) x) -> bytes t x = bytes u x).

(** The entry shift changes neither the stack pointer nor a register
    home. We can therefore use the original call's saves at the shifted
    entry. The ordinary frame invariant gives the same facts at exit. *)
Lemma shifted_saves rc c v : ResultArea.held_saves rc (call_machine c) v ->
  ResultArea.held_saves rc (entry c) v.
Proof.
  intros [Cells Regs]. split.
  - intros r d I. specialize (Cells r d I). destruct r; exact Cells.
  - intros r I Miss. specialize (Regs r I Miss). destruct r; exact Regs.
Qed.

Lemma frame_saves rc s v : frame rc s v -> ResultArea.held_saves rc s v.
Proof.
  intros (_ & _ & _ & Regs & Words). split; [|exact Regs].
  intros r d I. apply Words. right; right; right; left. exists r,d. auto.
Qed.

(** The loan is above this callee's stack, but below the outer
    caller's stack. We use the outer call's private heap at the return
    point, with the memory and [[aux]] arrays left by the body. *)
Definition replies T K ro m c n u rc t o := let s := entry c in
  ResultArea.held_saves rc s u -> (rc_framed rc = false -> top_link s u = top_link s s) ->
  forall outer arrays, tls s = tls outer -> limit s = limit outer ->
  (forall x, area c n x -> x < stack outer) -> private_heap outer K m ro arrays u ->
  reply T K ro m c n (SelectReturn.caller_pc s) t o.

Lemma complete T K ro m c n u rc lend t o : let s := entry c in
  SelectReturn.exit_area rc s u -> (forall x, area c n x -> stack s + 8 <= x) ->
  stack t = wrap S64 (stack s + 8) -> get_reg S64 RBP t = get_reg S64 RBP s ->
  delivered T K ro m c n u rc lend t o -> (ResultArea.held_saves rc s u -> restores s t) ->
  ((rc_framed rc = false -> top_link s u = top_link s s) -> top_link s t = top_link s s) ->
  replies T K ro m c n u rc t o.
Proof.
  intros s Area Above Sp B (Map & Flag & Payload & Grant & Out) Saves Link
    Held Flat outer arrays Th Lim Upper Heap.
  fold s in Th,Lim.
  assert (After : heap_on K m ro arrays t).
  { apply Heap; [exact Map|]. intros x X. split; [|now rewrite Map]. apply Out.
    - intro A. apply X. left. pose proof (Above _ A). pose proof (Upper _ A).
      pose proof (SelectReturn.exit_limit _ _ _ Area). pose proof (SelectReturn.exit_nonneg _ _ _ Area).
      unfold at_slot,stack_slack in *. lia.
    - intro. unfold off_top. fold s. rewrite Th. lia. }
  split; [exact (SelectCrossHeap.same_arrays _ _ _ _ _ _ After After)|].
  split; [intros x X; exact (proj2 (Grant x X))|]. split; [exact Flag|]. split; [exact Payload|].
  split; [reflexivity|]. split; [exact Sp|]. split; [exact B|]. split; [exact (Saves Held)|exact (Link Flat)].
Qed.

(** The source view names slots with an ordinary integer. The actual
    machine needs only the same register bits, bytes and mapping. *)
Theorem returned_from md sy pl block ws T K ro m c n u src lend rt hs rc o from next ks zs :
  W.same src u ->
  valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> pl_return pl = Buffer n ->
  In block (pl_blocks pl) -> pb_jump block = PReturnBuffer ws ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs src RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) src ->
  protected_words T K ro m c n src rt rc ws o ks zs ->
  let s := entry c in SelectReturn.exit_area rc s u ->
  read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = SelectReturn.caller_pc s -> apart rc s u (area c n) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u =
    Some (Returned (SelectReturn.caller_pc s),t,events) /\ stack t = wrap S64 (stack s + 8) /\
    get_reg S64 RBP t = get_reg S64 RBP s /\ delivered T K ro m c n u rc lend t o /\
    deposited lend t (base c+8) zs /\
    (ResultArea.held_saves rc s u -> restores s t) /\ replies T K ro m c n u rc t o.
Proof.
  intros View V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Frame (Ret & E & Words & Headers)
    s Area Old Back Apart.
  destruct (ResultRow.row_in_plan _ _ _ _ _ _ V M Low Block Row)
    as (ks' & n' & v1 & v2 & Signature & Large & R & Code).
  rewrite Ret in Signature. injection Signature as <-. rewrite Protocol in R. injection R as <-.
  assert (Bound : 0 <= n <= 4) by (destruct Large as [H|[H|[H|[]]]]; injection H as _ <-; lia).
  assert (Len : Z.of_nat (List.length ws) = n) by (rewrite Code; exact (proj2 (ResultRow.row_made _ _ v1 v2 Large))).
  assert (Count : Z.of_nat (List.length zs) = n) by (apply Forall2_length in Words; now rewrite <- Words).
  destruct (W.execute_from rt hs rc lend c n u src ws zs View Layout Fits Loan Cell Map Bp Frame Bound Count Words)
    as (Shared & v & Run & Bv & Mv & Homes & _ & Flag & Done & Outside).
  assert (Above : forall x, area c n x -> stack s + 8 <= x).
  { intros x X. pose proof (placement _ _ _ Loan). pose proof (proj1 (ResultArea.packet_range n (incoming_words c))).
    unfold area,SetjmpResult.space in X. unfold s. lia. }
  assert (BP : get_reg S64 RBP u = stack s - 8).
  { rewrite <- (W.bits _ _ View). unfold get_reg. rewrite Bp. apply wrap_small. pose proof (SelectReturn.exit_low _ _ _ Area).
    pose proof (SelectReturn.exit_nonneg _ _ _ Area). pose proof (get_reg_range S64 RSP s) as Sp. fold (stack s) in Sp. fold s. lia. }
  assert (Keep : forall x, ~ area c n x -> bytes v x = bytes u x).
  { intros x X. unfold area,SetjmpResult.space in X. apply Outside; lia. }
  destruct (finish rt hs rc from next ws s u v _ Shared Run Area BP Old Back Apart Above Keep
    Mv Bv Homes) as (t & ev & Go & Sp & B & Mt & Same & Saves & Top).
  assert (Inside : forall x, area c n x -> bytes t x = bytes v x).
  { intros x X. apply Same. intro F. exact (proj1 (proj2 (Apart F)) x X). }
  assert (Out : forall x, ~ area c n x -> (rc_framed rc = true -> off_top s x) -> bytes t x = bytes u x).
  { intros x X H. now rewrite Same,Keep. }
  assert (Link : (rc_framed rc = false -> top_link s u = top_link s s) -> top_link s t = top_link s s).
  { intro Flat. rewrite Top. destruct (rc_framed rc); [reflexivity|]. rewrite <- (Flat eq_refl).
    apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Keep. intro X.
    apply (proj2 (readable _ _ _ Loan _ (conj (Above _ X) (proj2 X)))). right; left. fold s. lia. }
  exists t,ev. split; [exact Go|]. split; [exact Sp|]. split; [exact B|].
  assert (Exact : deposited lend t (base c+8) zs).
  { eapply words_kept with (b:=base c+8+8*n); [exact Done| |lia].
    intros x X. apply Inside. unfold area,SetjmpResult.space. lia. }
  enough (DoneAtRet : delivered T K ro m c n u rc lend t o).
  { split; [exact DoneAtRet|]. split; [exact Exact|]. split; [exact Saves|]. exact (complete _ _ _ _ _ _ _ _ _ _ _ Area Above Sp B DoneAtRet Saves Link). }
  split; [exact Mt|]. split.
  - rewrite <- Flag. apply read_at_agree. intros i I. change (0 <= i < 1) in I.
    apply Inside. unfold area,SetjmpResult.space. lia.
  - split; [|split; [intros x X; rewrite Mt; split; [exact (granted _ _ _ Loan x X)|now apply Map]|exact Out]].
    assert (Et : encoding T K ro m c n t ks o zs).
    { rewrite <- (W.maps _ _ View) in Mt. rewrite <- (W.memory _ _ View) in Out.
      destruct E; cbn [headers] in Headers; constructor; eapply carry; eauto; tauto. }
    exact (read_back T K ro m c n t ks o zs t lend Ret Large Et eq_refl (fun _ _ => eq_refl) Exact).
Qed.

Theorem returned md sy pl block ws T K ro m c n u lend rt hs rc o from next :
  valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> pl_return pl = Buffer n ->
  In block (pl_blocks pl) -> pb_jump block = PReturnBuffer ws ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc (entry c) u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack (entry c) - 8 -> frame_placed (rc_cx rc) u ->
  protected T K ro m c n u rt rc ws o ->
  let s := entry c in SelectReturn.exit_area rc s u ->
  read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = SelectReturn.caller_pc s -> apart rc s u (area c n) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u =
    Some (Returned (SelectReturn.caller_pc s),t,events) /\ stack t = wrap S64 (stack s + 8) /\
    get_reg S64 RBP t = get_reg S64 RBP s /\ delivered T K ro m c n u rc lend t o /\
    (ResultArea.held_saves rc s u -> restores s t) /\ replies T K ro m c n u rc t o.
Proof.
  intros V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Frame (ks & zs & P) s Area Old Back Apart.
  destruct (returned_from md sy pl block ws T K ro m c n u u lend rt hs rc o from next ks zs
    ltac:(constructor; reflexivity) V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Frame P Area Old Back Apart)
    as (t & ev & Go & Sp & B & Stores & _ & Rest).
  exists t,ev. do 4 (split; [assumption|]). exact Rest.
Qed.

(** At a located return the current configuration supplies the memory.
    The body can have allocated, freed or changed objects since entry. *)
Theorem located_from w md outer l arrays sy pl block ws T K ro c n u src lend rt hs rc o from next ks zs :
  W.same src u ->
  let s := entry c in let a := call_machine outer in let m := Located.lc_mem l in
  valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> pl_return pl = Buffer n ->
  In block (pl_blocks pl) -> pb_jump block = PReturnBuffer ws ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc s u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs src RBP = stack s - 8 -> frame_placed (rc_cx rc) src -> protected_words T K ro m c n src rt rc ws o ks zs ->
  SelectReturn.exit_area rc s u -> apart rc s u (area c n) ->
  frame rc s u -> SelectRetained.retained_on w md outer l u K ro arrays ->
  tls s = tls a -> limit s = limit a -> (forall x, area c n x -> x < stack a) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u =
    Some (Returned (SelectReturn.caller_pc s),t,events) /\ delivered T K ro m c n u rc lend t o /\
    deposited lend t (base c+8) zs /\ reply T K ro m c n (SelectReturn.caller_pc s) t o.
Proof.
  intros View s a m V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Placed Inputs Area Apart Frame State Th Lim Upper.
  pose proof Frame as (_ & _ & _ & _ & Words).
  destruct (returned_from md sy pl block ws T K ro m c n u src lend rt hs rc o from next ks zs View V M Low Protocol Block Row
    Layout Fits Loan Cell Map Bp Placed Inputs Area (Words _ _ (or_intror (or_introl (conj eq_refl eq_refl))))
    (Words _ _ (or_introl (conj eq_refl eq_refl))) Apart) as (t & ev & Go & _ & _ & Stores & Exact & _ & Reply).
  exists t,ev. split; [exact Go|]. split; [exact Stores|]. split; [exact Exact|].
  refine (Reply (frame_saves _ _ _ Frame) _ a arrays Th Lim Upper (SelectRetained.objects_at _ _ _ _ _ _ _ _ State)).
  intro F. fold s. rewrite (SelectStack.frame_top _ _ _ Frame),F. reflexivity.
Qed.

Theorem located_reply w md outer l arrays sy pl block ws T K ro c n u lend rt hs rc o from next :
  let s := entry c in let a := call_machine outer in let m := Located.lc_mem l in
  valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> pl_return pl = Buffer n ->
  In block (pl_blocks pl) -> pb_jump block = PReturnBuffer ws ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) ->
  loan lend c n -> SetjmpExit.returns_at rc s u (base c) ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack s - 8 -> frame_placed (rc_cx rc) u -> protected T K ro m c n u rt rc ws o ->
  SelectReturn.exit_area rc s u -> apart rc s u (area c n) ->
  frame rc s u -> SelectRetained.retained_on w md outer l u K ro arrays ->
  tls s = tls a -> limit s = limit a -> (forall x, area c n x -> x < stack a) ->
  exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer ws)) 0 None u =
    Some (Returned (SelectReturn.caller_pc s),t,events) /\ delivered T K ro m c n u rc lend t o /\
    reply T K ro m c n (SelectReturn.caller_pc s) t o.
Proof.
  intros s a m V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Placed (ks & zs & P) Area Apart Frame State Th Lim Upper.
  destruct (located_from w md outer l arrays sy pl block ws T K ro c n u u lend rt hs rc o from next ks zs
    ltac:(constructor; reflexivity) V M Low Protocol Block Row Layout Fits Loan Cell Map Bp Placed P Area Apart Frame State Th Lim Upper)
    as (t & ev & Go & Stores & _ & Reply).
  exists t,ev. auto.
Qed.
