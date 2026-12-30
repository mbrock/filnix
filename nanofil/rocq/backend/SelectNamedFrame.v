(** The adapter pushes the body's return address below its own saved
    registers. We show that the stack still reaches the caller's
    stack map and that its older [[root|roots]] survive the call. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectInv
  SelectPacket SelectMap SelectRuntime SelectRetained SelectVariadicSave SelectPromotion SelectPromotionRoots
  SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotStage SelectSnapshotPredict SelectSnapshotFrame SelectThunkChain SelectImportFrame
  SelectAdapterResume SelectAdapterExit.
Import ListNotations.
Local Open Scope Z_scope.

Lemma frame w md c parent before cs lf pd ls pl rc entry mid u v y body addr k h ws zs outgoing alloc :
  let s := call_machine c in let t := push_address (prepared y body) addr in let f := lf_fn lf in
  let sy := Abi.module_symbols md in
  ready w md c -> backed c u -> borrowed_storage w c helper u v -> thread_call 0 None u v ->
  tls u = tls s -> limit u = limit s -> get_reg S64 RBX u = tls s ->
  (k <= 64)%nat -> 504 <= stack u <= stack s -> limit s - stack_slack <= stack u - 504 -> stack u mod 16 = 0 ->
  stack h = stack v - pop k -> mapped h = mapped v ->
  (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
  (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
  length ws = length zs -> bare y = fill bank ws zs h ->
  suspended md s cs parent before ls rc entry entry -> stack entry + 8 + outgoing = stack before ->
  stack mid + 32 + alloc = stack entry -> 0 <= outgoing -> 0 <= alloc -> outgoing + alloc + 64 <= 1072 ->
  thunk_saves entry mid -> protected mid u -> get_reg S64 RBX mid = tls s ->
  top_link s u = top_link entry entry -> top_link s v = top_link s u ->
  (forall p, stack entry <= p < stack s+8 -> bytes u p = bytes entry p) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectRep.body (function_placement sy f) rc parent (lf_store lf) before -> rc_framed rc = true ->
  frame_link rc parent <> 0 -> frame_link rc parent <> tls parent+16 ->
  thunk_link md s cs parent before ls rc entry mid t outgoing alloc (pop k) /\
  chain md s ((lf,pd)::cs) t t (frame_link rc parent::ls) /\ stack t + 8 + pop k = stack u /\
  stack t mod 16 = 8 /\ limit t = limit s /\ top_link s t = top_link s v /\
  (forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p) /\
  mapped t = mapped v /\ private_change s v t /\ (forall p, stack u <= p -> bytes t p = bytes v p).
Proof.
  intros s t f sy Ready Back Borrow Call TLS Limit BX Fit Range Floor Align SP Map Same Keep Len Image Saved Send Adapter
    Out Size Room Saves Protect Reg Head Top Old Plan Ctx Body Framed NZ Apart.
  destruct (pushed w md c u v y body addr k h ws zs Ready Back Borrow Call TLS Limit BX Fit Range Floor SP Map Same Keep Len Image)
    as (Low & Pos & Thread & Bound & End & R & High & Above & Pages & Change & Bytes).
  fold t in Pos,Bound,End,R,High,Above,Pages,Change,Bytes.
  fold s in Thread,Bound,End,R,Above,Change.
  pose proof Saved as (Chain & _ & Order & _ & _ & Parent & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Height & _ & Thread').
  assert (Drop : 0 <= pop k <= 496 /\ pop k mod 16 = 0) by (pose proof (pop_size k Fit); lia).
  assert (Eq : top_link parent t = top_link parent entry).
  { unfold top_link in *. now rewrite Thread',End,Top,Head,Parent,Thread'. }
  pose proof (link md s cs parent before ls rc entry mid u t outgoing alloc (pop k) Saved ltac:(lia) Send Adapter
    Out Size Room Drop Saves Protect ltac:(congruence) Pos Eq ltac:(congruence) High Above Old) as Link.
  split; [exact Link|]. split.
  - exact (chain_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Plan Ctx Body Framed NZ Apart Low
      (eq_trans Thread (eq_sym Thread')) (eq_trans Bound (eq_sym (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain)))))).
  - split; [exact Pos|]. split.
    + replace (stack t) with (stack u - 8 - pop k) by lia.
      rewrite Zminus_mod,(Zminus_mod (stack u) 8),Align,(proj2 Drop). reflexivity.
    + split; [exact Bound|]. split; [exact End|]. split; [|tauto].
      intros p P. pose proof (proj1 Protect). rewrite (proj1 (Above p ltac:(lia))). now apply Old.
Qed.

(** When the caller uses a function pointer, it calls the adapter
    directly. The body therefore returns through just one set of
    saved registers. The collector still sees the caller's frame. *)
Lemma promoted_chain md s cs parent before ls rc entry u z addr drop lf pd pl :
  let t := push_address z addr in let sy := Abi.module_symbols md in let f := lf_fn lf in
  suspended md s cs parent before ls rc entry entry -> stack entry + 8 = stack before ->
  protected entry u -> 8 <= stack z -> stack t + 8 + drop = stack u ->
  0 <= drop <= 496 -> drop mod 16 = 0 -> tls z = tls s -> limit t = limit s ->
  top_link s t = top_link entry entry -> get_reg S64 RBX t = tls s ->
  (forall r, In r [RBP;R14;R15] -> get_reg S64 r t = get_reg S64 r u) ->
  (forall p, stack u <= p < stack s+8 -> bytes t p = bytes u p) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectRep.body (function_placement sy f) rc parent (lf_store lf) before -> rc_framed rc = true ->
  frame_link rc parent <> 0 -> frame_link rc parent <> tls parent+16 ->
  saved_link md s cs parent before ls rc t drop true /\
  chain md s ((lf,pd)::cs) t t (frame_link rc parent::ls) /\
  forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p.
Proof.
  intros t sy f (Tail & Old & Order & Above & Slots & TLS & Top & BP & Regs) Send
    (SP & _ & Same & Save13 & Save12 & SaveBX & Kept) Low Pos Size Align Thread Bound Head BX High Keep Plan Ctx Body Framed NZ Away.
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (Height & Limit & Parent).
  assert (Floor : stack t = stack z - 8) by (apply pushed_stack; lia).
  assert (Older : forall p, stack entry <= p < stack s+8 -> bytes t p = bytes entry p).
  { intros p P. rewrite Keep,Same by lia. reflexivity. }
  assert (Words : forall p, stack u <= p <= stack entry-8 -> read_at S64 (bytes t) p = read_at S64 (bytes u) p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Keep. lia. }
  assert (Base : get_reg S64 RBP t = get_reg S64 RBP before) by (rewrite High,Kept by (now left); exact BP).
  assert (Rest : forall r, In r [R14;R15] -> get_reg S64 r t = get_reg S64 r before).
  { intros r R. rewrite High,Kept by (now right). destruct R as [<-|[<-|[]]].
    - apply (Regs HR14). cbn; auto.
    - apply (Regs HR15). cbn; auto 6. }
  assert (SavedBX : read_at S64 (bytes t) (stack before-16) = get_reg S64 RBX before).
  { rewrite Words by lia. replace (stack before-16) with (stack entry-8) by lia. rewrite SaveBX. apply (Regs HRbx). now left. }
  assert (Saved12 : read_at S64 (bytes t) (stack before-24) = get_reg S64 R12 before).
  { rewrite Words by lia. replace (stack before-24) with (stack entry-16) by lia. rewrite Save12. apply (Regs HR12). cbn; auto. }
  assert (Saved13 : read_at S64 (bytes t) (stack before-32) = get_reg S64 R13 before).
  { rewrite Words by lia. replace (stack before-32) with (stack entry-24) by lia. rewrite Save13. apply (Regs HR13). cbn; auto. }
  assert (Parents : chain md s cs parent t ls) by (eapply chain_above; [exact Tail|intros; apply Older; lia]).
  assert (Private : SelectRep.intact rc parent before t).
  { intros p P i I. rewrite Older; [now apply Old|specialize (Slots p P); lia]. }
  assert (Link : top_link parent t = top_link parent before) by (rewrite <- Top; unfold top_link in *; now rewrite TLS,Parent in *).
  split.
  - unfold saved_link. cbn [save_size extra_words]. split.
    + split; [exact Parents|]. split; [exact Private|]. split.
      { change (stack t + 8 <= stack parent /\ stack t + 8 <= stack before). lia. }
      split; [intros p P; change (bytes t p = bytes before p); rewrite Older by lia; now apply Above|].
      split; [exact Slots|]. split; [change (tls z = tls parent); congruence|]. split; [exact Link|].
      split; [exact Base|]. intros r R. destruct R as [<-|[<-|[<-|[<-|[<-|[]]]]]];
        cbn [Amd64AllocatedHome.home_register]; try solve [apply Rest; cbn; auto];
        unfold saved_entry; cbn iota; repeat rewrite get_set_reg_other by discriminate;
        rewrite get_set_reg_same,wrap_small by (easy || apply get_reg_range); reflexivity.
    + split; [exact Size|]. split; [lia|]. split; [congruence|].
      replace (stack t+drop+16+8) with (stack before-16) by lia. split; [exact SavedBX|].
      replace (stack t+drop+8+8) with (stack before-24) by lia.
      replace (stack t+drop+8) with (stack before-32) by lia. now split.
  - split; [|exact Older].
    replace (frame_link rc parent::ls) with (if rc_framed rc then frame_link rc parent::ls else ls) by now rewrite Framed.
    eapply chain_cons with (before:=before) (pl:=pl) (parent:=parent); try eassumption; try lia; try solve [intros; reflexivity].
    + exact (eq_trans Bound (eq_sym Limit)).
    + right. right. exists drop. split; [tauto|]. split; [lia|]. split; [exact Base|].
      split; [change (get_reg S64 RBX t = tls parent); congruence|].
      assert (Word : forall p, stack z <= p -> read_at S64 (bytes z) p = read_at S64 (bytes t) p).
      { intros p P. unfold t,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP z); unfold stack in *; lia).
        symmetry. apply read_write_at_apart. cbn; lia. }
      split; [rewrite Word by lia; exact SavedBX|]. split; [rewrite Word by lia; exact Saved12|].
      split; [rewrite Word by lia; exact Saved13|]. intros r R. specialize (Rest r R).
      destruct R as [<-|[<-|[]]]; exact Rest.
Qed.
