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
From Backend Require BufferedBase PacketTransfer FixedSender.
Section Frame.
Variable public : function_call.
Lemma pushed w md c u v y body addr k h ws zs :
  let s := call_machine c in let z := prepared y body in let t := push_address z addr in
  BufferedBase.setup w md public c -> FixedSender.backed public u -> borrowed_storage w (PacketTransfer.physical public) helper u v -> thread_call 0 None u v ->
  tls u = tls s -> limit u = limit s -> get_reg S64 RBX u = tls s ->
  (k <= 64)%nat -> 504 <= stack u <= stack s -> limit s - stack_slack <= stack u - 504 ->
  stack h = stack v - pop k -> mapped h = mapped v ->
  (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
  (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
  length ws = length zs -> bare y = fill bank ws zs h ->
  8 <= stack z /\ stack t + 8 + pop k = stack u /\ tls z = tls s /\ limit t = limit s /\
  top_link s t = top_link s v /\ get_reg S64 RBX t = tls s /\
  (forall r, In r [RBP;R14;R15] -> get_reg S64 r t = get_reg S64 r u) /\
  (forall p, stack u <= p < stack s+8 -> bytes t p = bytes u p /\ mapped t p = mapped u p) /\
  mapped t = mapped v /\ private_change s v t /\ (forall p, stack u <= p -> bytes t p = bytes v p).
Proof.
  intros s z t Ready Back Borrow Call Thread Limit BX Fit Range Floor SP Map Same Keep Len Image.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & T & Lim & _).
  destruct (BufferedBase.limits _ _ _ Public) as (_ & Apart & _). fold s in Less,T,Lim.
  assert (Pos : stack v = stack u) by (apply (registers_kept _ _ _ _ (proj1 Call)); cbn; intuition discriminate).
  assert (High : forall p, stack u <= p < stack s+8 -> bytes v p = bytes u p /\ mapped v p = mapped u p).
  { intros p P. assert (L : lent (PacketTransfer.physical public) p) by (apply lent_stack; cbn [PacketTransfer.physical call_machine]; lia).
    split; [apply (proj1 (proj2 Borrow)); [exact L|cbn [PacketTransfer.physical call_machine];lia|]|exact (proj1 Borrow _ L)].
    unfold private_byte. rewrite no_hole. change (stack u + 0 <= p /\ True /\ True). auto with zarith. }
  destruct (filled bank _ _ h Len) as (B & M & R). rewrite <- Image in B,M,R.
  assert (Bytes : bytes y = bytes h /\ mapped y = mapped h) by
    (destruct zs as [|a [|d [|e [|f tail]]]]; now split).
  pose proof (pop_size k Fit) as Low.
  assert (Stack : stack z = stack h).
  { change (get_reg S64 RSP (bare y) = get_reg S64 RSP h). rewrite R by discriminate. apply place_other. cbn; intuition discriminate. }
  assert (Regs : forall r, In r [RBX;RBP;R14;R15] -> get_reg S64 r y = get_reg S64 r u).
  { intros r InR. change (get_reg S64 r (bare y) = get_reg S64 r u).
    rewrite R,place_other,Keep by (cbn in InR |- *; intuition congruence).
    apply (registers_kept _ _ _ _ (proj1 Call)). cbn in InR |- *; intuition congruence. }
  assert (TLS : tls z = tls s) by (unfold tls at 1; unfold z,prepared; rewrite get_set_reg_other,get_set_reg_same,wrap_small,Regs by
    (easy || apply get_reg_range || now left); exact BX).
  assert (Pages : mapped t = mapped v) by (change (mapped y = mapped v); now rewrite (proj2 Bytes)).
  assert (Unchanged : forall p, p < limit s - stack_slack \/ stack u <= p -> bytes t p = bytes v p).
  { intros p P. unfold t,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP z); unfold stack in *; lia).
    change (write_at S64 (bytes y) (stack z-8) addr p = bytes v p). unfold write_at.
    rewrite write_bytes_outside by (cbn; lia). rewrite (proj1 Bytes). apply Same; lia. }
  assert (Word : forall p, tls s <= p <= tls s+16 -> word_at t p = word_at v p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Unchanged.
    lia. }
  split; [lia|]. split; [unfold t; rewrite pushed_stack by lia; lia|]. split; [exact TLS|]. split.
  - change (word_at t (tls z) = limit s). rewrite TLS,Word by lia.
    destruct Borrow as (_ & _ & _ & _ & _ & _ & Bound & _). change (word_at v (tls (call_machine public)) = word_at u (tls (call_machine public))) in Bound. rewrite T,Bound,<- T,<- Thread. exact Limit.
  - split; [apply Word; lia|]. split; [change (get_reg S64 RBX y = tls s); exact (eq_trans (Regs RBX (or_introl eq_refl)) BX)|]. split.
    + intros r InR. specialize (Regs r (or_intror InR)). destruct InR as [<-|[<-|[<-|[]]]]; exact Regs.
    + split; [intros p P; rewrite Unchanged,Pages by lia; now apply High|]. split; [exact Pages|].
      split; [intros p Away; rewrite Pages; split; [apply Unchanged; lia|reflexivity]|intros; apply Unchanged; lia].
Qed.
Lemma frame w md c parent before cs lf pd ls pl rc entry mid u v y body addr k h ws zs outgoing alloc :
  let s := call_machine c in let t := push_address (prepared y body) addr in let f := lf_fn lf in
  let sy := Abi.module_symbols md in
  BufferedBase.setup w md public c -> FixedSender.backed public u -> borrowed_storage w (PacketTransfer.physical public) helper u v -> thread_call 0 None u v ->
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
End Frame.
