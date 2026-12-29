(** The adapter pushes the body's return address below its own saved
    registers. We show that the stack still reaches the caller's
    stack map and that its older [[root|roots]] survive the call. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectInv
  SelectPacket SelectMap SelectRuntime SelectRetained SelectVariadicSave SelectPromotion SelectPromotionRoots
  SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotStage SelectSnapshotPredict SelectSnapshotFrame SelectThunkChain SelectImportFrame.
Import ListNotations.
Local Open Scope Z_scope.

Lemma frame w md c parent before cs lf pd ls pl rc entry mid u v y body addr k b ws zs outgoing alloc :
  let s := call_machine c in let t := push_address (prepared y body) addr in let f := lf_fn lf in
  let sy := Abi.module_symbols md in let h := staged k v b in
  ready w md c -> backed c u -> borrowed_storage w c helper u v -> thread_call 0 None u v ->
  tls u = tls s -> limit u = limit s -> get_reg S64 RBX u = tls s ->
  24 <= stack u <= stack s -> limit s - stack_slack <= stack u - 24 -> stack u mod 16 = 0 ->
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
  intros s t f sy h Ready Back Borrow Call TLS Limit BX Range Floor Align SP Map Same Keep Len Image Saved Send Adapter
    Out Size Room Saves Protect Reg Head Top Old Plan Ctx Body Framed NZ Apart.
  destruct (pushed w md c u v y body addr k b ws zs Ready Back Borrow Call TLS Limit BX Range Floor SP Map Same Keep Len Image)
    as (Low & Pos & Thread & Bound & End & R & High & Above & Pages & Change & Bytes).
  fold t in Pos,Bound,End,R,High,Above,Pages,Change,Bytes.
  fold s in Thread,Bound,End,R,Above,Change.
  pose proof Saved as (Chain & _ & Order & _ & _ & Parent & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Height & _ & Thread').
  assert (Drop : pop k = 0 \/ pop k = 16) by (unfold pop; destruct (Nat.eqb _ _); auto).
  assert (Eq : top_link parent t = top_link parent entry).
  { unfold top_link in *. now rewrite Thread',End,Top,Head,Parent,Thread'. }
  pose proof (link md s cs parent before ls rc entry mid u t outgoing alloc (pop k) Saved ltac:(lia) Send Adapter
    Out Size Room Drop Saves Protect ltac:(congruence) Pos Eq ltac:(congruence) High Above Old) as Link.
  split; [exact Link|]. split.
  - exact (chain_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Plan Ctx Body Framed NZ Apart Low
      (eq_trans Thread (eq_sym Thread')) (eq_trans Bound (eq_sym (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Chain)))))).
  - split; [exact Pos|]. split.
    + replace (stack t) with (stack u - 8 - pop k) by lia.
      rewrite Zminus_mod,(Zminus_mod (stack u) 8),Align. destruct Drop as [-> | ->]; reflexivity.
    + split; [exact Bound|]. split; [exact End|]. split; [|tauto].
      intros p P. pose proof (proj1 Protect). rewrite (proj1 (Above p ltac:(lia))). now apply Old.
Qed.
