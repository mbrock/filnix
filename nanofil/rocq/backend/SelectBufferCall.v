(** The caller reserves the result below its stack pointer before it
    pushes the return address. The first saved link starts at or above
    that pointer. At the return, the ordering of the remaining links
    keeps every older frame outside the result too. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64Frame Amd64StaticUsesLines Located LocatedAllocation
  LocatedTyped SelectDriver SelectCopy SelectTerms SelectRep SelectFootprint
  SetjmpSites SetjmpExit ResultArea ResultExit SelectBuffer.
From Backend Require SelectRuntime SelectInv SelectStack SelectReturn SelectRetained
  SelectBufferPreserve SelectBufferPop SelectBufferStep SelectBufferWrapped SelectSavedCall ResultRow.
Import ListNotations.
Local Open Scope Z_scope.

Section Call.
Variables (r : SelectRuntime.world) (md : Syntax.module) (outerCall c : function_call)
  (rt : linkage) (rc1 : rctx) (n : Z) (args : list Plan.word) (parent u0 v u : machine)
  (before : lconfig) (cont : Prop) (caller : plan).
Let outer := call_machine outerCall.
Let s := entry c.
Let g := lf_fn (lc_frame before).
Let lend := fun x => stack u0 - buffer_bytes n <= x < stack u0.
Hypothesis Ready : SelectRuntime.ready r md outerCall.
Hypothesis Caller : SelectInv.frame_at r md (rt:=rt) cont outerCall parent before u0.
Hypothesis OldMap : backed outerCall u0.
Hypothesis Plan : lower_function (module_symbols md) g = Some caller.
Hypothesis Alloc : allocated_context (module_symbols md) g caller = Some rc1.
Hypothesis Framed : rc_framed rc1 = true.
Hypothesis Small : buffer_bytes n + packet n args + 8 <= stack_slack.
Hypothesis Passed : area_passed rc1 n args u0 v.
Hypothesis Entered : enters v (call_machine c).
Hypothesis Packet : packet n args = packet n (incoming_words c).

(** Both cuts use the backing of the outer call. The intervening body
    may change heap mappings and the contents of the borrowed bytes. *)
Lemma mapped_stack t x : backed outerCall t -> limit outer - stack_slack <= x < stack outer + 8 ->
  mapped t x = true.
Proof.
  intros Map X. rewrite (Map x (SelectRetained.lent_stack _ _ X)). exact (lent_mapped _ _ _ x Ready X).
Qed.

Lemma from_caller : 0 <= n ->
  loan lend c n /\ tls s = tls outer /\ limit s = limit outer /\
  (forall x, area c n x -> limit outer - stack_slack <= x < stack outer) /\
  (forall x, area c n x -> top_link s s <> 0 -> x < top_link s s).
Proof.
  intro Count.
  destruct Caller as [(p & rc & L & C & Body) _ Exit _ (ls & Chain & _) _ _ _ Word _].
  fold g in L,C. assert (p = caller) as -> by congruence. assert (rc = rc1) as -> by congruence.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (Exit caller rc1 Plan Alloc) as Area.
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  rewrite Thread,Limit in Word.
  pose proof (SelectInv.limit_apart r md outerCall outer u0 [] [] Ready (chain_nil _ _ _)) as Far.
  destruct (area_room r md outerCall rc1 n args parent u0 Ready Frame Area Limit Small) as [Low Room].
  destruct (caller_gives r md outerCall rc1 n args parent u0 v (call_machine c) Ready Frame Area
    Framed High Thread Limit Word Far Count Small Passed Entered) as (Th & Lim & Lo & Away & Top & Head).
  fold (entry c) s outer in Th,Lim,Lo,Away,Top,Head.
  assert (Bounds : forall x, area c n x -> stack s + 8 <= x < stack u0) by
    exact (area_between _ _ _ _ _ _ Count Room Passed Entered).
  split.
  - refine (from_call lend c n rc1 args u0 v Count Room Passed Entered Packet _ (fun _ X => X)).
    intros x X. fold s in X. assert (Y : limit outer - stack_slack <= x < stack outer + 8) by lia.
    split.
    + unfold entry. rewrite (proj2 (proj2 (proj2 (proj2 (taken_facts _))))),
        (entered_map _ _ Entered),(passed_map _ _ _ _ _ Passed). exact (mapped_stack _ _ OldMap Y).
    + unfold reserved. fold s. intros [Stack|[Tls|CC]]; try lia.
      apply (proj2 (proj2 (SelectRuntime.initial_cc _ _ _ Ready) x ltac:(unfold cc; fold outer; rewrite <- Th; exact CC))).
      exact Y.
  - split; [exact Th|]. split; [exact Lim|]. split; intros x X; specialize (Bounds x X); [lia|].
    intro Nz. specialize (Head Nz). lia.
Qed.

(** The loan excludes the thread word. The chain order at the reached
    terminator extends the caller's bound on the first link to all links. *)
Lemma separated rc : loan lend c n -> (forall x, area c n x -> x < stack outer) ->
  (forall x, area c n x -> top_link s s <> 0 -> x < top_link s s) ->
  (rc_framed rc = true -> at_exit rc s u) -> SelectInv.callers_linked r outer s u ->
  SelectBufferPop.apart rc s u (area c n).
Proof.
  intros Loan Upper Head Exit Links Fr. split; [exact (Exit Fr)|]. split.
  - intros x X. pose proof (SelectBuffer.placement _ _ _ Loan) as Place. fold s in Place.
    pose proof (proj1 (packet_range n (incoming_words c))).
    assert (Above : stack s + 8 <= x) by (pose proof (proj1 X); lia).
    pose proof (proj2 (readable _ _ _ Loan x (conj Above (proj2 X)))) as Safe.
    unfold SelectBufferPop.off_top. fold s in Safe. unfold reserved in Safe. lia.
  - intros q [o C] x Span X. assert (Below : x < q).
    { clear Span. induction C as [Nz|p o C IH Nz]; [exact (Head x X Nz)|].
      destruct (Links _ _ C) as (_ & _ & _ & _ & Up). specialize (Up Nz). specialize (Upper x X). lia. }
    lia.
Qed.

Variables (p : plan) (rc : rctx) (blk : pblock) (sent : list Plan.word)
  (ge : genv) (K : tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (m : Memory.mem) (st : store) (locals : list (name * option oid)) (cs : list (lframe * pending))
  (b : name) (a z : value) (fuel : Z).
Let f := call_function c.
Let j := JRets [a;z].
Let l := at_inst f st locals cs b [] j m fuel.
Let cfg := config_of (layout_of md) l.

(** The caller supplies the reservation before the call. At the reached
    return the body supplies the current memory and live operands. The
    saved destination ties these two cuts together. *)
Theorem ordinary hs from next :
  valid md = Some true -> In (IFunc f) md -> lower_function (module_symbols md) f = Some p ->
  allocated_context (module_symbols md) f p = Some rc -> pl_return p = Buffer n ->
  In blk (pl_blocks p) -> pb_jump blk = PReturnBuffer sent ->
  lower_jump (fn_ret f) (Buffer n) j = PReturnBuffer sent ->
  SelectRep.body (allocated_placement f p rc) rc s st u -> SelectReturn.exit_area rc s u ->
  SelectInv.callers_linked r outer s u -> backed outerCall u ->
  located_operands (layout_of md) l -> SelectRetained.retained_on r md outerCall l u K ro arrays ->
  SelectRetained.active_demands r md outerCall l u K ro ->
  exists vals t events, Semantics.step ge cfg = return_step cfg (Rets vals) /\
    run_from rt hs (rpjump_lines rc from next (PReturnBuffer sent)) 0 None u =
      Some (Returned (SelectReturn.caller_pc (call_machine c)),t,events) /\
    SelectBufferRet.delivered (SelectRuntime.function_lower r) K ro m c n u rc lend t (Rets vals) /\
    SelectBuffer.reply (SelectRuntime.function_lower r) K ro m c n (SelectReturn.caller_pc (call_machine c)) t (Rets vals) /\
    SelectBufferStep.provenance r K m ro t c lend (Rets vals).
Proof.
  intros Valid Fn Low Chosen Agreed Block Row Jump Body Area Links Map Reads Held Live.
  destruct (SelectSavedCall.original c) as (_ & _ & _ & PC). rewrite <- PC.
  pose proof (SelectSavedCall.reached md _ c p rc n u Valid Fn Low Chosen Agreed
    (body_frame _ _ _ _ _ Body)) as Cell.
  assert (Count : 0 <= n).
  { pose proof (ResultRow.plan_return _ _ _ Low) as R. rewrite Agreed in R.
    destruct (proj1 (ResultRow.large_result _ _ _ Valid Fn) R) as (ks & _ & [E|[E|[E|[]]]]);
      injection E as <- <-; lia. }
  destruct (from_caller Count) as (Loan & Th & Lim & Bounds & Head).
  assert (Upper : forall x, area c n x -> x < stack outer) by (intros x X; exact (proj2 (Bounds x X))).
  refine (SelectBufferStep.ordinary md outerCall c rt p rc n u Valid Fn Low Chosen Agreed Th Lim Cell
    blk sent Block Row ge K ro arrays m st locals cs b a z fuel Jump Body Reads r lend hs from next
    Ready Held Live Area _ Upper (proj1 (SelectBufferPreserve.isolated _ _ _ _ _ Valid Fn Low Chosen))
    _ Loan _ _).
  - refine (separated rc Loan Upper Head _ Links). intro Fr.
    exact (invariant_exit _ _ _ _ _ Fr (body_frame _ _ _ _ _ Body) Area Links).
  - pose proof (SelectReturn.exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
    change (-2147483648 <= depth rc < 2147483648) in Fit. change (depth rc <= 2147483648). lia.
  - intros x X. apply (mapped_stack _ _ Map). specialize (Bounds _ X). lia.
  - pose proof (SelectReturn.exit_limit _ _ _ Area) as LowSlot.
    pose proof (SelectReturn.exit_low _ _ _ Area) as Room.
    pose proof (get_reg_range S64 RSP s) as Range. change (0 <= stack s < size_modulus S64) in Range.
    pose proof (SelectBuffer.placement _ _ _ Loan) as Place. fold s in Place.
    pose proof (proj1 (packet_range n (incoming_words c))).
    specialize (Upper (SelectBuffer.base c) ltac:(split; lia)).
    unfold frame_placed. rewrite SelectBufferWrapped.raw,(proj1 (body_frame _ _ _ _ _ Body)).
    change (cx_size (rc_cx rc)) with (depth rc).
    split; [lia|]. intros x X. apply (mapped_stack _ _ Map). unfold at_slot in LowSlot. unfold stack_slack. lia.
Qed.
End Call.
