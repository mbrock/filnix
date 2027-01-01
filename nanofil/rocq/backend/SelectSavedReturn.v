(** A buffered call lends the child space below the parent's stack
    pointer. The child may change the heap and fill that space. The
    parent needs its own bytes back when the child returns. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AuditCompiler
  Amd64Flow Amd64Procedure Amd64File Amd64StaticUsesLines Located LocatedAllocation
  LocatedTyped SelectDriver SelectCopy SelectTerms SelectRep SelectFile SelectFragment
  SelectStack SelectCall SelectInv SelectEntry SelectReturn SelectRelease SelectRuntime
  SelectRetained ResultArea ResultExit SelectBuffer.
From Backend Require SelectSavedChild SelectBufferCall SelectBufferRet SelectBufferPop.
Import ListNotations.
Local Open Scope Z_scope.

Section Return.
Variables (w : world) (md : Syntax.module) (os : list (list (list line))) (rt : linkage)
  (a : addresses rt (output_lines os)) (outer parent c : function_call)
  (l : lconfig) (before : machine) (lf : lframe) (caller : plan) (rc : rctx)
  (n : Z) (ws : list Plan.word) (site : nat).
Let o := call_machine outer.
Let par := call_machine parent.
Let s := entry c.
Let lend := fun x => stack before - buffer_bytes n <= x < stack before.
Let sy := module_symbols md.
Let f := lf_fn (lc_frame l).

(** The saved frame has advanced past the call. Its store still names
    the parent's old homes. The byte condition refers only to the
    parent's stack, so it survives changes to the child's own frame. *)
Definition continuation u :=
  borrowed outer parent /\ active_frame w md os a outer par l before /\ backed outer before /\
  lf_fn lf = f /\ lf_store lf = lf_store (lc_frame l) /\
  lower_function sy f = Some caller /\ allocated_context sy f caller = Some rc /\
  rc_framed rc = true /\ 0 <= n /\ buffer_bytes n + packet n ws + 8 <= stack_slack /\
  packet n ws = packet n (incoming_words c) /\ loan lend c n /\ tls s = tls o /\
  line_at a (caller_pc (call_machine c)) = Some (S site) /\
  (exists v ls, area_passed rc n ws before v /\ enters v (call_machine c) /\
    suspended md o (lc_callers l) par before ls rc s s) /\
  (forall x, stack before <= x < stack o + 8 -> bytes u x = bytes s x).

Lemma start_call result ge K ro arrays i p r next :
  borrowed outer parent -> active_frame w md os a outer par l before -> backed outer before ->
  lf_fn lf = f -> lf_store lf = lf_store (lc_frame l) ->
  lower_function sy f = Some caller -> allocated_context sy f caller = Some rc ->
  rc_framed rc = true -> buffer_bytes n + packet n ws + 8 <= stack_slack ->
  line_at a (caller_pc (call_machine c)) = Some (S site) ->
  SelectSavedChild.child result w md os rt a ge outer l par before K ro arrays rc c n ws site i p r next ->
  continuation s.
Proof.
  intros Borrow State Map Fn Store Plan Alloc Framed Small PC
    (N & Packet & Loan & _ & _ & TLS & _ & (v & ls & _ & Passed & Entered & _ & _ & Saved & _) & _).
  unfold continuation. do 14 (split; [assumption|]). split; [exists v,ls; auto|auto].
Qed.

Hypothesis Ready : ready w md outer.

Lemma apart u : continuation u -> stack s + 8 <= stack before /\
  forall x, stack before <= x < stack o + 8 -> SelectBufferPop.off_top s x.
Proof.
  intros (_ & State & _ & _ & _ & Plan & Alloc & _ & _ & _ & _ & _ & TLS & _ &
    (v & ls & _ & _ & Chain & _ & Order & _) & _).
  split; [tauto|]. intros x X. unfold SelectBufferPop.off_top. rewrite TLS.
  pose proof (limit_apart w md outer o before [] [] Ready (chain_nil _ _ _)) as Far.
  pose proof (exit_limit _ _ _ (SelectInv.area _ _ _ _ _ _ _ _ State caller rc Plan Alloc)) as Low.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Eq & _).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P & R & Body).
  fold sy f in P,R. assert (p = caller) by congruence. subst p. assert (r = rc) by congruence. subst r.
  pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold stack_slack in *. lia.
Qed.

Lemma keep u v : continuation u ->
  (forall x, stack s <= x -> SelectBufferPop.off_top s x -> bytes v x = bytes u x) -> continuation v.
Proof.
  intros Cont Same. destruct (apart _ Cont) as [Order Safe]. unfold continuation in *.
  do 15 (destruct Cont as [H Cont]; split; [exact H|clear H]).
  intros x X. rewrite Same; [apply Cont|lia|apply Safe]; exact X.
Qed.

Lemma opened v : continuation s -> untouched s v -> continuation v.
Proof. intros Cont U. eapply keep; [exact Cont|]. intros x X. apply U. now right. Qed.

Lemma advance u v : continuation u -> local_bytes s u v -> continuation v.
Proof. intros Cont Change. eapply keep; [exact Cont|]. intros x X _. apply Change. lia. Qed.

(** The caller releases the argument packet first. That leaves the
    status byte at the top of the stack. To describe the old homes
    before any destination writes, we project the stack pointer past
    the result as well. The real copies run between these additions. *)
Definition restored t := forall h k,
  let v := SelectRelease.released (packet n ws) h t in
  let z := SelectRelease.released (buffer_bytes n) k v in
  stack v = base c /\ read_at S8 (bytes v) (stack v) = 0 /\
  (exists ls, chain md o (lc_callers l) par z ls) /\
  body (function_placement sy (lf_fn lf)) rc par (refresh (lf_store lf) z) z.

Lemma recover u t K ro m r out : continuation u ->
  SelectBufferRet.delivered (function_lower w) K ro m c n u r lend t out ->
  reply (function_lower w) K ro m c n (caller_pc (call_machine c)) t out ->
  restored t.
Proof.
  intros Cont (_ & Zero & _ & _ & Bytes) (_ & _ & _ & _ & _ & SP & BP & Regs & Top) h k v z.
  destruct (apart _ Cont) as [_ Safe].
  destruct Cont as (_ & State & _ & Fn & Store & Plan & Alloc & _ & N & _ & Packet & Loan & _ & _ &
    (raw & ls & Passed & Entered & Saved) & Same).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
  fold sy f in P,Q,Body. assert (p = caller) by congruence. subst p. assert (q = rc) by congruence. subst q.
  pose proof (proj1 (packet_range n ws)) as Pos. pose proof (buffer_holds _ N) as Size.
  pose proof (placement _ _ _ Loan) as Place. rewrite <- Packet in Place. fold s in Place,SP,BP,Top,Regs.
  pose proof (passed_stack _ _ _ _ _ Passed) as Sent. fold (stack raw) (stack before) in Sent.
  pose proof (entered_stack _ _ Entered) as Push.
  assert (Base : base c = stack before - buffer_bytes n).
  { unfold s,entry in Place. rewrite (proj1 (taken_facts _)),Push in Place. lia. }
  assert (V : stack v = base c).
  { unfold v. rewrite released_stack,SP,wrap_add_l,<- Place by lia. apply wrap_small.
    pose proof (ceiling _ _ _ Loan). pose proof (get_reg_range S64 RSP s). unfold stack in Place. lia. }
  split; [exact V|]. split; [rewrite V; unfold v; now rewrite released_bytes|].
  assert (B : body (function_placement sy (lf_fn lf)) rc par (lf_store lf) before) by now rewrite Fn,Store.
  rewrite <- Fn in Plan,Alloc.
  enough (chain md o (lc_callers l) par z ls /\ homes (function_placement sy (lf_fn lf)) rc par (refresh (lf_store lf) z) z /\
    frame rc par z) as (Chain & Homes & Frame) by (split; [now exists ls|now constructor]).
  refine (pop_frame md o lf (lc_callers l) s z par ls caller rc before s Saved _ Plan Alloc B _ _ _ _).
  - intros x X. unfold z,v. rewrite !released_bytes,Bytes; [now apply Same| |exact (fun _ => Safe x X)].
    intro InArea. pose proof (granted _ _ _ Loan x InArea) as Bound. unfold lend in Bound. lia.
  - unfold z,v. now rewrite !released_reg by discriminate.
  - unfold top_link,z,v. now rewrite !released_bytes.
  - intros reg CS. unfold z,v. rewrite !released_reg by (destruct reg; discriminate). now apply Regs.
  - destruct Saved as (_ & _ & _ & _ & _ & _ & _ & Old & _).
    destruct (body_frame _ _ _ _ _ Body) as (Prev & Floor & _). unfold at_slot in Floor.
    unfold z. rewrite released_stack,V,Base,Z.sub_add,wrap_small by (try lia; apply get_reg_range).
    unfold v. rewrite !released_reg,BP,Old,Prev by discriminate. exact Floor.
Qed.

(** We use the memory and tracked objects at the reached return, not
    those at entry. The saved call fixes the return address and the
    parent that owns the bytes above the result. *)
Theorem finish ge p r blk sent K ro arrays m st locals pd b x y fuel u hs from next :
  let g := call_function c in let j := JRets [x;y] in
  let at_return := at_inst g st locals ((lf,pd)::lc_callers l) b [] j m fuel in
  let cfg := config_of (layout_of md) at_return in
  continuation u -> valid md = Some true -> In (IFunc g) md -> lower_function sy g = Some p ->
  allocated_context sy g p = Some r -> pl_return p = Buffer n -> In blk (pl_blocks p) ->
  pb_jump blk = PReturnBuffer sent -> lower_jump (fn_ret g) (Buffer n) j = PReturnBuffer sent ->
  body (allocated_placement g p r) r s st u -> exit_area r s u -> callers_linked w o s u -> backed outer u ->
  located_operands (layout_of md) at_return -> retained_on w md outer at_return u K ro arrays ->
  active_demands w md outer at_return u K ro ->
  exists vals t events target, Semantics.step ge cfg = return_step cfg (Rets vals) /\
    run_from rt hs (rpjump_lines r from next (PReturnBuffer sent)) 0 None u = Some (Returned target,t,events) /\
    line_at a target = Some (S site) /\
    SelectBufferRet.delivered (function_lower w) K ro m c n u r lend t (Rets vals) /\
    reply (function_lower w) K ro m c n target t (Rets vals) /\
    backed outer t /\ borrowed outer parent /\ restored t /\
    SelectBufferStep.provenance w K m ro t c lend (Rets vals).
Proof.
  intros g j at_return cfg Cont Valid Member Low Chosen Ret Block Row Jump Body Exit Links Back Reads Heap Live.
  pose proof Cont as (Borrow & State & Map & _ & _ & Plan & Alloc & Fr & _ & Small & Packet & _ & _ & PC &
    (v & ls & Passed & Entered & _) & _).
  destruct (SelectBufferCall.ordinary w md outer c rt rc n ws par before v u l _ caller Ready State Map Plan Alloc Fr Small
    Passed Entered Packet p r blk sent ge K ro arrays m st locals _ b x y fuel hs from next Valid Member Low Chosen Ret
    Block Row Jump Body Exit Links Back Reads Heap Live) as (vals & t & events & Step & Run & Delivered & Reply & Roots).
  exists vals,t,events,(caller_pc (call_machine c)). do 5 (split; [assumption|]).
  split; [intros q X; rewrite (proj1 Delivered); now apply Back|].
  split; [exact Borrow|]. split; [exact (recover _ _ _ _ _ _ _ Cont Delivered Reply)|exact Roots].
Qed.
End Return.
