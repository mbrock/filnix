(** At a tuple return the IR evaluates two operands. The machine stores
    those same values in the caller's area and restores its registers.
    The IR return step still has to release locals and resume the caller. *)
From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Jumps Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64Frame Amd64StaticUsesLines Located LocatedAllocation
  LocatedTyped SelectDriver SelectCopy SelectTerms SelectRep SelectFootprint
  SetjmpSites SetjmpReturn SetjmpExit ResultArea SelectBuffer.
From Backend Require SelectRuntime SelectInv SelectReturn SelectRetained SetjmpContract
  ResultExit SetjmpResult SelectBufferProtect SelectBufferExit SelectBufferRet SelectBufferLeave SelectBufferPop
  SelectBufferWrapped SelectBufferInputs SelectBufferStore.
Import ListNotations.
Local Open Scope Z_scope.
Module J := SetjmpContract.
Module W := SelectBufferWrapped.

(** The caller reads the same lower words that the callee took from
    its live homes. The words remain valid after the frame is gone. *)
Definition provenance w K m ro t c lend o := exists zs,
  SelectBufferInputs.roots w K m ro t o zs /\ SelectBufferStore.deposited lend t (base c+8) zs.

Section Return.
Variables (w : J.world) (md : Syntax.module) (outerCall c : function_call)
  (rt : linkage) (p : plan) (d : name) (rc rc1 : rctx) (n : Z)
  (args : list Plan.word) (u0 v u : machine).
Let outer := call_machine outerCall.
Let f := call_function c.
Let s := entry c.
Hypothesis Ready : SelectRuntime.ready (J.base w) md outerCall.
Hypothesis Honest : SelectRuntime.honest (J.base w) rt.
Hypothesis Valid : valid md = Some true.
Hypothesis Fn : In (IFunc f) md.
Hypothesis Low : lower_function (module_symbols md) f = Some p.
Hypothesis Site : In d (pl_sites p).
Hypothesis Chosen : allocated_context (module_symbols md) f p = Some rc.
Hypothesis Agreed : pl_return p = Buffer n.
Hypothesis Room : buffer_bytes n + packet n args + 8 <= stack u0.
Hypothesis Passed : area_passed rc1 n args u0 v.
Hypothesis Entered : ResultExit.enters v (call_machine c).
Hypothesis Inside : stack u0 <= stack outer.
Hypothesis Under : top_link s s <> 0 -> stack u0 <= top_link s s.
Hypothesis Exit : at_exit rc s u.
Hypothesis Links : SelectInv.callers_linked (J.base w) outer s u.
Hypothesis Th : tls s = tls outer.
Hypothesis Lim : limit s = limit outer.
Hypothesis Lo : limit s <= stack s + 8 + stack_slack.
Hypothesis Apart : tls s + 24 <= stack s + 8 \/ stack outer + 8 <= tls s.
Hypothesis Cell : returns_at rc s u (SelectBuffer.base c).

Variables (ground : Z) (rest : J.destination -> Prop) (rs : list SetjmpSites.row)
  (acts : Jumps.table) (label : name -> Z) (blk : pblock) (sent : list Plan.word).
Hypothesis Chain : chain_law w (tls s) ground.
Hypothesis Search : search_law w (tls s).
Hypothesis Ground : ground <= limit s.
Hypothesis Match : mirrors w (tls s) rest ((acts,compiled_place (rc_cx rc) p (stack s - 8) label)::rs) u.
Hypothesis Block : In blk (pl_blocks p).
Hypothesis Row : pb_jump blk = PReturnBuffer sent.
Hypothesis Origin : exists which, In which ["n"%string;"c"%string] /\
  symbol_address rt (origin_label (name_text (fn_name f)) which) =
    Some (read_at S64 (bytes u) (frame_link rc s + 8)).

Variables (ge : genv) (K : tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (m : Memory.mem) (st : store) (locals : list (name * option oid)) (cs : list (lframe * pending))
  (b : name) (a z : value) (fuel : Z).
Let j := JRets [a;z].
Let l := at_inst f st locals cs b [] j m fuel.
Let cfg := config_of (layout_of md) l.
Hypothesis Jump : lower_jump (fn_ret f) (Buffer n) j = PReturnBuffer sent.
Hypothesis Held : SelectRetained.retained_on (J.base w) md outerCall l u K ro arrays.
Hypothesis Body : SelectRep.body (allocated_placement f p rc) rc s st u.
Hypothesis Reads : located_operands (layout_of md) l.
Hypothesis Live : SelectRetained.active_demands (J.base w) md outerCall l u K ro.
Hypothesis Bp : regs u RBP = stack s - 8.

(** The frame and the caller's loan put the result above the stack limit.
    Neither the operand reads nor the IR step need a jump registry. *)
Lemma evaluate r lend src :
  W.same src u -> regs src RBP = stack s - 8 ->
  SelectRuntime.ready r md outerCall -> SelectRetained.retained_on r md outerCall l u K ro arrays ->
  SelectRetained.active_demands r md outerCall l u K ro -> SelectReturn.exit_area rc s u ->
  loan lend c n -> (forall x, area c n x -> x < stack outer) ->
  exists vals, Semantics.step ge cfg = return_step cfg (Rets vals) /\
    exists ks zs, SelectBufferRet.protected_words (SelectRuntime.function_lower r) K ro m c n src rt rc sent (Rets vals) ks zs /\
      SelectBufferInputs.roots r K m ro src (Rets vals) zs.
Proof.
  intros View Raw Init State Roots Area Loan Upper.
  destruct View as [Bytes Maps Bits].
  assert (Keep : private_change outer u src) by (intros x _; now rewrite Bytes,Maps).
  pose proof (SelectRetained.retained_change _ _ _ _ _ _ _ _ _ Init State Maps Keep) as State'.
  assert (Homes : SelectRep.homes (allocated_placement f p rc) rc s st src).
  { intros t k h InT At. pose proof (body_homes _ _ _ _ _ Body t k h InT At) as H.
    destruct h; unfold contents in *; now rewrite ?Bits,?Bytes. }
  assert (Current : SelectRetained.demands r md K m ro src (lc_frame l) (stack s - 8) []).
  { rewrite <- (proj1 (body_frame _ _ _ _ _ Body)). intros t ptr Member Need Skip Read off Place.
    unfold SelectRuntime.word_at. rewrite Bytes.
    eapply SelectRetained.home_change; [exact (Roots t ptr Member Need Skip Read off Place)|reflexivity|auto|auto|auto|].
    exact (SelectRetained.private_metadata _ _ _ _ _ Init Keep). }
  assert (Within : forall x, area c n x -> stack s + 8 <= x < stack outer + 8).
  { intros x X. specialize (Upper _ X). pose proof (SelectBuffer.placement _ _ _ Loan) as Place.
    pose proof (proj1 (ResultArea.packet_range n (incoming_words c))). fold s in Place.
    unfold area,SetjmpResult.space in X. lia. }
  assert (Floor : limit outer - stack_slack <= stack s + 8).
  { pose proof (SelectReturn.exit_limit _ _ _ Area). pose proof (SelectReturn.exit_nonneg _ _ _ Area).
    unfold at_slot,stack_slack in *. lia. }
  destruct (SelectBufferProtect.protected_return r md (Item 0 f p rc Entry) outerCall c rt
    ge K ro arrays m st locals cs b a z fuel n src Init State' Th Floor Within Low Chosen
    Homes Reads Raw Current blk sent Valid Fn eq_refl Block Row Agreed Jump)
    as (ks & vals & Ret & Eval & Protected).
  exists vals. split; [|now exists ks].
  change (fn_ret f = RTuple ks) in Ret.
  change (map2_option (value_x ge (view (lo_place (layout_of md) f) st)) ks [a;z] = Some vals) in Eval.
  cbn [Semantics.step jump_step cfg config_of frame_of l at_inst j lc_frame lf_fn lf_at lf_doomed
    lf_store c_frame fr_at fr_doomed fr_fn fr_env]. now rewrite Ret,Eval.
Qed.

(** An ordinary return needs the current heap and the saved frame.
    Only a linked frame needs space to restore the thread's top word. *)
Theorem ordinary r lend hs from next :
  SelectRuntime.ready r md outerCall -> SelectRetained.retained_on r md outerCall l u K ro arrays ->
  SelectRetained.active_demands r md outerCall l u K ro -> SelectReturn.exit_area rc s u ->
  SelectBufferPop.apart rc s u (area c n) -> (forall x, area c n x -> x < stack outer) ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> loan lend c n ->
  (forall x, area c n x -> mapped u x = true) -> frame_placed (rc_cx rc) (W.normalize u) ->
  exists vals t events, Semantics.step ge cfg = return_step cfg (Rets vals) /\
    run_from rt hs (rpjump_lines rc from next (PReturnBuffer sent)) 0 None u =
      Some (Returned (SelectReturn.caller_pc s),t,events) /\
    SelectBufferRet.delivered (SelectRuntime.function_lower r) K ro m c n u rc lend t (Rets vals) /\
    SelectBuffer.reply (SelectRuntime.function_lower r) K ro m c n (SelectReturn.caller_pc s) t (Rets vals) /\
    provenance r K m ro t c lend (Rets vals).
Proof.
  intros Init State Roots Area Safe Upper Layout Fits Loan Map Frame.
  clear Apart Lo.
  pose proof (eq_trans (W.raw u) (proj1 (body_frame _ _ _ _ _ Body))) as Raw.
  destruct (evaluate r lend _ (W.normalized u) Raw Init State Roots Area Loan Upper)
    as (vals & Step & ks & zs & Protected & Source).
  destruct (SelectBufferRet.located_from r md outerCall l arrays (module_symbols md) p blk sent
    (SelectRuntime.function_lower r) K ro c n u _ lend rt hs rc (Rets vals) from next ks zs (W.normalized u)
    Valid Fn Low Agreed Block Row Layout Fits Loan Cell Map Raw Frame Protected Area Safe (body_frame _ _ _ _ _ Body)
    State Th Lim Upper) as (t & events & Run & Delivered & Exact & Reply).
  exists vals,t,events. do 4 (split; [assumption|]). exists zs. split; [|exact Exact].
  assert (Keep : private_change outer (W.normalize u) t).
  { destruct Delivered as (Maps & _ & _ & _ & Out). intros x X. split; [|exact (f_equal (fun f => f x) Maps)].
    rewrite (W.memory _ _ (W.normalized u)). apply Out.
    - intro A. apply X. left. specialize (Upper _ A). pose proof (SelectBuffer.placement _ _ _ Loan) as Place.
      pose proof (proj1 (ResultArea.packet_range n (incoming_words c))). fold s in Place.
      pose proof (SelectReturn.exit_limit _ _ _ Area). pose proof (SelectReturn.exit_nonneg _ _ _ Area).
      unfold area,SetjmpResult.space in A. unfold at_slot,stack_slack in *. lia.
    - intro. unfold SelectBufferPop.off_top. fold s. rewrite Th. lia. }
  assert (Move : forall lw cap, SelectRuntime.home_lower r K m ro (W.normalize u) lw cap ->
    SelectRuntime.home_lower r K m ro t lw cap).
  { intros lw cap Root. eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|].
    exact (SelectRetained.private_metadata _ _ _ _ _ Init Keep). }
  destruct Protected as (_ & E & _). inversion E; subst; cbn [SelectBufferInputs.roots] in Source |- *.
  - split; apply Move; tauto.
  - now apply Move.
  - now apply Move.
Qed.

(** The two executions share one result even when the caller is suspended.
    The machine has already removed the callee's jump buffers. *)
Theorem returned lend hs from next :
  (forall x q, area c n x -> J.registered w u q \/ offered u (tls s) q -> ~ J.private_buffer w q x) ->
  (forall x q, area c n x -> J.registered w u q -> ~ in_snapshot q x) ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> loan lend c n ->
  (forall x, area c n x -> mapped u x = true) -> frame_placed (rc_cx rc) u ->
  exists vals t events, Semantics.step ge cfg = return_step cfg (Rets vals) /\
    run_from rt hs (rpjump_lines rc from next (PReturnBuffer sent)) 0 None u =
      Some (Returned (SelectReturn.caller_pc s),t,events) /\
    stack t = wrap S64 (stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\
    SelectBufferRet.delivered (SelectRuntime.function_lower (J.base w)) K ro m c n u rc lend t (Rets vals) /\
    mirrors w (tls s) rest rs t /\ SelectBufferLeave.restores s t /\
    SelectBuffer.reply (SelectRuntime.function_lower (J.base w)) K ro m c n (SelectReturn.caller_pc s) t (Rets vals).
Proof.
  intros Buffers Snaps Layout Fits Loan Map Frame.
  assert (Upper : forall x, area c n x -> x < stack outer).
  { intros x X. pose proof (ResultExit.count_known md f p Valid Fn Low rc1 n args u0 v (call_machine c)
      Agreed Room Passed) as Count.
    pose proof (ResultExit.area_between _ _ _ _ _ _ Count Room Passed Entered x X). lia. }
  destruct (evaluate (J.base w) lend u ltac:(constructor; reflexivity) Bp Ready Held Live (own_area _ _ _ Exit) Loan Upper)
    as (vals & Step & ks & zs & Words & _).
  assert (Protected : SelectBufferRet.protected (SelectRuntime.function_lower (J.base w)) K ro m c n u rt rc sent (Rets vals))
    by now exists ks,zs.
  destruct (SelectBufferExit.typed_return w md outerCall c rt p d rc rc1 n args u0 v u
    Ready Honest Valid Fn Low Site Chosen Agreed Room Passed Entered Inside Under Exit Links Th Lim Lo
    Apart Cell ground rest rs acts label blk sent Chain Search Ground Match Block Row Origin
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Held) (SelectRuntime.function_lower (J.base w))
    K ro m lend hs from next (Rets vals) Buffers Snaps Layout Fits Loan Map Bp Frame Protected)
    as (t & events & Run & Sp & Back & Delivered & Mirrors & Saves & Reply).
  exists vals,t,events. split; [exact Step|].
  pose proof (SelectBufferRet.frame_saves _ _ _ (body_frame _ _ _ _ _ Body)) as Saved.
  split; [exact Run|]. split; [exact Sp|]. split; [exact Back|]. split; [exact Delivered|].
  split; [exact Mirrors|]. split; [exact (Saves Saved)|].
  exact (Reply arrays Saved (SelectRetained.objects_at _ _ _ _ _ _ _ _ Held)).
Qed.
End Return.
