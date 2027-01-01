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
  ResultExit SelectBufferProtect SelectBufferExit SelectBufferRet SelectBufferLeave.
Import ListNotations.
Local Open Scope Z_scope.
Module J := SetjmpContract.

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
  assert (Current : SelectRetained.demands (J.base w) md K m ro u (lc_frame l) (stack s - 8) []).
  { rewrite <- (base_pointer _ _ _ Exit). exact Live. }
  pose proof (ResultExit.within md outerCall f p Valid Fn Low rc1 n args u0 v (call_machine c)
    Agreed Room Passed Entered Inside) as Within.
  assert (Floor : limit outer - stack_slack <= stack s + 8) by lia.
  destruct (SelectBufferProtect.protected_return (J.base w) md (Item 0 f p rc Entry) outerCall c rt
    ge K ro arrays m st locals cs b a z fuel n u Ready Held Th Floor Within Low Chosen
    (body_homes _ _ _ _ _ Body) Reads Bp Current blk sent Valid Fn eq_refl Block Row Agreed Jump)
    as (ks & vals & Ret & Eval & Protected).
  destruct (SelectBufferExit.typed_return w md outerCall c rt p d rc rc1 n args u0 v u
    Ready Honest Valid Fn Low Site Chosen Agreed Room Passed Entered Inside Under Exit Links Th Lim Lo
    Apart Cell ground rest rs acts label blk sent Chain Search Ground Match Block Row Origin
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Held) (SelectRuntime.function_lower (J.base w))
    K ro m lend hs from next (Rets vals) Buffers Snaps Layout Fits Loan Map Bp Frame Protected)
    as (t & events & Run & Sp & Back & Delivered & Mirrors & Saves & Reply).
  exists vals,t,events. split.
  - change (fn_ret f = RTuple ks) in Ret.
    change (map2_option (value_x ge (view (lo_place (layout_of md) f) st)) ks [a;z] = Some vals) in Eval.
    cbn [Semantics.step jump_step cfg config_of frame_of l at_inst j lc_frame lf_fn lf_at lf_doomed
      lf_store c_frame fr_at fr_doomed fr_fn fr_env]. now rewrite Ret,Eval.
  - pose proof (SelectBufferRet.frame_saves _ _ _ (body_frame _ _ _ _ _ Body)) as Saved.
    split; [exact Run|]. split; [exact Sp|]. split; [exact Back|]. split; [exact Delivered|].
    split; [exact Mirrors|]. split; [exact (Saves Saved)|].
    exact (Reply arrays Saved (SelectRetained.objects_at _ _ _ _ _ _ _ _ Held)).
Qed.
End Return.
