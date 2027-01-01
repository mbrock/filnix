(** A callee with a setjmp site must deliver the tuple and remove its
    own jump buffers. We inspect the tuple just after the status store.
    The same execution then runs the epilogue and restores the caller's
    list of live jump buffers. *)
From Stdlib Require Import String List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Jumps Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64Frame Amd64StaticUsesLines SelectTerms SelectRep
  SelectFootprint SetjmpSites SetjmpReturn SetjmpExit ResultArea ResultExit
  SelectBuffer SelectBufferStore SelectBufferTyped.
From Backend Require SelectRuntime SelectInv SelectReturn SetjmpContract.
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

(** The caller passes the address at the call. The callee keeps a copy
    in its frame even after it reuses the argument registers. *)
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
Hypothesis Entered : enters v (call_machine c).
Hypothesis Inside : stack u0 <= stack outer.
Hypothesis Under : top_link s s <> 0 -> stack u0 <= top_link s s.
Hypothesis Exit : at_exit rc s u.
Hypothesis Links : SelectInv.callers_linked (J.base w) outer s u.
Hypothesis Th : tls s = tls outer.
Hypothesis Lim : limit s = limit outer.
Hypothesis Lo : limit s <= stack s + 8 + stack_slack.
Hypothesis Apart : tls s + 24 <= stack s + 8 \/ stack outer + 8 <= tls s.
Hypothesis Cell : returns_at rc s u (SelectBuffer.base c).

(** The runtime tracks snapshots independently of the return values.
    The caller's buffers must remain outside the borrowed area. *)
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
Hypothesis Tables : SelectRuntime.metadata_kept (J.base w) outer u.

Theorem typed_result T K ro m lend hs from next o :
  (forall x z, area c n x -> J.registered w u z \/ offered u (tls s) z -> ~ J.private_buffer w z x) ->
  (forall x z, area c n x -> J.registered w u z -> ~ in_snapshot z x) ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> loan lend c n ->
  (forall x, area c n x -> mapped u x = true) ->
  regs u RBP = stack s - 8 -> frame_placed (rc_cx rc) u ->
  SelectBufferTyped.inputs T K ro m c n u rt rc sent o ->
  exists t0, forward rt hs (SelectBufferStore.prefix rc sent) None u = Some (None,t0,[]) /\
    installed T K ro m c n u lend t0 o /\
    exists t events, run_from rt hs (rpjump_lines rc from next (PReturnBuffer sent)) 0 None u =
      Some (Returned (SelectReturn.caller_pc s),t,events) /\
      stack t = wrap S64 (stack s + 8) /\ get_reg S64 RBP t = get_reg S64 RBP s /\
      mirrors w (tls s) rest rs t.
Proof.
  intros Buffers Snaps Layout Fits Loan Map Bp Frame Inputs.
  destruct (install md (module_symbols md) p blk sent T K ro m c n u lend rt hs rc o
    Valid Fn Low Agreed Block Row Layout Fits Loan Cell Map Bp Frame Inputs) as (t0 & Run & Done).
  exists t0. split; [exact Run|]. split; [exact Done|].
  exact (ResultExit.area_result w md outerCall rt f p d rc Ready Honest Valid Fn Low Site Chosen
    rc1 n args u0 v (call_machine c) u Agreed Room Passed Entered Inside Under Exit Links Th Lim Lo
    Apart Cell ground rest rs acts label Chain Search Ground Match blk sent Block Row Origin Tables
    hs from next None t0 [] Buffers Snaps Run).
Qed.
End Return.
