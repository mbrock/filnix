(** The caller has its new IR store before the machine moves the
    result into place. We restore its roots and leave the result
    moves to the next cut. *)
From Backend Require BufferedResume BufferedReturnRoots BufferedLane BufferedTuple.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64Xmm Amd64File Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectResult
  SelectImportLane SelectDriver SelectInv SelectRelease SelectReservation SelectSpill SelectLanes.
From Backend Require SelectRuntime SelectRetained SelectForwardTrace LocatedReplay SelectMapLocal.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectLiveness SelectTrack.
From Backend Require RootLocalReturn RootSaved RootCut RootKind RootCarry RootPush RootDelivery
  PacketRoot OpenReplay OpenLocated ColdOrigin ImageOrigin Ledger History SelectReserved SelectReleaseLocals.
From Backend Require RootResume RootLane RootTuple SelectFramed AdapterCases.
Section Return.
Context {how : BufferedOrigin.binding}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.
Context (E : OpenIR.effect) (mode : routing a) (c root inner : function_call).
Let s := call_machine inner.
Let pop := packet_bytes inner.
Let inv := BufferedInvoke.indexed (how:=how) w md os a ge root E mode c.
Let leaf := BufferedBase.either w md os a how E ge mode c.

Lemma restored l pc u fr lf pd cs m fuel caller pl parent before rest links K ro arrays v resume out dest :
  let ret := mkLConfig fr ((lf,pd)::cs) m fuel in
  let next := mkLConfig (with_store lf out) cs m fuel in
  BufferedOrigin.buffered c = true -> inv l pc u -> local_path ge lo [] l ret -> lstep ge lo ret next ->
  balance w true c lf cs m -> saved_locals md c lf cs ->
  SelectRetained.retained_on w md c ret u K ro arrays ->
  SelectRetained.waiting_all w md K m ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K m (call_machine c) s u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  saved_continuation md os a s pop lf cs m fuel caller dest resume -> frame_ready next ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl -> allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller ->
  suspended md (call_machine root) cs parent before rest caller s s ->
  rc_framed caller = true -> frame_link caller parent <> 0 -> backed root before ->
  active_frame w md os a root parent (mkLConfig lf cs m fuel) before ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  chain md (call_machine root) ((lf,pd)::cs) s u links ->
  (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s) ->
  (forall q, q < tls s + 16 \/ tls s + 24 <= q -> bytes v q = bytes u q) ->
  mapped v = mapped u -> get_reg S64 RAX v = 0 -> SelectFramed.restored inner (caller_pc s) v ->
  (forall n, In (n,P) (pm_temps (lo_place lo (lf_fn lf))) -> ~ In n (Single.result_names (pd_res pd))) ->
  (BufferedBase.setup w md c root -> program_ok md ge -> In (IFunc (lf_fn lf)) md ->
    SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) -> SelectLocalState.live w md c next v ->
    SelectRetained.resident w md c next v -> FixedSender.backed c v ->
    (forall h, let t := released pop h v in
      active_frame w md os a root parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t) ->
    BufferedCut.pending_moves w md os a c root next v caller pop dest) -> leaf c next resume v.
Proof.
  intros ret next Test Now Local Step Bank Saved Roots Parents Slots Free
    (_ & Suffix & Window & Site & Point & Address & Room & Stack & _) Control Plan Ctx Susp Framed NZ Back Old
    Child Limit Chain Apart Bytes Same Clear [_ [SP [BP [Regs Top]]]] Only Finish.
  pose proof (proj1 Now) as [Facts _ _ Program Path _ Map Exit _ _ _ _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Member.
  pose proof Program as (Valid & Plain & Keep & Env).
  destruct (here _ _ _ _ _ _ _ _ Old) as (q & r & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (local_run _ _ _ _ _ Local) as Skip.
  assert (At : reached md ge c ret).
  { destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; eassumption]. }
  assert (Live : reached md ge c next).
  { destruct At as (n & init & first & Neg & Start & Reach). exists n,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; [exact Reach|now apply rt_step]]. }
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & TLS0 & _).
  assert (Private : private_change (call_machine c) u v) by
    (intros q Away; split; [apply Bytes; rewrite Thread,TLS0;lia|now rewrite Same]).
  assert (Mapped : FixedSender.backed c v) by (unfold FixedSender.backed;now rewrite Same).
  assert (Fresh : forall h, let t := released pop h v in
      active_frame w md os a root parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t).
  { intros h t. refine (BufferedResume.restore w md os a c root s parent before lf cs m fuel caller pl rest u t _ pd links
      Ready Chain Child Limit Apart Susp Plan Ctx Framed NZ Back _ _ _ Old _).
    - unfold FixedSender.backed,t. rewrite released_map. exact Mapped.
    - unfold private_change,t. rewrite released_bytes,released_map. exact Private.
    - unfold t. rewrite released_bytes. exact Bytes.
    - exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
      exact (released_body md (call_machine root) lf cs s v parent rest pl caller before pop h
        Susp ltac:(intros q Range; rewrite Bytes by lia; exact (suspended_stack _ _ _ _ _ _ _ _ Chain q Range))
        Plan Ctx Body BP Top Regs SP (proj1 Room) Stack). }
  pose proof (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Member At) as Empty.
  assert (Restored : SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v).
  { pose proof Susp as (Tail & _ & _ & _ & _ & TLS & Link & _).
    assert (Head : top_link s s = frame_link caller parent).
    { unfold top_link at 1. rewrite TLS. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Link. exact Link. }
    refine (BufferedReturnRoots.adapter_return_roots w md ge root c s parent u v caller pl pd [] lf cs m fuel out fr K ro arrays links
      Valid Plain Keep Env Ready At Step Chain Parents Roots
      (fun Top' Meta => SelectMapLocal.unlink_map _ _ _ _ _ _ _ Slots Top' Meta Same Bytes) Free Saved Bank Plan Ctx Framed
      (fun n C _ => Only n C) Point Head (eq_trans (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Tail))) TLS0)
      Apart Same Private ltac:(intros; apply Bytes; lia) _ _).
    - exists (released pop (fun _ => false) v). split; [|split; [apply released_bytes|apply released_reg; discriminate]].
      destruct (here _ _ _ _ _ _ _ _ (Fresh (fun _ => false))) as (q & r & P & Q & Body').
      cbn [lc_frame with_store lf_fn] in P,Q. rewrite Plan in P. injection P as <-. rewrite Ctx in Q. injection Q as <-.
      exact (body_frame _ _ _ _ _ Body').
    - intros _ Active. apply SelectRetained.at_cut; [exact Empty|]. eapply in_body; [exact (fun n => Point n None)|exact Active]. }
  destruct Restored as [Resident Alive]. split; [reflexivity|]. split; [exact Site|]. left. exists root.
  refine (BufferedResume.resume w md os a ge E mode c root l pc u ret lf cs m fuel out v resume [] [] K
    Test Now Local Step eq_refl _ Bank _ Mapped Control _ Resident Alive).
  - constructor; auto.
  - intros q Away. split; [apply Bytes;rewrite Thread;lia|now rewrite Same].
  - right. split; [exact Suffix|]. split; [exact Control|]. exists caller,dest,pop.
    split; [exact Room|]. split; [exact Window|].
    exact (Finish Ready Program (proj1 (RootPush.reached_ready _ _ _ _ Valid Plain Keep Env Member Live)) Empty Alive Resident Mapped Fresh).
Qed.
End Return.
