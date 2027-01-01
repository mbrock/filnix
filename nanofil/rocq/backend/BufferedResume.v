(** A nested return restores a private machine frame. The public IR
    follows the same return and recovers the space the callee used. *)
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
Section Return.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

(** When the suspended caller owns local objects, its function must match the public call or satisfy the nested allocation rule.
    The fixed entry preserves the function even though it changes the label. *)
Lemma public_saved {how : BufferedOrigin.binding} c root lf cs u : BufferedBase.setup w md c root -> BufferedBase.anchor w md os a how c root u -> saved_locals md root lf cs -> saved_locals md c lf cs.
Proof.
  intros Setup Ready [Done Saved]. split.
  { exact (SelectRest.extend_credit _ _ _ _ _ (BufferedLoan.credit _ _ _ _ _ _ _ _ Ready) Done). }
  intro Has. destruct (Saved Has) as [[Same|Nested] Kind]; [|auto].
  destruct (BufferedEntryFunction.same _ _ _ _ how _ _ _ (BufferedBase.public _ _ _ _ Setup) Ready) as [No|Eq].
  - unfold BufferedBase.anchor,BufferedFrame.anchor,RootKind.anchor in Ready. destruct (PacketRoot.adapter c).
    + destruct Ready as (pl & i & pc & _ & _ & _ & Eq & _). exfalso. apply Has. rewrite Same,Eq. exact No.
    + destruct Ready as [(_ & (tag & need & words & res & pc & _ & Eq & _) & _) _]. exfalso. apply Has. rewrite Same,Eq. exact No.
  - split; [left; now rewrite Same|exact Kind].
Qed.

(** The collector can still follow the older frames because the
    epilogue only changed the thread’s top link. *)
Lemma restore_access c root s parent before lf cs m fuel rc pl ls u v st pd links :
  BufferedAccess.setup w md c root -> chain md (call_machine root) ((lf,pd)::cs) s u links ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  suspended md (call_machine root) cs parent before ls rc s s ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0%Z ->
  backed root before -> FixedSender.backed c v -> private_change (call_machine c) u v ->
  (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
  active_frame w md os a root parent (mkLConfig lf cs m fuel) before ->
  active md parent (mkLConfig (with_store lf st) cs m fuel) v ->
  active_frame w md os a root parent (mkLConfig (with_store lf st) cs m fuel) v.
Proof.
  intros Ready Chain Child Limit Apart Susp Plan Ctx Framed NZ Map Back Private Same.
  refine (restore_frame w md os a root s parent before lf cs m fuel rc pl ls u v st pd links s Chain _ _ Susp
    (Z.le_refl _) eq_refl (fun _ _ => eq_refl) Plan Ctx Framed NZ Map (BufferedPins.backing_access _ _ _ _ Ready _ Back) _).
  - eapply (keep_nodes_metadata w root s u); [|exact Child|].
    + exact (SelectRetained.private_metadata_by _ _ _ _ _ (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready)) Private).
    + intros p o x Node X. destruct (Child _ _ Node) as (Hi & Sep & _). apply Same; lia.
  - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Same. lia.
  - intros. apply Same. lia.
Qed.

Definition restore c root s parent before lf cs m fuel rc pl ls u v st pd links setup :=
  restore_access c root s parent before lf cs m fuel rc pl ls u v st pd links (BufferedAccess.prepared _ _ _ _ setup).

(** Even when the compiler erased the last source locations, the IR
    path must cross them before it can release the callee’s objects. *)
Lemma resume {how : BufferedOrigin.binding} E mode c root l pc u ret lf cs m fuel st v resume skip locals K :
  let next := mkLConfig (with_store lf st) cs m fuel in
  BufferedOrigin.buffered c = true -> BufferedInvoke.indexed (how:=how) w md os a ge root E mode c l pc u ->
  local_path ge lo [] l ret -> lstep ge lo ret next -> invalidate_locals locals (lc_mem ret) = Some m ->
  SelectReleaseLocals.released_locals K (lc_mem ret) m -> balance w true c lf cs m ->
  private_change (call_machine root) u v -> FixedSender.backed c v -> frame_ready next ->
  BufferedCut.phase_at w md os a skip c root next resume v ->
  SelectRetained.resident_with skip w md c next v -> SelectLocalState.live w md c next v ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) skip c root next resume v /\
  OpenLocated.open_reached E md ge c next /\ Ledger.account w (call_memory c) m.
Proof.
  intros next Test [[Facts Out Label Program Path Replay _ Anchor _ _ _ _ _] [Actual Bank]] Local Step Pop Gone Refund
    Private Back Control Phase Roots Alive.
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Ready.
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Member.
  pose proof Program as (Valid & Plain & Keep & Env).
  pose proof (local_run _ _ _ _ _ Local) as Run.
  assert (Prefix : lreachable ge lo l next) by (eapply rt_trans; [exact Run|now apply rt_step]).
  split; [|split].
  - constructor; try assumption.
    + destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first. split; [exact Neg|].
      split; [exact Start|eapply append_core; eassumption].
    + pose proof (RootLocalReturn.replay_steps md ge c l ret Program Member Replay Local) as Before.
      eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Keep|exact Env|exact Member|exact Before|now apply OpenLocated.located_core| | |].
      * exact (Identity.region_ids_persists _ _ (proj1 (Machine.invalidate_locals_kept _ _ _ Pop)) (Identity.invalidate_locals_ids _ _ _ Pop)).
      * exact (SelectReleaseLocals.fit_after _ _ _ Gone (proj1 Before)).
      * intros i r Found. destruct (proj1 (Machine.invalidate_locals_kept _ _ _ Pop) _ _ Found) as (o & Was & [->|[_ ->]]);
          [exact (proj1 (proj2 Before) _ _ Was)|reflexivity].
    + exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Facts Anchor (rt_step _ _ _ _ (BufferedSaved.spill _ _ _ _ _ _ Private))).
    + intros _. exact Control.
  - exact (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ Prefix)).
  - assert (Same : m_regions (lc_mem ret) = m_regions (lc_mem l)).
    { clear -Local. induction Local as [x y (_ & _ & H & _)|x|x y z _ A _ B]; congruence. }
    eapply Ledger.advance; [exact (Ledger.advance w _ _ _ Bank (History.same w _ _ Same))|]. eapply History.finish; [|exact Pop].
    split; [apply Identity.persists_refl|]. intros d older _ Spare. now apply SelectReserved.extend.
Qed.
End Return.
