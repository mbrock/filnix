(** A nested return restores a private machine frame. The public IR
    follows the same return and recovers the space the callee used. *)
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

(** The private body has no local objects at its own entry. A caller
    with live objects therefore uses the nested allocation rule. *)
Lemma public_saved c root lf cs : RootSaved.setup w md c root -> saved_locals md root lf cs -> saved_locals md c lf cs.
Proof.
  intros Ready [Done Saved]. split.
  { refine (SelectRest.extend_credit md root c _ _ _ Done).
    destruct (RootSaved.root _ _ _ _ Ready) as (_ & Frame & _).
    rewrite (RootCut.credit _ _ (RootSaved.body _ _ _ _ Ready) Frame). destruct Frame as (Pos & _). lia. }
  intro Has. destruct (Saved Has) as [[Same|Nested] Kind]; [|auto].
  exfalso. apply Has. rewrite Same,(RootSaved.body _ _ _ _ Ready).
  exact (proj1 (proj2 (proj2 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))))).
Qed.

(** The collector can still follow the older frames because the
    epilogue only changed the thread’s top link. *)
Lemma restore c root s parent before lf cs m fuel rc pl ls u v st pd links :
  RootSaved.setup w md c root -> chain md (call_machine root) ((lf,pd)::cs) s u links ->
  callers_linked w (call_machine root) s u -> SelectRuntime.word_at u (tls s) = limit s ->
  (stack (call_machine root) + 8 <= tls s \/ tls s + 24 <= stack s)%Z ->
  suspended md (call_machine root) cs parent before ls rc s s ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0%Z ->
  backed root before -> ImageOrigin.backed c v -> private_change (call_machine c) u v ->
  (forall p, (p < tls s + 16 \/ tls s + 24 <= p)%Z -> bytes v p = bytes u p) ->
  active_frame w md os a root parent (mkLConfig lf cs m fuel) before ->
  active md parent (mkLConfig (with_store lf st) cs m fuel) v ->
  active_frame w md os a root parent (mkLConfig (with_store lf st) cs m fuel) v.
Proof.
  intros Ready Chain Child Limit Apart Susp Plan Ctx Framed NZ Map Back Private Same.
  unfold ImageOrigin.backed,ImageOrigin.lent in Back. rewrite (proj1 (RootSaved.root _ _ _ _ Ready)) in Back.
  refine (restore_frame w md os a root s parent before lf cs m fuel rc pl ls u v st pd links s Chain _ _ Susp
    (Z.le_refl _) eq_refl (fun _ _ => eq_refl) Plan Ctx Framed NZ Map (RootSaved.backing _ _ _ _ Ready _ Back) _).
  - eapply (keep_nodes_metadata w root s u); [|exact Child|].
    + exact (SelectRetained.private_metadata_by _ _ _ _ _ (ColdOrigin.source_preservation w md c
        (proj2 (ColdOrigin.source_entry _ _ _) (or_intror (RootSaved.ready _ _ _ _ Ready)))) Private).
    + intros p o x Node X. destruct (Child _ _ Node) as (Hi & Sep & _). apply Same; lia.
  - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Same. lia.
  - intros. apply Same. lia.
Qed.

(** Even when the compiler erased the last source locations, the IR
    path must cross them before it can release the callee’s objects. *)
Lemma resume E mode c root l pc u ret lf cs m fuel st v resume skip locals K :
  let next := mkLConfig (with_store lf st) cs m fuel in
  PacketRoot.adapter c = true -> RootDelivery.indexed_with w md os a ge root true E mode c l pc u ->
  local_path ge lo [] l ret -> lstep ge lo ret next -> invalidate_locals locals (lc_mem ret) = Some m ->
  SelectReleaseLocals.released_locals K (lc_mem ret) m -> balance w true c lf cs m ->
  private_change (call_machine root) u v -> ImageOrigin.backed c v -> frame_ready next ->
  RootCut.phase_at w md os a skip c root next resume v ->
  SelectRetained.resident_with skip w md c next v -> SelectLocalState.live w md c next v ->
  RootCut.current w md os a ge true (RootKind.support w md os a mode) skip c root next resume v /\
  OpenLocated.open_reached E md ge c next /\ Ledger.account w (call_memory c) m.
Proof.
  intros next Test [[Facts Out Label Program Path Replay _ Anchor _ _ _ _ _] [Actual Bank]] Local Step Pop Gone Refund
    Private Back Control Phase Roots Alive.
  pose proof (RootCarry.setup _ _ _ _ _ _ Test _ Facts Anchor) as Ready.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ (RootSaved.ready _ _ _ _ Ready))) as Member.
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
    + exact (RootCarry.carry _ _ _ _ _ _ Test _ _ Ready Anchor (rt_step _ _ _ _ (RootSaved.spill _ _ _ _ _ _ Private))).
    + intros _ _. exact Control.
  - exact (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ Prefix)).
  - assert (Same : m_regions (lc_mem ret) = m_regions (lc_mem l)).
    { clear -Local. induction Local as [x y (_ & _ & H & _)|x|x y z _ A _ B]; congruence. }
    eapply Ledger.advance; [exact (Ledger.advance w _ _ _ Bank (History.same w _ _ Same))|]. eapply History.finish; [|exact Pop].
    split; [apply Identity.persists_refl|]. intros d older _ Spare. now apply SelectReserved.extend.
Qed.
End Return.
