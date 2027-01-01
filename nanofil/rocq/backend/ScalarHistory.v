(** A direct call saves the source suffix that the return must restore.
    The caller can cross source marks while the address stays in RDX
    and its lower stays in RCX. The adapter and its private caller follow the
    same steps, even though they have different entry contracts. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Fuse Regs Amd64Flow Amd64File Amd64AuditCompiler
  Located Gimso SelectRep SelectTerms SelectDriver SelectInv SelectLiveness SelectTrack
  SelectForwardWindow SelectImportLane SelectCopy.
From Backend Require CallNormalize DispatchNormalize SelectLocalState SelectRetained SelectResult
  SelectForwardTrace SelectForwardKeep OpenLocated OpenReplay LocatedReplay RootLocalReturn
  Ledger History SelectReleaseLocals SelectReserved.
From Nanofil Require Identity.
Import ListNotations.
Local Open Scope list_scope.

Lemma function lf nf : scalar_shift lf nf -> lf_fn nf = lf_fn lf.
Proof. destruct 1; reflexivity. Qed.

Lemma point lf nf : scalar_shift lf nf -> (forall n p, lf_at nf <> Enter n p) -> forall n p, lf_at lf <> Enter n p.
Proof. destruct 1; [auto|intros; discriminate]. Qed.

Section Return.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

(** A pointer's lower has not reached its home yet. The collector skips
    that destination until the private caller completes the moves. *)
Definition skip d := match d with SelectResult.Plain _ => [] | SelectResult.Pair n => [n] end.
Definition pending_at root l v rc pop d := match d with
  | SelectResult.Plain _ => pending_moves w md os a root l v rc pop (General d)
  | SelectResult.Pair n => pair_pending w md os a root l rc n pop v end.

(** The return has already written the result to the located store.
    Crossing the marks leaves that store, the heap and the budget alone.
    The private caller supplies the moves and the public caller owns the roots. *)
Lemma transport c root lf nf cs m fuel out v rc d pop :
  let raw := mkLConfig (with_store lf out) cs m fuel in
  let next := mkLConfig (with_store nf out) cs m fuel in
  scalar_shift lf nf -> program_ok md ge -> body_history md raw -> vacant (lf_fn lf) (lf_at lf) ->
  frame_ready raw -> balance w true c lf cs m ->
  pending_at root raw v rc pop d ->
  SelectRetained.resident_with (skip d) w md c raw v -> SelectLocalState.live w md c raw v ->
  local_path ge lo [] raw next /\ frame_ready next /\ balance w true c nf cs m /\
  vacant (lf_fn nf) (lf_at nf) /\ pending_at root next v rc pop d /\
  SelectRetained.resident_with (skip d) w md c next v /\ SelectLocalState.live w md c next v.
Proof.
  intros raw next Move Program Body Free Frame Bank Pending Heap Live.
  unfold raw,next in *. destruct Move as [lf|f st locals b marks rest j Empty].
  - split; [apply rt_refl|]. exact (conj Frame (conj Bank (conj Free (conj Pending (conj Heap Live))))).
  - pose proof (CallNormalize.clear md ge f out locals cs b rest j m fuel marks Empty Program Body Free) as Vac.
    split; [exact (local_locations ge lo [] f out locals cs b marks rest j m fuel Empty)|].
    split; [destruct Frame as (A & B & C & _); split; [exact A|]; split; [exact B|]; split; [exact C|intros; discriminate]|].
    split; [exact Bank|]. split; [exact Vac|]. split; [|split].
    + destruct d as [d|d].
      * exact (CallNormalize.pending w md os a root f out locals cs b rest j m fuel marks rc pop d v Vac Pending).
      * exact (DispatchNormalize.pair w md os a root f out locals cs b rest j m fuel marks rc pop d v Pending).
    + destruct d as [d|d].
      * exact (CallNormalize.roots w md ge c f out locals cs b rest j m fuel marks v Empty Program Body Vac Heap).
      * exact (DispatchNormalize.roots w md ge c f out locals cs b rest j m fuel marks v d Empty Program Body Heap).
    + exact (CallNormalize.local_state w md c f out locals cs b rest j m fuel marks v Empty Live).
Qed.

(** The two public adapters start with different machine facts. Their
    histories take the same return, release the same locals and then
    cross the same source marks. We charge only the release to the ledger. *)
Lemma public E c root fr lf nf pd cs prior m fuel ret out v rc d pop locals K :
  let l := mkLConfig fr ((lf,pd)::cs) prior fuel in
  let raw := mkLConfig (with_store lf out) cs m fuel in
  let next := mkLConfig (with_store nf out) cs m fuel in
  scalar_shift lf nf -> program_ok md ge -> In (IFunc (call_function c)) md -> reached md ge c l ->
  LocatedReplay.replay md ge c l -> OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) prior ->
  local_path ge lo [] l ret -> lstep ge lo ret raw -> invalidate_locals locals (lc_mem ret) = Some m ->
  SelectReleaseLocals.released_locals K (lc_mem ret) m -> frame_ready raw -> balance w true c lf cs m ->
  pending_at root raw v rc pop d ->
  SelectRetained.resident_with (skip d) w md c raw v -> SelectLocalState.live w md c raw v ->
  lreachable ge lo raw next /\ reached md ge c next /\ LocatedReplay.replay md ge c next /\
  OpenLocated.open_reached E md ge c next /\ Ledger.account w (call_memory c) m /\
  frame_ready next /\ balance w true c nf cs m /\
  vacant (lf_fn nf) (lf_at nf) /\ pending_at root next v rc pop d /\
  SelectRetained.resident_with (skip d) w md c next v /\ SelectLocalState.live w md c next v.
Proof.
  intros l raw next Move Program Member Path Replay Actual Bank Local Step Pop Gone Control Refund Moves Heap Live.
  pose proof Program as (Valid & Plain & Keep & Env).
  pose proof (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Keep Env Member Path) as Vac.
  assert (Prefix : lreachable ge lo l raw) by (eapply rt_trans; [exact (local_run _ _ _ _ _ Local)|now apply rt_step]).
  assert (At : reached md ge c raw).
  { destruct Path as (z & init & first & Neg & Start & Reach). exists z,init,first.
    exact (conj Neg (conj Start (append_core _ _ _ _ _ Reach Prefix))). }
  pose proof (reached_body _ _ _ _ Valid Plain Keep Env Member At) as Body.
  destruct (transport c root lf nf cs m fuel out v rc d pop Move Program Body Vac Control Refund Moves Heap Live) as [Steps State].
  pose proof (local_run _ _ _ _ _ Steps) as Tail. split; [exact Tail|].
  split; [exact (proj1 (carry_path_member _ _ _ _ _ _ Valid Plain Keep Env Member At Steps))|]. split.
  - pose proof (RootLocalReturn.replay_steps md ge c l ret Program Member Replay Local) as Before.
    refine (RootLocalReturn.replay_steps md ge c raw next Program Member _ Steps).
    eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Keep|exact Env|exact Member|exact Before|now apply OpenLocated.located_core| | |].
    + exact (Identity.region_ids_persists _ _ (proj1 (Machine.invalidate_locals_kept _ _ _ Pop)) (Identity.invalidate_locals_ids _ _ _ Pop)).
    + exact (SelectReleaseLocals.fit_after _ _ _ Gone (proj1 Before)).
    + intros i r Found. destruct (proj1 (Machine.invalidate_locals_kept _ _ _ Pop) _ _ Found) as (o & Was & [->|[_ ->]]);
        [exact (proj1 (proj2 Before) _ _ Was)|reflexivity].
  - split; [eapply extend_run; [exact Actual|apply OpenLocated.lift_run; eapply rt_trans; eassumption]|].
    split; [|exact State].
    eapply Ledger.advance; [exact (Ledger.advance w _ _ _ Bank (History.same w _ _ (SelectForwardKeep.regions _ _ _ _ _ Local)))|].
    eapply History.finish; [|exact Pop]. split; [apply Identity.persists_refl|]. intros d0 older _ Spare. now apply SelectReserved.extend.
Qed.
End Return.
