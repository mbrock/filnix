(** An unnamed function must not acquire a pointer to the caller's local
    objects. We follow the caller from its ordinary entry to the raw
    call, including any named calls that have already returned. *)
From Stdlib Require Import List ZArith Bool Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate Machine Steps Dominance
  Walk Invariant Evidence Single ExternalMachine.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps
  SelectTerms SelectDriver SelectInv SelectRouting SelectCrossEdge Amd64File Amd64AuditCompiler
  ImageViews ServiceRequest.
From Backend Require LocalNested LocalPush LocalPath Marked InitialCaps PrivateHeap PrivateCalls
  ImageExtended DirectManifest NextChoice SelectTyped LiveCut BufferedOrigin PacketRun
  SelectRuntime SelectLiveness SelectTrack OpenLocated ServiceCallerCuts.
Import ListNotations.
Local Open Scope Z_scope.

(** The validator excludes checked addresses from the arguments of a
    raw call. This rule applies even when no name identifies the callee. *)
Lemma raw_sources {count} (files : Fin.t count -> file) ge m ir q :
  valid (ge_module ge) = Some true -> LocalPush.state files ge m ir ->
  fr_at (c_frame ir) = source q -> evaluated ge ir q ->
  InitialCaps.sources_ok ge (actual q) (c_mem ir).
Proof.
  intros V (_ & _ & (_ & M & _ & D & R & _) & [((G & Aux & _) & (Env & _) & _) _] & _) At Args.
  unfold source,code in At. rewrite At in R.
  inversion R as [| |b k ins Found Reach K Bound Scope]; subst.
  pose proof (proj1 (find_block_in _ _ _ Found)) as B.
  pose proof (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))) as I.
  pose proof (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V M B))) as U.
  apply forallb_forall with (x:=code q) in U; [|exact I].
  pose proof (proj1 (LocatedBindings.restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=b) in P; [|exact B]. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=code q) in P; [|exact I].
  apply andb_true_iff in P as [_ Pass]. apply andb_true_iff in U as [_ Uses].
  pose proof (Marked.clean_args _ _ _ _ _ _ _ _ V M Env Pass Uses Args) as Clean.
  apply LocalPath.initial. split; [exact G|]. split; [exact Aux|].
  intros p Member. exact (proj1 (Forall_forall _ _) Clean _ Member).
Qed.

Section Caller.
Context {count : nat}.
Variable raw : Fin.t count -> file.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable i : Fin.t count.
Let md := program (files i).
Let ge := env (files i).
Let lo := layout_of md.

(** We replay the located path in the IR before checking the arguments.
    Only the operands of the raw call need to agree with their homes.
    The earlier returns preserve registration of the private roots. *)
Theorem sources extra first w c l q :
  LocalNested.targets files L -> ge_free ge = free_res -> program_ok md ge ->
  ImageExtended.entry_account files V L first i c BufferedOrigin.ordinary ->
  PrivateHeap.registered extra (call_memory c) ->
  SelectRuntime.ready w md c ->
  OpenLocated.open_reached (LinkedIR.E_link_roots extra L) md ge c l ->
  lf_at (lc_frame l) = source q -> evaluated ge (config_of lo l) q ->
  In (IFunc (lf_fn (lc_frame l))) md /\ (ImageExtended.needs files L i ->
    PrivateHeap.registered extra (lc_mem l) /\ InitialCaps.sources_ok ge (actual q) (lc_mem l)).
Proof.
  intros Targets Free (Valid & Plain & Reads & Module & Canon) Account Roots Ready
    (fuel & init & first0 & _ & (fr & st & Frame & Load & -> & ->) & Path) Site Args.
  destruct (SelectTyped.fixed_inputs _ _ _ Valid Ready) as (M & Bytes & Ptr & ArgsIn).
  pose proof (proj2 (SelectRuntime.initial_regions _ _ _ Ready)) as Empty.
  assert (Typed : Forall2 LocatedResult.form (map fst (fn_params (call_function c)))
    (firstn (length (fn_params (call_function c))) (call_arguments c))).
  { assert (Bound : Forall LocatedMemory.bounded_word (firstn (length (fn_params (call_function c))) (call_arguments c))).
    { apply Forall_forall. intros x Hit. eapply Forall_forall; [exact Ptr|].
      rewrite <- (firstn_skipn (length (fn_params (call_function c))) (call_arguments c)). apply in_or_app. now left. }
    clear - Bound ArgsIn. unfold LocatedTyped.canonical_args in ArgsIn.
    induction ArgsIn; [constructor|]. inversion Bound; subst. constructor; [destruct H as [C _]; destruct x,y; first [exact C|assumption]|auto]. }
  change (packet_frame (call_function c) (LiveCut.args_of BufferedOrigin.ordinary c) = Some fr) in Frame.
  destruct (PacketRun.packet_run _ _ Valid Plain Reads _ _ _ _ _ _ _ Module M Frame Load _ Path)
    as (d & Run & Inv & _).
  split; [destruct Inv; cbn; assumption|]. intro Need.
  assert (Valid' : valid (ge_module ge) = Some true) by now rewrite Module.
  assert (M' : In (IFunc (call_function c)) (ge_module ge)) by now rewrite Module.
  pose proof (LiveCut.start raw V providers i BufferedOrigin.ordinary c fr fuel first Valid' M' Bytes Empty Typed Frame Account Need) as Initial.
  destruct (PrivateCalls.reached files L extra _ _ _ _ Targets Valid' Free Canon
    (proj1 (proj2 Initial)) Roots Initial Run) as [State Kept].
  destruct Inv as [f e store ls why pt cs ds m ticks defs Member Stack R Cov Agree].
  cbn [lc_frame lf_at] in Site. subst pt.
  pose proof (SelectLiveness.needed_layout _ Valid Plain Reads) as Layout.
  assert (Same : agree (fun n => In n (value_temps (Tmp (operand q) :: map arg_value (args q)))) e
    (view (lo_place lo f) store)).
  { intros n U. apply Agree. split; [exact (operands _ _ _ _ Valid Member R n U)|
      exact (proj1 (reads _ _ _ Layout _ _ _ Member R) n U)]. }
  split; [exact Kept|]. refine (raw_sources files ge _ _ q Valid' State eq_refl _).
  exact (eq_trans (LocatedLive.arguments ge _ _ _ _ Same) Args).
Qed.

(** The ordinary entry and the image already supply the laws for local
    storage. The path through the check extends the same recorded prefix
    to the state where the caller reads its arguments. *)
Theorem laws extra first D c os {rt} (a : addresses rt (output_lines os))
    (route : routing a) l pc u lower q :
  let w := active_world V i D in
  LocalNested.targets files L -> ge_free ge = free_res -> ImageExtended.view_laws files V i ->
  ImageExtended.entry_account files V L first i c BufferedOrigin.ordinary ->
  PrivateHeap.registered extra (call_memory c) ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u ->
  SelectLiveness.local_path ge lo [] l lower -> at_lower ge (config_of lo lower) q ->
  evaluated ge (config_of lo lower) q -> local_objects (lf_fn (lc_frame lower)) <> [] ->
  2^47 <= fst (SelectRuntime.local_space w) /\ SelectRuntime.stable w /\
  PrivateHeap.registered extra (lc_mem lower) /\ InitialCaps.sources_ok ge (actual q) (lc_mem lower).
Proof.
  intros w Targets Free [High Stable] Account Roots
    Cut Steps (_ & Site & _) Args Local.
  destruct (ServiceCallerCuts.ordinary extra L w md os a ge route [] c l pc u Cut)
    as [[_ Inv] [_ Path]].
  destruct Inv as [Ready _ _ _ _ _ _ _ Program _ _].
  pose proof (SelectTrack.extend_run _ _ _ _ _ _ Path
    (OpenLocated.lift_run _ _ _ _ _ (SelectLiveness.local_run _ _ _ _ _ Steps))) as Run.
  destruct (sources extra first w c lower q Targets Free Program Account Roots Ready Run Site Args)
    as [Member Safe].
  assert (Here : exists g, In (IFunc g) md /\ local_objects g <> []) by now exists (lf_fn (lc_frame lower)).
  split; [exact (High Here)|]. split; [exact (Stable Here)|].
  exact (Safe (ImageExtended.own files L i _ Member Local)).
Qed.
End Caller.
