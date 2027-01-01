(** A service can free an object that the caller checked earlier. The
    validator clears those checks at a raw call. The replay keeps the
    caller's bindings and recovers its history across the return. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Validate Sites
  Walk Steps Identity Invariant Single Persistence Doomed ExternalCalls ExternalMachine.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectDriver
  SelectLiveness LocatedSharedCaps OpenIR OpenLocated OpenReplay.
From Backend Require SelectRuntime.
From Backend Require Import OpaqueService ServiceLink.
From Backend Require ServiceOld.
Import ListNotations.
Local Open Scope Z_scope.

Lemma scope ge md c x e : checked_module md -> at_lower ge c x ->
  returned_env (dest x) (answer x) (fr_env (c_frame c)) = Some e ->
  persists (c_mem c) (after x) -> sinv ge md c -> sinv ge md (resume_ir c x e).
Proof.
  intros V (Good & At & _) Bind Keep [[Shape Valid] Callers].
  destruct Valid as [Bad|Scope]; [contradiction|].
  unfold shaped in Shape. cbv zeta in Shape. rewrite At in Shape. unfold source in Shape.
  destruct Shape as (M & Reach & b & k & B & Bound & Suffix & Jump).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (Nth & Rest & Len).
  split; [|exact (callers_mem _ _ _ _ _ Callers Keep)]. split.
  - split; [exact M|]. split; [exact Reach|]. exists b,(S k). auto.
  - right. refine (scope_step _ _ (c_frame c) (c_frame (resume_ir c x e)) _ _ _ _ _
      (code x) V M eq_refl Reach B Nth _ _ _ Keep _ Scope).
    + rewrite At. unfold source. rewrite Suffix. exact (point_site_exec _ _ _ _ _ B Bound).
    + cbn [resume_ir c_frame fr_fn fr_at]. unfold target. rewrite <- Rest. exact (point_site_exec _ _ _ _ _ B Len).
    + unfold code. rewrite raw_call_defs. exact (fun a N => returned_env_other _ _ _ _ _ Bind N).
    + discriminate.
Qed.

Lemma facts ge md c x e : at_lower ge c x ->
  InterpPersistence.I.inv ge md (c,0) -> InterpPersistence.I.inv ge md (resume_ir c x e,0).
Proof.
  intros (Good & At & _) [(M & Locals & Point) Stack]. split; [|exact Stack].
  destruct Point as [Bad|Point]; [contradiction|]. unfold source in At.
  apply (InterpPersistence.I.parked_resume ge md (after x)
    (mkFrame (fr_fn (c_frame c)) (fr_env (c_frame c)) (fr_locals (c_frame c)) None (target x)) e).
  destruct (InterpPersistence.I.point_ok_exec_inv _ _ _ _ _ _ _ Point At)
    as (E & b & out & k & Pass & Block & Exit & Jump & Pos & Walk).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Pos)) as (_ & Rest & _).
  split; [exact M|]. split; [exact Locals|]. split; [reflexivity|].
  exists E,(label x),(rest x),(branch x),b,out,(S k).
  repeat (split; [assumption || reflexivity|]). split; [symmetry; exact Rest|].
  eapply InterpPersistence.I.walks_after; [exact Walk|reflexivity|reflexivity].
Qed.

Section Replay.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable R : named.

Lemma justified_move ge md ev c d : checked_module md -> ge_module ge = md ->
  OpaqueService.step extra (forget R) svc ge ev c d ->
  persists (c_mem c) (c_mem d) -> objects_fit (m_regions (c_mem c)) -> objects_fit (m_regions (c_mem d)) ->
  justified ge md c -> justified ge md d.
Proof.
  intros V G. destruct ev as [x|]; [|exact (justified_step _ _ _ _ _ V G)].
  intros (e & (Site & _ & _ & _ & Bind) & ->) Keep _ _ (Scope & Facts & _).
  split; [exact (scope _ _ _ _ _ V Site Bind Keep Scope)|].
  split; [exact (facts _ _ _ _ _ Site Facts)|]. intro Bad. contradiction Bad. reflexivity.
Qed.

Lemma history md ge log c d : validated md -> plain_module md -> ge_module ge = md ->
  path extra svc R ge log c d -> tracked md c -> tracked md d.
Proof.
  intros V Plain G Run. induction Run as [log c d Move|c|]; auto.
  destruct (proj1 (project extra svc R ge c d) (ex_intro _ log Move)) as [[x|] Step].
  - destruct Step as (e & (Site & _ & _ & _ & Bind) & ->). intro Track.
    exact (keep_history _ _ _ _ _ V Track Site Bind).
  - exact (open_track _ _ _ _ _ V Plain G Step).
Qed.

(** The invariant needs a path to the current state, but the next
    instruction does not inspect the sequence of earlier services. *)
Definition replay md ge c l :=
  objects_fit (m_regions (lc_mem l)) /\ freed_empty (m_regions (lc_mem l)) /\
  (checked_module md -> exists state fuel init first log,
    starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
    path extra svc R ge log init state /\ invariant needed (layout_of md) md state l /\ justified ge md state).

Lemma start w md ge c fuel init l : validated md -> plain_module md -> no_dropped_reads md ->
  SelectRuntime.ready w md c ->
  starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init l -> replay md ge c l.
Proof.
  intros V Plain Reads Ready Start. pose proof Start as (fr & st & Frame & Load & -> & ->).
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  destruct (SelectRuntime.initial_regions _ _ _ Ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  eexists _, fuel, _, _, []. split; [exact Start|]. split; [apply stay|]. split.
  - exact (initial needed _ _ _ (call_arguments c,call_arguments c) _ _ [] [] _ _
      (needed_layout md V Plain Reads) V M Frame Load (empty_stack _ _)).
  - exact (justified_entry _ _ _ _ _ _ _ Valid M Frame).
Qed.

Theorem member md ge c l next ev : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> replay md ge c l ->
  lstep_with extra (forget R) svc ge (layout_of md) ev l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> replay md ge c next.
Proof.
  intros V Plain Reads [G _] M (Before & _ & Old) Step Keep Fit Empty.
  split; [exact Fit|]. split; [exact Empty|]. intro Valid.
  destruct (Old Valid) as (state & fuel & init & first & log & Start & Run & Link & Facts).
  subst md. pose proof Start as (fr & st & Frame & _ & -> & _).
  assert (Track : tracked (ge_module ge) state).
  { eapply history; [exact V|exact Plain|reflexivity|exact Run|].
    split; [constructor|exact (entry_history _ _ (_,_) _ V Plain M Frame)]. }
  destruct (OpaqueService.simulate_cut _ _ _ _ _ _ _ _ V Plain Reads Track Link Step)
    as (d & Move & _ & New & _).
  destruct (proj2 (project extra svc R ge state d) (ex_intro _ ev Move)) as [more Edge].
  eexists d,fuel,_,first,(log ++ more). split; [exact Start|].
  split; [eapply join; [exact Run|now apply single]|]. split; [exact New|].
  assert (A : c_mem state = lc_mem l) by (inversion Link; reflexivity).
  assert (B : c_mem d = lc_mem next) by (inversion New; reflexivity).
  eapply (justified_move _ _ _ _ _ Valid eq_refl Move); rewrite ?A,?B; assumption.
Qed.

Corollary plain md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> replay md ge c l ->
  open_lstep (forget R) ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> replay md ge c next.
Proof. exact (member md ge c l next None). Qed.

(** A service already supplies the memory facts needed by the replay.
    The universal bound mentions only the result binding. We instantiate
    it with the caller's own name without resolving a service symbol. *)
Lemma imported md ge c l next x : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> replay md ge c l ->
  lstep_with extra (forget R) svc ge (layout_of md) (Some x) l next -> replay md ge c next.
Proof.
  intros V Plain Reads Env M Old Step.
  refine (member _ _ _ _ _ _ V Plain Reads Env M Old Step _ _ _).
  all: destruct Step as (s0 & s1 & s2 & v & _ & (_ & _ & _ & Bound & _) & _ & _ & ->);
    specialize (Bound (mkCallSite (label x) (dest x) (fn_name (call_function c))
      (args x) (rest x) (branch x)) eq_refl).
  { exact (proj2 (LinkedIR.library_rows_roots _ _ _ _ _ _ _ Bound)). }
  all: destruct Bound as (born & extended & src & wr & rel & ys & G & _ & Release & Local & _);
    assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Old) (proj1 (proj2 Old)));
    destruct (grows_memory _ _ _ G Ok) as ((Fit & Empty) & _ & _ & _ & New);
    destruct Local as (_ & Regions & _); intros b r Found;
    destruct (Regions _ _ Found) as (old & Was & [->|(Can & _ & _ & ->)]).
  - exact (Fit _ _ Was).
  - split; [exact (proj1 (Fit _ _ Was))|]. apply in_app_iff in Can as [Free|Born].
    + destruct (Release _ Free) as (_ & obj & Before & _ & _ & Limit).
      exact (Z.le_trans _ _ _ Limit (proj2 (proj1 Ok _ _ Before))).
    + exact (proj2 (New _ Born)).
  - exact (Empty _ _ Was).
  - reflexivity.
Qed.

(** Some consumers start from a run of the allocated machine without
    a validator invariant. The simulated path supplies both the live
    names and the variadic snapshot at its last instruction. *)
Definition located_run ge lo := clos_refl_trans lconfig
  (fun a b => exists ev, lstep_with extra (forget R) svc ge lo ev a b).

Theorem allocated md : validated md -> plain_module md -> no_dropped_reads md ->
  forall ge f xs m fuel init first, ge_module ge = md -> In (IFunc f) md ->
  starts (layout_of md) f xs m fuel init first -> forall l, located_run ge (layout_of md) first l ->
  exists c log, path extra svc R ge log init c /\ tracked md c /\
    invariant needed (layout_of md) md c l /\ snapshot_agrees (layout_of md) c l.
Proof.
  intros V Plain Reads ge f xs m fuel init first <- M (fr & st & Frame & Load & -> & ->) l Run.
  set (md := ge_module ge) in *. set (lo := layout_of md) in *.
  assert (Sim : forall a b, located_run ge lo a b -> forall c, tracked md c ->
    invariant needed lo md c a -> snapshot_agrees lo c a ->
    exists d log, path extra svc R ge log c d /\ tracked md d /\ invariant needed lo md d b /\ snapshot_agrees lo d b).
  { intros a b H. induction H as [a b [ev Step]|a|a b z P Left Q Right]; intros c T I Cut.
    - destruct (OpaqueService.simulate_cut _ _ _ _ _ _ _ _ V Plain Reads T I Step) as (d & IR & More).
      destruct (proj2 (project extra svc R ge c d) (ex_intro _ ev IR)) as [log Edge].
      exists d,log. split; [now apply single|exact More].
    - exists c,[]. split; [apply stay|auto].
    - destruct (Left c T I Cut) as (d & x & A & U & J & C).
      destruct (Right d U J C) as (e & y & B & Rest).
      exists e,(x ++ y). split; [eapply join; eassumption|exact Rest]. }
  refine (Sim _ _ Run _ _ _ (packet_cut _ _ (xs,xs) _ _ _ _ _ _ Frame)).
  - split; [constructor|exact (entry_history _ _ (xs,xs) _ V Plain M Frame)].
  - exact (initial needed _ _ _ (xs,xs) _ _ [] [] m fuel (needed_layout md V Plain Reads) V M Frame Load (empty_stack _ _)).
Qed.

(** A core step contributes nothing to the trace. A service contributes
    exactly its own event. A named crossing instead carries its callee's
    trace, so this lemma excludes named imports. *)
Definition emitted ge m ev : trace := match ev with None => [] | Some x => [(ge,m,x)] end.

Lemma advance ge ev c l next : let md := ge_module ge in let lo := layout_of md in
  checked_module md -> plain_module md -> no_dropped_reads md ->
  tracked md c -> invariant needed lo md c l -> justified ge md c ->
  lstep_with extra no_import svc ge lo ev l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem l)) -> objects_fit (m_regions (lc_mem next)) ->
  exists d, edge extra svc R ge (emitted ge (lc_mem l) ev) c d /\ tracked md d /\
    invariant needed lo md d next /\ justified ge md d.
Proof.
  intros md lo V Plain Reads Track Link Facts Step Keep Fit Fit'.
  destruct (OpaqueService.simulate_cut _ _ _ _ _ _ _ _ (proj1 V) Plain Reads Track Link Step)
    as (d & Move & NewTrack & New & _).
  assert (A : c_mem c = lc_mem l) by (inversion Link; reflexivity).
  assert (B : c_mem d = lc_mem next) by (inversion New; reflexivity).
  assert (Edge : edge extra svc R ge (emitted ge (lc_mem l) ev) c d).
  { rewrite <- A. destruct ev as [x|].
    - destruct Move as (e & Reply & ->). now apply service.
    - change (open_step no_import ge c d) in Move. destruct Move; [now apply core|contradiction]. }
  exists d. split; [exact Edge|]. split; [exact NewTrack|]. split; [exact New|].
  destruct (proj1 (project extra svc R ge c d) (ex_intro _ _ Edge)) as [tag IR].
  eapply (justified_move _ _ _ _ _ V eq_refl IR); rewrite ?A,?B; assumption.
Qed.
End Replay.

Theorem disabled_replay extra L md ge c l :
  replay extra disabled (ServiceLink.linked extra disabled L) md ge c l <->
  open_replay (LinkedIR.E_link_roots extra L) md ge c l.
Proof.
  split; intros (Fit & Empty & Run); split; [exact Fit| |exact Fit|]; split; [exact Empty| |exact Empty|]; intro Valid.
  - destruct (Run Valid) as (d & fuel & init & first & log & Start & Path & More).
    apply ServiceOld.old_path in Path as [_ Old]. exists d,fuel,init,first. auto.
  - destruct (Run Valid) as (d & fuel & init & first & Start & Path & More).
    exists d,fuel,init,first,[]. split; [exact Start|]. split; [apply ServiceOld.old_path; auto|exact More].
Qed.
