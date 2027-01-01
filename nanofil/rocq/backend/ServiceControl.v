(** The named function send calls the unnamed service at 4096. Its
    caller receives 42 and the heap cell contains 13. The trace must
    retain this event even though the caller sees a named return. *)
From Stdlib Require Import List ZArith String Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import OpenIR LinkedIR.
From Backend Require Import OpaqueService ReplayWitness ServiceLink ServiceOld.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition stop := resume_ir cfg reply (put (TAtom "r") (WInt 42) (fr_env (c_frame cfg))).
Definition stamp : trace := [(ge,heap,reply)].
Definition site := mkCallSite (label reply) (dest reply) (fn_name send)
  [Arg P (Tmp (TAtom "p")); Arg W (Tmp (TAtom "x"))] [] (branch reply).
Definition initial := mkFrame send [(TAtom "x",WInt 13);(TAtom "p",fn)] [] None (Enter (TAtom "entry") None).

Lemma leaf R : edge [root] save R ge stamp cfg stop.
Proof.
  unfold stop. apply (service _ _ _ _ cfg reply). split; [vm_compute; repeat split|]. split; [vm_compute; reflexivity|]. split.
  - split; [reflexivity|]. split; [eexists; reflexivity|]. split; [eexists; reflexivity|].
    exists 13. repeat split.
  - split; [exact bounded|vm_compute; reflexivity].
Qed.

Lemma body R : path [root] save R ge stamp (mkConfig initial [] heap (-1)) stop.
Proof.
  eapply join with (left:=[]) (right:=stamp) (d:=cfg); [|now apply single,leaf].
  eapply join with (left:=[]) (right:=[]).
  - apply single,core,step_next. vm_compute. reflexivity.
  - apply single,core,step_next. vm_compute. reflexivity.
Qed.

Example nested (L : links) caller : L caller (fn_name send) = Some (ge,send) ->
  depth [root] save L 1 stamp caller site [fn;WInt 13] heap (Ret (WInt 42)) written /\
  ~ depth [root] save L 0 stamp caller site [fn;WInt 13] heap (Ret (WInt 42)) written /\
  ~ linked [root] disabled L stamp caller site [fn;WInt 13] heap (Ret (WInt 42)) written /\
  load_bytes written 64 4 = 13.
Proof.
  intro Link. split.
  - cbn [depth]. unfold ServiceLink.extend. change (site_name site) with (fn_name send). rewrite Link.
    split; [reflexivity|]. split; [vm_compute; reflexivity|].
    exists [fn;WInt 13],None,initial,(-1),stop,(Ret (WInt 42)).
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [lia|].
    split; [apply body|]. vm_compute. repeat split.
  - split; [intros [_ [Bad _]]; discriminate|]. split; [rewrite old_link; intros [Bad _]; discriminate|reflexivity].
Qed.

(** Even a named effect allowed to report arbitrary outcomes cannot
    account for the first step from the checked raw call. *)
Example no_old_path E : ~ open_reachable E ge cfg stop.
Proof.
  assert (Only : forall d, open_reachable E ge cfg d -> d = cfg).
  { intros d Run. remember cfg as c eqn:Eq in Run. induction Run.
    - subst x. exfalso. exact (no_old_step ge cfg reply ltac:(repeat split) E _ H).
    - exact Eq.
    - apply IHRun2. now apply IHRun1. }
  intro Run. specialize (Only _ Run). discriminate.
Qed.

(** Choosing different fuel or a more permissive effect cannot produce
    a return of send in the old model. Its only two steps before the
    service are entering the block and checking the pointer. *)
Lemma old_body E fuel ir raw : fuel < 0 -> open_reachable E ge (mkConfig initial [] heap fuel) ir ->
  ~ final ge ir raw.
Proof.
  intros Neg Run End. apply clos_rt_rt1n in Run. unfold final in End.
  assert (Nonzero : (fuel =? 0)%Z = false) by (apply Z.eqb_neq; lia).
  destruct Run as [|d last One Tail].
  - unfold Semantics.step in End. cbn [initial fr_at c_frame c_fuel] in End. rewrite Nonzero in End. discriminate.
  - inversion One as [a z Core|a s xs o t e Site]; subst.
    2: { destruct Site as [(_ & Bad & _)|(_ & q & b & Bad & _)]; discriminate. }
    inversion Core as [a z Move|a q k b Move]; subst;
      unfold Semantics.step in Move; cbn [initial fr_at c_frame c_fuel] in Move; rewrite Nonzero in Move; try discriminate.
    injection Move as <-. destruct Tail as [|d last Two Rest]; [discriminate|].
    inversion Two as [a z Step|a s xs o t e Site]; subst.
    2: { destruct Site as [(_ & Bad & _)|(_ & q & b & Bad & _)]; discriminate. }
    inversion Step as [a z Move|a q k b Move]; subst; try discriminate.
    injection Move as <-. destruct Rest as [|d last Three Rest]; [discriminate|].
    match type of Three with
    | open_step _ _ ?c _ => exact (no_old_step ge c reply ltac:(repeat split) E _ Three)
    end.
Qed.

Example no_old_return (L : links) caller o t : L caller (fn_name send) = Some (ge,send) ->
  ~ E_link_roots [root] L caller site [fn;WInt 13] heap o t.
Proof.
  intros Link [[|n] Eff].
  - destruct Eff as [Absent _]. change (site_name site) with (fn_name send) in Absent. congruence.
  - cbn [E_n_roots] in Eff. unfold extend_roots in Eff.
    change (site_name site) with (fn_name send) in Eff. rewrite Link in Eff.
    destruct Eff as (_ & _ & ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Run & _ & End & _).
    vm_compute in Conv. injection Conv as <- <-. vm_compute in Frame. injection Frame as <-.
    exact (old_body _ _ _ _ Neg Run End).
Qed.
