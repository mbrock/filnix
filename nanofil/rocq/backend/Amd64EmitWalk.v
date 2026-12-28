(** We follow the instructions that the processor executes between
    two points of a listing. Each fragment records the addresses,
    widths and directions of its accesses to object data. The
    fragment can end before a faulting instruction, even when the
    procedure as a whole has no result. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Inductive walk rt (hs : nat -> nat -> havoc) (code : list line) :
    nat -> nat -> machine -> list payload_event -> nat -> nat -> machine -> Prop :=
| WalkHere tick pc u :
    walk rt hs code tick pc u [] tick pc u
| WalkLabel tick pc u name events k next v :
    nth_error code pc = Some (Label (LSym name)) ->
    walk rt hs code tick (S pc) u events k next v ->
    walk rt hs code tick pc u events k next v
| WalkNext tick pc u op suffix args dst t ip events k next v :
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Continue dst,t) ->
    next_pc code pc dst = Some ip ->
    walk rt hs code (S tick) ip t events k next v ->
    walk rt hs code tick pc u (observe_payload code pc u ++ events) k next v.

Lemma walk_join rt hs code tick pc u xs j ip t ys k next v :
  walk rt hs code tick pc u xs j ip t ->
  walk rt hs code j ip t ys k next v ->
  walk rt hs code tick pc u (xs ++ ys) k next v.
Proof.
  intros W. induction W.
  - exact (fun H => H).
  - intro Tail. eapply WalkLabel; eauto.
  - intro Tail. rewrite <- app_assoc. eapply WalkNext; eauto.
Qed.

Lemma walk_arrives rt hs entry code s tick pc u xs k next v :
  walk rt hs code tick pc u xs k next v ->
  arrives rt hs entry code s tick pc u ->
  arrives rt hs entry code s k next v.
Proof.
  intros W. induction W; intro A.
  - exact A.
  - apply IHW. eapply ArriveLabel; eauto.
  - apply IHW. eapply ArriveNext; eauto.
Qed.


Lemma walk_instruction rt (hs : nat -> nat -> havoc) code tick pc u l op dst t ip :
  nth_error code pc = Some l ->
  audit_decode l = Some op ->
  audit_step rt (hs tick pc) op u = Some (Continue dst,t) ->
  next_pc code pc dst = Some ip ->
  walk rt hs code tick pc u (payload_events op u) (S tick) ip t.
Proof.
  intros At Decode Step Jump.
  replace (payload_events op u) with (observe_payload code pc u ++ []).
  + destruct (decoded_instruction _ _ Decode) as (name & suffix & args & ->).
    eapply WalkNext; [exact At| |exact Jump|constructor].
    erewrite audit_decode_sound; eauto.
  + unfold observe_payload. now rewrite At, Decode, app_nil_r.
Qed.

Lemma walk_silent rt (hs : nat -> nat -> havoc) code tick pc u l op t :
  nth_error code pc = Some l ->
  audit_decode l = Some op ->
  audit_step rt (hs tick pc) op u = Some (Continue None,t) ->
  payload_events op u = [] ->
  walk rt hs code tick pc u [] (S tick) (S pc) t.
Proof.
  intros At Decode Step Silent. rewrite <- Silent.
  eapply walk_instruction; [exact At|exact Decode|exact Step|reflexivity].
Qed.

(** ## Replaying a fragment

    We can attach a continuation to any fragment. If the continuation
    returns, the runner visits the given fragment first and prepends
    exactly its events. A continuation that cannot run to completion
    prevents the whole computation from returning. *)

Lemma walk_run rt hs code tick pc u xs k next v fuel why t tr :
  walk rt hs code tick pc u xs k next v ->
  run_at fuel rt hs code k next v = Some (why,t,tr) ->
  exists fuel' tr',
    run_at fuel' rt hs code tick pc u = Some (why,t,tr') /\
    payload_trace code u tr' = xs ++ payload_trace code v tr.
Proof.
  intro W. induction W; intro R.
  - exists fuel,tr. auto.
  - destruct (IHW R) as (n & tail & Run & Events).
    exists (S n),tail. split; [|exact Events].
    cbn [run_at]. rewrite H. exact Run.
  - destruct (IHW R) as (n & tail & Run & Events).
    exists (S n),((Z.of_nat pc,t0) :: tail). split.
    + cbn [run_at]. rewrite H, H0, H1.
      cbn [next_tick]. now rewrite Run.
    + unfold payload_trace in *. cbn [projected].
      now rewrite Nat2Z.id, Events, app_assoc.
Qed.


Lemma walk_blocked rt hs code tick pc u xs k next v :
  walk rt hs code tick pc u xs k next v ->
  (forall n, run_at n rt hs code k next v = None) ->
  forall fuel, run_at fuel rt hs code tick pc u = None.
Proof.
  intro W. induction W; intros Blocked [|fuel]; try reflexivity.
  - apply Blocked.
  - cbn [run_at]. rewrite H. apply IHW, Blocked.
  - cbn [run_at]. rewrite H, H0, H1.
    cbn [next_tick]. now rewrite (IHW Blocked).
Qed.

Lemma walk_prefix rt hs code tick pc u xs k next v :
  walk rt hs code tick pc u xs k next v ->
  exists tr, observes rt hs code tick pc u tr /\ payload_trace code u tr = xs.
Proof.
  intro W. induction W.
  - exists []. split; [constructor|reflexivity].
  - destruct IHW as (tail & Observe & Events). exists tail.
    split; [eapply ObserveLabel; eauto|exact Events].
  - destruct IHW as (tail & Observe & Events).
    exists ((Z.of_nat pc,t) :: tail). split.
    + eapply ObserveNext; eauto.
    + unfold payload_trace in *. cbn [projected]. now rewrite Nat2Z.id, Events.
Qed.

Lemma walk_stop rt hs code tick pc u xs k next v l op why t :
  walk rt hs code tick pc u xs k next v ->
  nth_error code next = Some l ->
  audit_decode l = Some op ->
  audit_step rt (hs k next) op v = Some (Stop why,t) ->
  payload_events op v = [] ->
  exists fuel tr, run_at fuel rt hs code tick pc u = Some (why,t,tr) /\
    payload_trace code u tr = xs.
Proof.
  intros W At Decode Step Silent.
  assert (End : run_at 1 rt hs code k next v = Some (why,t,[(Z.of_nat next,t)])).
  { cbn [run_at]. rewrite At, (audit_decode_sound rt _ l op v Decode), Step.
    reflexivity. }
  destruct (walk_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ W End)
    as (n & tr & R & Events).
  exists n,tr. split; [exact R|]. rewrite Events. unfold payload_trace.
  cbn [projected]. rewrite Nat2Z.id. unfold observe_payload.
  now rewrite At, Decode, Silent, app_nil_r.
Qed.

(** ## Straight runs and branches

    We use the decoder to connect consecutive instructions to
    their positions. We can also follow a complete bounds check
    up to the point where it falls through or branches away. *)

Lemma walk_advances rt hs code tick pc ops v t :
  decoded_at code pc ops ->
  Forall (fun op => forall u, payload_events op u = []) ops ->
  advances rt hs tick pc ops v t ->
  walk rt hs code tick pc v [] (tick + List.length ops) (pc + List.length ops) t.
Proof.
  revert tick pc v. induction ops as [|op ops IH]; intros tick pc v Decode Quiet Path.
  - cbn [advances] in Path. subst t. rewrite !Nat.add_0_r. constructor.
  - destruct Path as (u & Step & Rest).
    apply Forall_cons_iff in Quiet as (Silent & More).
    destruct (Decode 0 op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
    cbn [List.length]. rewrite !Nat.add_succ_r, <- !Nat.add_succ_l.
    exact (walk_join _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (walk_silent rt hs code tick pc v l op u At Read Step (Silent v))
      (IH _ _ _ (decoded_tail _ _ _ _ Decode) More Rest)).
Qed.

Definition quiet_line l :=
  forall v, match audit_decode l with
            | Some op => payload_events op v
            | None => []
            end = [].

Lemma walk_check rt hs code n pc u body dst v next :
  placed_at code pc body ->
  Forall instruction_only body -> Forall shared_line body ->
  Forall quiet_line body ->
  run_check (flags_from hs n pc) body u = Some (dst,v) ->
  resume_pc code (pc + List.length body) dst = Some next ->
  exists k, walk rt hs code n pc u [] k next v.
Proof.
  intros Here Inst. revert n pc u Here.
  induction Inst as [|l body Insn Rest IH]; intros n pc u Here Shared Quiet Run Next.
  - cbn [run_check] in Run. injection Run as <- <-.
    cbn [resume_pc List.length] in Next. rewrite Nat.add_0_r in Next.
    injection Next as <-. exists n. constructor.
  - apply Forall_cons_iff in Shared as (Shared & More).
    apply Forall_cons_iff in Quiet as (Silent & Others).
    destruct (placed_tail _ _ _ _ Here) as (Line & Tail).
    assert (Skip : observe_payload code pc u = []).
    { unfold observe_payload. rewrite Line. apply Silent. }
    destruct l as [| |op suffix args|]; try contradiction.
    cbn [run_check flags_from] in Run.
    replace ([]) with (observe_payload code pc u ++ []) by now rewrite Skip.
    destruct (check_step _ _ _) as [[[name|] t]|] eqn:Step; [| |discriminate].
    + injection Run as <- <-. exists (S n).
      eapply WalkNext; [exact Line| | |constructor].
      * exact (arrived_check_step _ _ _ _ _ _ Shared Step).
      * exact Next.
    + cbn [List.length] in Next. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Next.
      destruct (IH _ _ _ Tail More Others Run Next) as (k & Following).
      exists k. eapply WalkNext; [exact Line| | |exact Following].
      * exact (arrived_check_step _ _ _ _ _ _ Shared Step).
      * reflexivity.
Qed.


Theorem walk_guard rt hs code n pc u cx side width need al target pass fail :
  let body := guard_lines cx side width need al in
  placed_at code pc body ->
  Forall quiet_line body ->
  decides body u target pass ->
  label_pc code target = Some fail ->
  exists k v, check_keeps u v /\
    walk rt hs code n pc u [] k (if pass then pc + List.length body else fail) v.
Proof.
  intros body Here Quiet Decision Failure.
  destruct (Decision (flags_from hs n pc)) as (v & Run & Kept).
  assert (Next : resume_pc code (pc + List.length body) (if pass then None else Some target)
                   = Some (if pass then pc + List.length body else fail)).
  { destruct pass; [reflexivity|exact Failure]. }
  destruct (walk_check rt _ _ _ _ _ _ _ _ _ Here
              (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Quiet Run Next)
    as (k & Last).
  exists k,v. auto.
Qed.
