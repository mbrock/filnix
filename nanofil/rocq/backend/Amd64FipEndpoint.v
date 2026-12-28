(** A client may want more than the general return
    guarantee. We let it test an extra condition at every
    return in the control table. The client can then use
    that condition at the actual return and inspect the
    instructions that led to it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopPredecessor Amd64AuditWorld
  Amd64AuditClaims Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun
  Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck Amd64FipModel
  Amd64FipProfiles Amd64FipPositions Amd64FipNested.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Testing the return sites

    The condition receives the program counter and the
    facts at the return. The certificate for the function
    ensures that every reachable instruction has a row.
    The client can ignore code outside those rows. *)

Definition endpoint_at {A : Type} ls (tab : list (option A)) test pc :=
  match nth_error tab pc, nth_error ls pc with
  | Some (Some k), Some l =>
      match audit_decode l with
      | Some Return => test pc k
      | _ => true
      end
  | _, _ => true
  end.

Definition check_endpoints {A : Type} ls (tab : list (option A)) test :=
  forallb (endpoint_at ls tab test) (seq 0 (List.length tab)).

Lemma endpoint_accepted {A : Type} ls (tab : list (option A)) test pc k l :
  check_endpoints ls tab test = true ->
  nth_error tab pc = Some (Some k) -> nth_error ls pc = Some l ->
  audit_decode l = Some Return -> test pc k = true.
Proof.
  unfold check_endpoints. rewrite forallb_forall.
  intros Checked Row At Decode.
  assert (Range : pc < List.length tab) by (apply nth_error_Some; congruence).
  specialize (Checked pc ltac:(rewrite in_seq; lia)).
  unfold endpoint_at in Checked. now rewrite Row, At, Decode in Checked.
Qed.

(** ## One activation

    The caller chooses the remaining depth at entry.
    We use the whole file theorem to discharge every
    intervening call. The same setup supplies the facts
    for each earlier instruction we inspect. *)

Record activation rounds area n file rt p w : Prop := {
  active_file : checked_profiles rounds (stride area) file = true;
  active_name : In p (profiles file);
  active_layout : rooted_stack area (profile_bounds p) (S n) w;
  active_poll : stack_poll area w rt
}.

Definition visiting file rt link n p w :=
  visits (image file) rt link (execution (image file) rt link n) (profile_name p) (initial w).

Lemma visiting_facts rounds area n file rt link p w pc v :
  activation rounds area n file rt p w -> visiting file rt link n p w pc v ->
  exists k, profile_row rounds file p pc k /\ rooted_facts area (profile_bounds p) w k v.
Proof.
  intros [Checked Present Layout Poll] Visit.
  exact (proj2 (profile_visits _ _ _ _ _ _ _ _ _ Checked Present Layout Poll
    (profile_execution_contract _ _ _ _ _ _ Checked _) _ _ Visit)).
Qed.

Theorem execution_endpoint rounds area n file rt link p w test target t :
  activation rounds area n file rt p w ->
  check_endpoints (body_lines file) (profile_table rounds file p) test = true ->
  execution (image file) rt link (S n) (profile_name p) (initial w) target t ->
  exists pc k v h, visiting file rt link n p w pc v /\ test pc k = true /\
    rooted_facts area (profile_bounds p) w k v /\
    audit_step rt h Return v = Some (Stop (Returned target),t).
Proof.
  intros Active Accepted (pc & v & name & suffix & args & h & Seen & At & Direct & Step).
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Seen) as (k & Row & Facts).
  destruct Active as [Checked Present Layout Poll].
  destruct (profile_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  destruct (profile_instruction _ _ _ _ _ _ _ _ Control Row At Direct)
    as (op & post & Decode & _).
  rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
  destruct (audit_ret _ _ _ _ _ _ Step) as [-> _].
  exists pc,k,v,h. split; [exact Seen|]. split; [|exact (conj Facts Step)].
  exact (endpoint_accepted _ _ _ _ _ _ Accepted (proj1 Row) At Decode).
Qed.

(** ## Recovering earlier visits

    An instruction followed by another instruction has
    only one possible fallthrough edge. A jump targets a
    label instead. A call can resume only at its own
    continuation because its callee restores the return word. *)

Lemma matched_return rounds area n file rt link p w pc u l callee target t :
  activation rounds area n file rt p w -> visiting file rt link n p w pc u ->
  nth_error (body_lines file) pc = Some l -> direct_target l = Some callee ->
  execution (image file) rt link n callee (pushed u (link pc)) target t ->
  target = wrap S64 (link pc).
Proof.
  intros Active Seen At Direct Done.
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Seen) as (k & Row & Facts).
  destruct Active as [Checked Present Layout Poll].
  destruct (profile_invocation _ _ _ _ _ _ _ _ _ _ _ (link pc) _
    Checked Present Layout Poll Facts Row At Direct) as (body & May & _).
  pose proof (profile_execution_contract _ _ _ _ _ _ Checked w _ _ _ _ _
    (selected_callee _ _ _ _ _ _ _ _ _ _ May) (nested_space _ _ _ _ _ _ _ _ _ _ May)
    (nested_poll _ _ _ _ _ _ _ _ _ _ May) Done) as Result.
  exact (proj1 (profile_resume _ _ _ _ _ _ _ _ _ _ _ _ Layout May Result)).
Qed.

Lemma profile_predecessor rounds area n file rt link p w pc v name suffix args :
  activation rounds area n file rt p w ->
  visiting file rt link n p w (S pc) v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  exists u, visiting file rt link n p w pc u /\
    match direct_target (Ins name suffix args) with
    | None => exists h, procedure_step rt h (Ins name suffix args) u = Some (Continue None,v)
    | Some callee => Amd64Step.accessible S64 (push_at u) u = true /\
        execution (image file) rt link n callee (pushed u (link pc)) (wrap S64 (link pc)) v
    end.
Proof.
  intros Active Visit Line.
  change (nth_error (code (image file)) pc = Some (Ins name suffix args)) in Line.
  inversion Visit as [i Entry|i u label Seen At|
    i u op z operands h dst t next Seen At Direct Step Next|
    i u l callee target t next Seen At Direct Mapped Done Resume]; subst.
  - destruct (label_pc_source _ _ _ Entry) as (j & Eq & At). injection Eq as <-. congruence.
  - congruence.
  - destruct dst as [label|].
    + destruct (label_pc_source _ _ _ Next) as (j & Eq & Here). injection Eq as <-. congruence.
    + change (Some (S i) = Some (S pc)) in Next. injection Next as ->.
      rewrite Line in At. injection At as <- <- <-. exists u. split; [exact Seen|]. rewrite Direct. now exists h.
  - pose proof (matched_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Seen At Direct Done) as Target.
    pose proof (Resume Target) as Eq. injection Eq as <-.
    rewrite Line in At. injection At as <-. exists u. split; [exact Seen|].
    rewrite Direct. split; [exact Mapped|]. now rewrite <- Target.
Qed.

Lemma profile_previous rounds area n file rt link p w pc v name suffix args :
  activation rounds area n file rt p w ->
  visiting file rt link n p w (S pc) v ->
  nth_error (body_lines file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  exists h u, visiting file rt link n p w pc u /\
    procedure_step rt h (Ins name suffix args) u = Some (Continue None,v).
Proof.
  intros Active Visit Line Ordinary.
  destruct (profile_predecessor _ _ _ _ _ _ _ _ _ _ _ _ _ Active Visit Line) as (u & Prior & Step).
  rewrite Ordinary in Step. destruct Step as [h Step]. exists h,u. now split.
Qed.

Lemma profile_called rounds area n file rt link p w pc v callee :
  activation rounds area n file rt p w ->
  visiting file rt link n p w (S pc) v ->
  call_site (image file) pc = Some callee ->
  exists u, visiting file rt link n p w pc u /\
    Amd64Step.accessible S64 (push_at u) u = true /\
    execution (image file) rt link n callee (pushed u (link pc)) (wrap S64 (link pc)) v.
Proof.
  intros Active Visit. unfold call_site.
  destruct (nth_error _ _) as [[| |name suffix args|]|] eqn:Line; try discriminate.
  intros Direct.
  destruct (profile_predecessor _ _ _ _ _ _ _ _ _ _ _ _ _ Active Visit Line) as (u & Prior & Step).
  rewrite Direct in Step. exists u. now split.
Qed.

Definition local_opcode ls pc :=
  match nth_error ls pc with
  | Some (Ins name suffix args as l) =>
      match direct_target l with None => audit_decode l | Some _ => None end
  | _ => None
  end.

Lemma local_opcode_line ls pc op :
  local_opcode ls pc = Some op ->
  exists name suffix args, nth_error ls pc = Some (Ins name suffix args) /\
    direct_target (Ins name suffix args) = None /\
    audit_decode (Ins name suffix args) = Some op.
Proof.
  unfold local_opcode.
  destruct (nth_error _ _) as [[| |name suffix args|]|]; try discriminate.
  destruct (direct_target _) eqn:Direct; [discriminate|].
  intros Decode. exists name,suffix,args. exact (conj eq_refl (conj Direct Decode)).
Qed.

Lemma prior_opcode rounds area n file rt link p w pc v op :
  activation rounds area n file rt p w ->
  visiting file rt link n p w (S pc) v ->
  local_opcode (body_lines file) pc = Some op ->
  exists h u, visiting file rt link n p w pc u /\
    audit_step rt h op u = Some (Continue None,v).
Proof.
  intros Active Seen Match.
  destruct (local_opcode_line _ _ _ Match) as (name & suffix & args & At & Ordinary & Decode).
  destruct (profile_previous _ _ _ _ _ _ _ _ _ _ _ _ _ Active Seen At Ordinary)
    as (h & u & Visit & Step).
  exists h,u. split; [exact Visit|]. now rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
Qed.
