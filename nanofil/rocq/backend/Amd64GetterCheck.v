(** We extend the procedure checker with a rule for
    calls to one local [[getter]]. The table records
    the two returned words. It forgets old claims,
    volatile registers and slots below the current
    stack pointer.

    The checker uses the original file to resolve
    every call. The control table treats the call as
    one instruction that can return to the next line.
    We justify that edge with the getter's return
    theorem. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditLines Amd64AuditState Amd64AuditClaims Amd64AuditWorld Amd64AuditDecode
  Amd64AuditTable Amd64AuditInfer Amd64AuditABIRun Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64GetterLayout Amd64GetterCache
  Amd64GetterLeaf Amd64GetterCall Amd64GetterWorld.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** ## The transfer and the certificate

    Every ordinary line passes through the usual
    ABI checker. A direct call must name this getter
    and prepare the thread and stack pointers. *)

Definition getter_transfer file proc cx d pc k op :=
  match call_site file pc with
  | Some name =>
      if String.eqb name (local_getter d) && ready_call (depth proc) k
      then Some (getter_after (depth proc) k) else None
  | None => abi_transfer (getter_bounds (depth proc)) (code file) cx pc k op
  end.

Definition getter_table rounds file proc cx d :=
  infer_table rounds (rows file) (entry proc) getter_start weaker
    (getter_transfer file proc cx d) common.

Definition getter_control file proc cx d tab :=
  check_control (rows file) (entry proc) getter_start weaker
    (getter_transfer file proc cx d) tab.

Definition check_getter file d :=
  match label_pc (code file) (local_getter d) with
  | Some pc => instructions_at (code file) pc (warm_lines d)
  | None => false
  end.

Definition getter_check rounds file proc cx d :=
  plain_data d && check_getter file d &&
  getter_control file proc cx d (getter_table rounds file proc cx d).

Lemma check_getter_spec file d :
  check_getter file d = true <-> exists start, getter_at file d start.
Proof.
  unfold check_getter, getter_at. destruct (label_pc _ _) as [start|] eqn:Found.
  - rewrite instructions_at_spec. split.
    + intro Placed. exists start. now split.
    + intros (pc & Entry & Placed). injection Entry as ->. exact Placed.
  - split; [discriminate|]. intros (pc & Entry & _). discriminate.
Qed.

Lemma getter_checked rounds file proc cx d :
  getter_check rounds file proc cx d = true ->
  exists start, getter_at file d start /\
    getter_control file proc cx d (getter_table rounds file proc cx d) = true.
Proof.
  unfold getter_check. rewrite !andb_true_iff, check_getter_spec.
  intros [[_ [start Here]] Control]. exists start. now split.
Qed.

(** ## Using a table row

    The rule for a direct call recovers the exact
    target from the instruction that the machine
    will execute. For all other instructions the
    decoded opcode determines the next rows. *)

Section Rows.
Context {file : assembly} {proc : routine} {cx : ctx} {d : local_data}
        {tab : list (option knowledge)}.
Hypothesis Checked : getter_control file proc cx d tab = true.

Definition getter_row := path_row file weaker (getter_transfer file proc cx d) tab.
Definition getter_next := path_to file weaker (getter_transfer file proc cx d) tab.

Lemma getter_call pc k l name :
  getter_row pc k -> nth_error (code file) pc = Some l -> direct_target l = Some name ->
  name = local_getter d /\ ready_call (depth proc) k = true /\
  getter_next (getter_after (depth proc) k) (S pc).
Proof.
  intros Row At Call.
  destruct (path_call _ _ _ _ _ _ Checked _ _ _ _ Row At Call) as (post & Step & Next).
  unfold getter_transfer, call_site in Step. rewrite At, Call in Step.
  destruct (String.eqb _ _ && _) eqn:Test; [|discriminate].
  rewrite andb_true_iff, String.eqb_eq in Test.
  injection Step as <-. tauto.
Qed.

Lemma getter_ordinary pc k name suffix args :
  getter_row pc k -> nth_error (code file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  exists op post,
    audit_decode (Ins name suffix args) = Some op /\
    abi_transfer (getter_bounds (depth proc)) (code file) cx pc k op = Some post /\
    forall dst next, In dst (successors op) -> next_pc (code file) pc dst = Some next ->
      getter_next post next.
Proof.
  intros Row At Direct.
  destruct (path_instruction _ _ _ _ _ _ Checked _ _ _ _ _ Row At Direct)
    as (op & post & Decode & Step & Edges).
  unfold getter_transfer, call_site in Step. rewrite At, Direct in Step.
  exists op, post. auto.
Qed.
End Rows.
