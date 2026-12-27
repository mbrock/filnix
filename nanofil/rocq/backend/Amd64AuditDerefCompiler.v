(** We run the two-step dereference audit on a function
    selected by its index in the final IR. Positions in
    the plan refer to the full assembly file. The compiler
    supplies the entry label and the calling convention.

    The result includes the memory guarantees for the
    final IR. For the selected entry we additionally
    obtain the machine permissions and the register
    restores on a normal return. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Checks Compile Amd64Labels Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditCheck Amd64AuditLast Amd64AuditABIRun Amd64AuditInterface
  Amd64AuditSelected Amd64AuditShadowLayout Amd64AuditShadowRoots
  Amd64AuditShadowABI Amd64AuditReadObligations Amd64AuditLoadedRead
  Amd64AuditDerefPlan Amd64AuditDerefCheck Amd64AuditDerefRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The selected entry

    We compare the proposed lookup and its second
    [[check]] with the emitted code. The comparison
    uses the function context computed by the backend. *)

Definition dereference_entry rounds plan p :=
  let spec := entry_spec p in
  audit_dereference rounds (bounds spec) (entry_file p) (symbol spec) (context spec) plan.

Definition compile_dereference rounds mode source item plan :=
  compile_selected rounds (dereference_entry rounds plan) mode source item.

Definition cc_dereference rounds mode source item plan :=
  cc_selected rounds (dereference_entry rounds plan) mode source item.

Definition compiled_dereference mode source item result plan p :=
  let spec := entry_spec p in
  selected_program mode source item result p /\
  procedure_dereference (bounds spec) (entry_file p) (symbol spec) (context spec) plan.

Theorem compile_dereference_sound rounds mode source item plan p :
  compile_dereference rounds mode source item plan = Some p ->
  compiled_dereference mode source item (compile_allocated_checks mode source) plan p.
Proof.
  intro Found. destruct (compile_selected_sound _ _ _ _ _ _ Found) as (Program & Pass).
  exact (conj Program (audit_dereference_sound _ _ _ _ _ _ Pass)).
Qed.

Theorem cc_dereference_sound rounds mode source item plan p :
  cc_dereference rounds mode source item plan = Some p ->
  compiled_dereference mode source item (cc_allocated_checks mode source) plan p.
Proof.
  intro Found. destruct (cc_selected_sound _ _ _ _ _ _ Found) as (Program & Pass).
  exact (conj Program (audit_dereference_sound _ _ _ _ _ _ Pass)).
Qed.

(** ## Completed runs

    Neither additional read can stop the procedure
    normally or raise an access failure. The ordinary
    rules therefore determine the effect of the last
    instruction in every completed run. *)

Lemma dereference_no_stop rt hs entry code a w storage cx p n pc l t why u :
  dereference_reason rt hs entry code a w storage cx p n pc l t ->
  procedure_step rt (hs n pc) l t <> Some (Stop why,u).
Proof.
  intros (_ & [[_ Header]|[_ Payload]]) Step.
  - destruct (fetched_header_continues _ _ _ _ _ _ _ Header Step) as (Bad & _). discriminate.
  - destruct (fetched_payload_continues _ _ _ _ _ _ _ _ _ _ Payload Step)
      as (Bad & _). discriminate.
Qed.

Theorem dereference_run_loop a code entry cx p w storage rt hs fuel why t trace :
  procedure_dereference a code entry cx p ->
  well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  run_loop fuel rt hs entry code (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros [_ Audit] Layout Metadata Roots Contract Poll Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Seen & At & Step).
  destruct (Audit w storage rt hs Layout Metadata Roots Contract Poll)
    as (_ & _ & _ & Visits).
  destruct (Visits _ _ _ Seen) as (_ & Stable & Every).
  destruct (Every _ _ _ At) as ([Attempt|Extra] & Return).
  2: { exfalso. exact (dereference_no_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Extra Step). }
  pose proof (ordinary_stop _ _ _ _ _ _ _ _ _ Attempt Step) as Safe.
  split.
  - destruct Safe as (op & stack & _ & _ & _ & Effect).
    destruct (Effect _ _ Step) as (_ & Safe & _).
    destruct why; [exact (Return _ _ Step)|exact Safe|exact Safe].
  - exact (shadow_unchanged_trans _ _ _ _ _ Stable
             (shadow_ordinary_step _ _ _ _ _ _ _ _ _ Layout Metadata Poll Safe Step)).
Qed.

Theorem compiled_dereference_exit mode source item result plan p w storage rt hs why t trace :
  let a := bounds (entry_spec p) in
  let entry := symbol (entry_spec p) in
  compiled_dereference mode source item result plan p ->
  well_placed a w -> shadow_layout a w storage -> shadow_roots w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  run_procedure rt hs entry (entry_file p) (initial w) = Some (why,t,trace) ->
  abi_exit a w why t /\ shadow_intact w storage t.
Proof.
  intros a entry (Program & Whole) Layout Metadata Roots Contract Poll Run.
  destruct Program as (md & outputs & _ & _ & _ & _ & _ & _ & Unique & _).
  exact (dereference_run_loop _ _ _ _ _ _ _ _ _ _ _ _ _ Whole Layout Metadata Roots
           Contract Poll (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.
