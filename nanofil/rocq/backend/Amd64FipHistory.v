(** A direct call can separate a check from the next
    access in the caller. To recover a [[check]] right
    before an access, we keep the ordinary instructions
    since the last label or matched return.

    A return starts a new history at the instruction
    after the call. The caller must establish that
    destination before using this rule. Otherwise a
    return could land in the middle of a check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64Access Amd64Guarded Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopPredecessor Amd64LoopGuard Amd64LoopAttempt
  Amd64NativePolicy Amd64AuditGuard Amd64FipCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Boundaries between straight runs

    The model permits different choices for undefined
    flags at each step. We record the choice that let
    the machine continue at the next instruction. A
    jump lands after a label and starts a fresh run. *)

Inductive history (rt : linkage) (ls : list line) : nat -> machine -> Prop :=
| HistoryLabel i name v :
    nth_error ls i = Some (Label (LSym name)) ->
    history rt ls (S i) v
| HistoryCall i l name v :
    nth_error ls i = Some l -> direct_target l = Some name ->
    history rt ls (S i) v
| HistoryNext i op suffix args h v t :
    history rt ls i v ->
    nth_error ls i = Some (Ins op suffix args) ->
    direct_target (Ins op suffix args) = None ->
    procedure_step rt h (Ins op suffix args) v = Some (Continue None,t) ->
    history rt ls (S i) t.

Lemma history_entry rt ls target pc v :
  label_pc ls target = Some pc -> history rt ls pc v.
Proof.
  intro Found. destruct (label_pc_source _ _ _ Found) as (i & -> & At).
  exact (HistoryLabel _ _ _ _ _ At).
Qed.

Lemma history_step rt ls i op suffix args h v dst t pc :
  history rt ls i v ->
  nth_error ls i = Some (Ins op suffix args) ->
  direct_target (Ins op suffix args) = None ->
  procedure_step rt h (Ins op suffix args) v = Some (Continue dst,t) ->
  next_pc ls i dst = Some pc ->
  history rt ls pc t.
Proof.
  intros Prior At Ordinary Step Next. destruct dst as [target|].
  - exact (history_entry _ _ target _ _ Next).
  - injection Next as <-. exact (HistoryNext _ _ _ _ _ _ _ _ _ Prior At Ordinary Step).
Qed.

Lemma history_previous rt ls pc v op suffix args :
  history rt ls (S pc) v ->
  nth_error ls pc = Some (Ins op suffix args) ->
  direct_target (Ins op suffix args) = None ->
  exists h u, history rt ls pc u /\
    procedure_step rt h (Ins op suffix args) u = Some (Continue None,v).
Proof.
  intros Here Line Ordinary. inversion Here as
    [i name u At|i l name u At Direct|i f sz ops h u t Prior At _ Step]; subst.
  - congruence.
  - rewrite Line in At. injection At as <-. congruence.
  - rewrite Line in At. injection At as <- <- <-. exists h,u. auto.
Qed.

(** ## Recovering a guard

    Each instruction of a guard must come from the
    preceding run. No guard contains a call or a
    label. We collect its flag choices in the order
    expected by the interpreter for straight runs. *)

Definition not_direct l := direct_target l = None.

Lemma history_flow rt ls pc body v :
  placed_at ls pc body ->
  Forall instruction_only body -> Forall shared_line body -> Forall not_direct body ->
  history rt ls (pc + List.length body) v ->
  exists hs u, history rt ls pc u /\ run_flow rt hs body u = Some (None,v,[]).
Proof.
  intros Here Inst. revert pc Here.
  induction Inst as [|l body Insn Rest IH]; intros pc Here Shared Plain Seen.
  - rewrite Nat.add_0_r in Seen. exists (fun _ _ => false),v. now split.
  - apply Forall_cons_iff in Shared as [Shared More].
    apply Forall_cons_iff in Plain as [Ordinary Tail].
    destruct (placed_tail _ _ _ _ Here) as [Line Suffix].
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ Suffix More Tail Seen) as (hs & t & At & Run).
    destruct l as [| |op suffix args|]; try contradiction.
    destruct (history_previous _ _ _ _ _ _ _ At Line Ordinary) as (h & u & Prior & Step).
    exists (fun i => match i with O => h | S j => hs j end),u.
    split; [exact Prior|]. rewrite Shared in Step.
    destruct (flow_step rt h (Ins op suffix args) u) as [[[dst w] [|c calls]]|] eqn:Flow;
      try discriminate.
    injection Step as -> ->. unfold run_flow. cbn [forward]. now rewrite Flow, record_empty.
Qed.

Lemma guard_without_call cx side n need al :
  Forall not_direct (guard_lines cx side n need al).
Proof.
  unfold guard_lines. destruct side as [[]|]; cbn [aligned_check heap_check].
  all: cbv beta iota zeta delta
    [access_check upper_check write_check align_check ck_align ck_write ck_size].
  all: repeat match goal with
       | |- context [if ?c then _ else _] => destruct c
       end; repeat constructor.
Qed.

Lemma history_policy rt ls pc v cx g :
  history rt ls pc v -> guard_before ls pc cx g = true ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g).
Proof.
  rewrite guard_before_spec. intros Seen (Supported & start & -> & Here).
  destruct (history_flow _ _ _ _ _ Here (guard_instructions _ _ _ _ _)
    (shared_guard _ _ _ _ _) (guard_without_call _ _ _ _ _) Seen)
    as (hs & u & _ & Run).
  exact (proj2 (proj2 (proj2 (native_guard_passed _ _ _ _ _ _ _ _ _ _ Supported Run)))).
Qed.

Theorem history_guard rt ls pc v :
  history rt ls pc v -> guard_evidence ls pc v.
Proof.
  intro Seen. split.
  - rewrite nonzero_before_spec. intros (start & target & -> & Here).
    destruct (history_flow _ _ _ _ _ Here ltac:(repeat constructor)
      ltac:(repeat constructor) ltac:(repeat constructor) Seen) as (hs & u & _ & Run).
    exact (nonzero_passed _ _ _ _ _ Run).
  - intros cx g Test. exact (history_policy _ _ _ _ _ _ Seen Test).
Qed.
