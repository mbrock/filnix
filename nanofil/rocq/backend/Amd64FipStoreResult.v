(** We prove the value returned by a caller that invokes
    a setter and reads the word back. We use the setter's
    status to rule out the caller's exception path. The
    load supplies the result register and a final sequence
    of instructions must preserve it until the return. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditAccess Amd64AuditDecode Amd64AuditDecodeProof
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipProfiles
  Amd64FipEndpoint Amd64FipRegion Amd64FipStoreExit Amd64FipStoreCall Amd64FipStoreRead.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The status test

    The setter returns with RAX equal to zero. The caller
    tests the low bit of AL and jumps to an exception
    handler if it sees a one. This test must fall through. *)

Definition status_test := Ordinary (IBinary BTest S8 (SImm 1) RAX).

Lemma status_clear rt h g v s target dst t :
  get_reg S64 RAX v = 0%Z ->
  audit_step rt h status_test v = Some (Continue None,s) ->
  audit_step rt g (Jump (Some CondNE) target) s = Some (Continue dst,t) ->
  dst = None.
Proof.
  intros Clear Test.
  assert (Byte : get_reg S8 RAX v = 0%Z).
  { unfold get_reg in *. rewrite <- (wrap_narrower S8 S64) by discriminate.
    rewrite Clear. reflexivity. }
  cbn [status_test audit_step step] in Test. rewrite Byte in Test. injection Test as <-.
  cbn [audit_step condition_holds set_flags binary_flags binary_value logic_flags source_value].
  intro Step. now injection Step as <- <-.
Qed.

Definition tests_status ls pc :=
  match local_opcode ls (S pc), local_opcode ls (S (S pc)) with
  | Some (Ordinary (IBinary BTest S8 (SImm 1) RAX)), Some (Jump (Some CondNE) _) => true
  | _,_ => false
  end.

Lemma status_pair ls pc :
  tests_status ls pc = true ->
  local_opcode ls (S pc) = Some status_test /\
  exists target, local_opcode ls (S (S pc)) = Some (Jump (Some CondNE) target).
Proof.
  unfold tests_status.
  destruct (local_opcode ls (S pc)) as [test|]; [|discriminate].
  destruct test; try discriminate. destruct i; try discriminate.
  destruct o; try discriminate. destruct z; try discriminate.
  destruct a; try discriminate. destruct n as [|[| |]|]; try discriminate.
  destruct d; try discriminate.
  destruct (local_opcode ls (S (S pc))) as [branch|]; [|discriminate].
  destruct branch; try discriminate. destruct cc as [cc|]; [|discriminate].
  destruct cc; try discriminate. intros _. split; [reflexivity|]. now eexists.
Qed.

Lemma setter_fallthrough rounds area n file rt link p w pc callee offset value :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value ->
  tests_status (body_lines file) pc = true ->
  falls_through file rt link n p w (S (S pc)).
Proof.
  intros Active Setter Check v name suffix args h dst t Seen At Direct Step.
  destruct (status_pair _ _ Check) as [Test [target Branch]].
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Seen Test) as (g & u & Prior & Before).
  destruct (setter_continuation _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Prior)
    as (s & _ & _ & _ & _ & Status & _).
  unfold local_opcode in Branch. rewrite At, Direct in Branch.
  rewrite (audit_decode_sound rt h _ _ _ Branch) in Step.
  exact (status_clear _ _ _ _ _ _ _ _ Status Before Step).
Qed.

(** ## The result register

    A move copies the loaded word to RDX. We test every
    later instruction for a write to RDX. The return
    itself changes the stack pointer alone. *)

Definition leaves_result op :=
  match op with
  | Ordinary i => negb (existsb (gpr_eqb RDX) (writes i))
  | Leave => true
  | _ => false
  end.

Lemma leaves_result_sound rt h op u v :
  leaves_result op = true ->
  audit_step rt h op u = Some (Continue None,v) ->
  get_reg S64 RDX v = get_reg S64 RDX u.
Proof.
  destruct op; try discriminate.
  - cbn [leaves_result audit_step]. rewrite negb_true_iff.
    destruct (step h i u) as [t|] eqn:Step; [|discriminate].
    intros Untouched Done. injection Done as <-.
    unfold get_reg. rewrite (step_frame _ _ _ _ _ Step); [reflexivity|].
    intro InList. assert (Bad : existsb (gpr_eqb RDX) (writes i) = true).
    { apply existsb_exists. exists RDX. now split. } congruence.
  - cbn [audit_step]. destruct (accessible _ _ _); [|discriminate].
    intros _ Done. now injection Done as <-.
Qed.

Definition copy_result reg := Ordinary (IMov S64 (SReg reg) RDX).

Lemma copied_result rt h reg v t :
  audit_step rt h (copy_result reg) v = Some (Continue None,t) ->
  get_reg S64 RDX t = get_reg S64 reg v.
Proof.
  cbn [audit_step copy_result step source_value]. intro Step. injection Step as <-.
  rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
Qed.

Lemma return_result rt h v target t :
  audit_step rt h Return v = Some (Stop (Returned target),t) ->
  get_reg S64 RDX t = get_reg S64 RDX v.
Proof.
  cbn [audit_step]. destruct (accessible _ _ _); [|discriminate].
  intro Step. now injection Step as <- <-.
Qed.

Lemma after_reload rounds area n file rt link p w pc count v callee offset value dst :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value ->
  reads_setter rounds file p pc count offset dst = true ->
  visiting file rt link n p w (S (S pc + count)) v ->
  get_reg S64 dst v = wrap S64 (signed_at S32 value) /\
  exists u, visiting file rt link n p w (S pc + count) u.
Proof.
  intros Active Setter Read Seen. pose proof Read as Check.
  unfold reads_setter in Check. apply andb_true_iff in Check as [_ Load].
  unfold reload_at in Load. destruct (local_opcode _ _) as [op|] eqn:Here; [|discriminate].
  destruct (local_opcode_line _ _ _ Here) as (name & suffix & args & Line & Direct & Decode).
  destruct (profile_previous _ _ _ _ _ _ _ _ _ _ _ _ _ Active Seen Line Direct)
    as (h & u & Prior & Step).
  destruct (setter_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Read Prior)
    as (_ & _ & m & z & operands & addr & Label & _ & _ & Loads).
  rewrite Line in Label. injection Label as <- <- <-.
  destruct (Loads h) as (t & Same & Exact).
  rewrite Step in Same. injection Same as <-. split; [exact Exact|]. now exists u.
Qed.

Definition copies_result ls pc reg :=
  match local_opcode ls pc with
  | Some (Ordinary (IMov S64 (SReg r) RDX)) => gpr_eqb r reg
  | _ => false
  end.

Lemma copies_result_instruction ls pc reg :
  copies_result ls pc reg = true -> local_opcode ls pc = Some (copy_result reg).
Proof.
  unfold copies_result. destruct (local_opcode _ _) as [op|]; [|discriminate].
  destruct op; try discriminate. destruct i; try discriminate. destruct z; try discriminate.
  destruct a; try discriminate. destruct d; try discriminate.
  rewrite gpr_eqb_eq. intros ->. reflexivity.
Qed.

(** ## Composing the contracts

    The caller can have any checked prefix. The certificate
    names a call, the number of instructions up to the
    load and the length of the final sequence. It must
    account for every possible return. *)

Definition returns_word rounds file p keep pc count tail offset dst :=
  let load := S pc + count in
  tests_status (body_lines file) pc &&
  reads_setter rounds file p pc count offset dst &&
  copies_result (body_lines file) (S load) dst &&
  checked_steps (body_lines file) (S (S load)) tail leaves_result &&
  one_return rounds file p keep (S (S pc)) (S (S load) + tail).

Theorem setter_return rounds area n file rt link p w keep pc count tail callee offset value dst target t :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value ->
  returns_word rounds file p keep pc count tail offset dst = true ->
  execution (image file) rt link (S n) (profile_name p) (initial w) target t ->
  get_reg S64 RDX t = wrap S64 (signed_at S32 value) /\
  let x := setter_address (initial w) offset in
  admitted_payload (profile_bounds p) w x 8 Read 1 /\
  exists u, visiting file rt link n p w (S pc + count) u /\
    read_at S64 (bytes u) x = wrap S64 (signed_at S32 value) /\
    loaded_from rt (body_lines file) (S pc + count) u dst x value.
Proof.
  intros Active Setter Test Done. unfold returns_word in Test. cbv zeta in Test.
  rewrite !andb_true_iff in Test. destruct Test as [[[[Status Read] Copy] Tail] Last].
  pose proof (setter_fallthrough _ _ _ _ _ link _ _ _ _ _ _ Active Setter Status) as Fall.
  destruct (returns_here _ _ _ _ _ _ _ _ _ _ _ _ _ Active Last Fall Done)
    as (s & h & Seen & Return).
  destruct (checked_steps_sound (get_reg S64 RDX) _ _ _ _ _ _ _ _ _ _ _ _
    (leaves_result_sound rt) Active Tail Seen) as (v & Prior & Kept).
  destruct (prior_opcode _ _ _ _ _ _ _ _ _ _ _ Active Prior (copies_result_instruction _ _ _ Copy))
    as (g & r & Moved & Step).
  destruct (after_reload _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Read Moved)
    as (Exact & u & Load).
  split.
  - rewrite (return_result _ _ _ _ _ Return), Kept, (copied_result _ _ _ _ _ Step). exact Exact.
  - destruct (setter_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Read Load)
      as (Grant & Word & Transfer).
    split; [exact Grant|]. exists u. exact (conj Load (conj Word Transfer)).
Qed.
