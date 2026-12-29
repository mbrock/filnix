(** We prove that the argument to [free] is the
    base of the tracked allocation. Both halves of
    the pointer must have that value. We forget every
    checked span on return, even if a register still
    holds the original pointer. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64AuditFacts Amd64AuditSpans Amd64ReleaseModel.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking the call site

    The instruction before the call clears the tag
    register. We use its decoded effect so a label
    between the two instructions invalidates the test. *)

Definition release_tag code pc :=
  match pc with
  | O => false
  | S prev =>
      match nth_error code prev with
      | Some (Ins name suffix args) =>
          match audit_decode (Ins name suffix args) with
          | Some (Ordinary (IBinary BXor S32 (SReg RSI) RSI)) => true
          | _ => false
          end
      | _ => false
      end
  end.

Definition release_pointer_word k r :=
  has_origin (Origin RAX 0) (known_reg (words k) r).

Definition release_site original pc :=
  match nth_error original pc with
  | Some l => direct_release l
  | None => false
  end.

Definition release_call a original pc row op :=
  match op with
  | Invoke name =>
      String.eqb name release_target && release_site original pc &&
      has_result row &&
      let k := allocation_facts row in
      at_input k RDI 0 && allocation_stack a k &&
      release_pointer_word k RDX && release_pointer_word k RCX &&
      release_tag (release_code original) pc
  | _ => false
  end.

Lemma release_site_sound code pc :
  release_site code pc = true -> nth_error code pc = Some release_instruction.
Proof.
  unfold release_site. destruct (nth_error code pc) as [l|]; [|discriminate].
  rewrite direct_release_spec. intros ->. reflexivity.
Qed.

Lemma release_tag_sound rt hs entry code s tick pc v :
  arrives rt hs entry code s tick pc v -> release_tag code pc = true ->
  get_reg S64 RSI v = 0.
Proof.
  intros Seen Test. destruct pc as [|pc]; [discriminate|].
  unfold release_tag in Test. destruct (nth_error _ _) as [l|] eqn:At; [|discriminate].
  destruct l; try discriminate.
  destruct (audit_decode _) as [op'|] eqn:Decode; [|discriminate].
  destruct op'; try discriminate. destruct i; try discriminate.
  destruct o; try discriminate. destruct z; try discriminate. destruct a; try discriminate.
  destruct r; try discriminate. destruct d; try discriminate.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen At)
    as (k & u & _ & _ & Step).
  rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
  cbn [audit_step step] in Step. injection Step as <-.
  cbn [binary_value source_value]. now rewrite Z.lxor_nilpotent.
Qed.

Lemma release_pointer_sound a w e u k v r :
  allocation_result a w e ->
  regs (initial u) = regs (initial (enlarged_world w e)) ->
  holds (initial u) v (words k) -> release_pointer_word k r = true ->
  get_reg S64 r v = allocation_base e.
Proof.
  intros Done Same Known Test. unfold release_pointer_word in Test.
  apply has_origin_eq in Test.
  rewrite (holds_reg _ _ _ Known _ _ Test), input_word.
  unfold root_word,get_reg. rewrite Same.
  exact (enlarged_result _ _ _ Done).
Qed.

Lemma release_call_sound a w e u rt hs entry code tick pc v row op :
  allocation_result a w e -> well_placed (enlarged_bounds a) u ->
  regs (initial u) = regs (initial (enlarged_world w e)) -> sp w mod 16 = 8 ->
  arrives rt hs entry (release_code code) (initial w) tick pc v ->
  holds_all (enlarged_bounds a) u (allocation_facts row) v ->
  release_call a code pc row op = true ->
  op = Invoke release_target /\ nth_error code pc = Some release_instruction /\
  release_arguments a w e v.
Proof.
  intros Done Layout Same Align Seen Known Test. destruct op; try discriminate.
  cbn [release_call] in Test. rewrite !andb_true_iff, String.eqb_eq in Test.
  destruct Test as (((-> & Here) & _) & (((Thread & Stack) & Address) & Lower) & Tag).
  split; [reflexivity|]. split; [now apply release_site_sound|].
  assert (SP : sp u = sp w) by (unfold sp,get_reg; rewrite Same; reflexivity).
  pose proof (proj1 (proj2 Known)) as Words.
  split.
  - rewrite (input_matches _ _ _ _ Words Thread). unfold get_reg. now rewrite Same.
  - split; [exact (release_tag_sound _ _ _ _ _ _ _ _ Seen Tag)|].
    split; [exact (release_pointer_sound _ _ _ _ _ _ _ Done Same Words Address)|].
    split; [exact (release_pointer_sound _ _ _ _ _ _ _ Done Same Words Lower)|].
    rewrite <- SP. exact (allocation_stack_sound _ _ _ _ Layout
      ltac:(now rewrite SP) Known Stack).
Qed.

(** ## Retaining aliases

    A saved address can still name the released object.
    Only the nonzero fact about the base survives. The
    runtime has left the stack slots in place, so we can
    still load a saved base and check its header. *)

Definition release_reset k :=
  Knowledge (forget (words k) caller_saved) [Nonzero RAX].

Lemma release_barrier k r o n need al :
  ~ In (Span r o n need al) (claims (release_reset k)).
Proof. intros [Never|[]]. discriminate. Qed.

Theorem release_reset_sound a w e k v t :
  allocation_result a w e -> release_result w e v t ->
  holds_all (enlarged_bounds a) (enlarged_world w e) k v ->
  holds_all (enlarged_bounds a) (released_world w e t) (release_reset k) t.
Proof.
  intros Done Result (_ & Known & Inside & _).
  assert (Kept : kept_slots (initial (enlarged_world w e)) v t (words k)).
  { apply (kept_slots_inside _ _ _ _ _ Inside).
    intros x At. apply (release_stack _ _ _ _ _ Done Result).
    change (sp w - stack_depth a <= x < sp w) in At. lia. }
  pose proof (forget_sound _ _ _ _ _ Known (release_registers _ _ _ _ Result) Kept) as Saved.
  split; [apply preserves_same; reflexivity|]. split.
  - constructor.
    + intros r [base off] Here. exact (holds_reg _ _ _ Saved _ _ Here).
    + intros d [base off] Here. exact (holds_slot _ _ _ Saved _ _ Here).
  - split; [exact Inside|]. constructor; [|constructor].
    split; [now left|]. split; [|exact I].
    change (root_word (enlarged_world w e) RAX <> 0).
    rewrite (enlarged_result _ _ _ Done). pose proof (allocation_small _ _ _ Done). lia.
Qed.
