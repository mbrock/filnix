(** We explain every memory operand at an instruction
    the machine can reach. Payload permissions come from
    an argument or from a still active allocation. Once
    the object is released even a partial overlap with
    its former payload is forbidden. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocWords Amd64AuditAllocCall Amd64AuditAllocStep
  Amd64ReleaseModel Amd64ReleaseCall Amd64ReleaseHistory Amd64ReleaseTransfer Amd64ReleaseAfter
  Amd64AuditControl Amd64AuditEffect Amd64ReleaseRun Amd64AuditEffectProof Amd64AuditPermit
  Amd64AuditInterface Amd64AuditSafety Amd64AuditAllocCompiler.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition release_invocation a w life v l op :=
  forall name, op = Invoke name ->
    (name = poll_helper /\ get_reg S64 RDI v = thread w) \/
    allocation_arguments a w name v \/
    exists e, owns_identity life e /\ l = release_instruction /\
      name = release_target /\ release_arguments a w e v.

Lemma release_operands a w code pc life v row op post l :
  nth_error code pc = Some l ->
  lifetime_reason a w code pc life v row op post ->
  allocation_direct op /\ release_invocation a w life v l op.
Proof.
  intros Here [k stack _ [Convention Permission] _ _ |name _ -> Args _|e Which -> At Args _].
  - split.
    + intros addr index. split; intro Eq; rewrite Eq in Permission; contradiction.
    + intros name ->. left. destruct life; exact Convention.
  - split; [intros addr index; split; discriminate|].
    intros helper Eq. injection Eq as <-. right. now left.
  - split; [intros addr index; split; discriminate|].
    intros helper Eq. injection Eq as <-. right. right. exists e.
    split; [exact Which|]. split; [congruence|]. now split.
Qed.

Definition lifetime_permit sy f a w life op addr n need p :=
  extended_allowed a w p n need /\
  (area_of addr = Payload ->
    granted_by_argument sy f a w p n need (alignment_of op) \/
    exists e, life = Active e /\ allocated_access w e p n need (alignment_of op)) /\
  forall e u, life = Retired e u ->
    p + n <= allocation_base e \/ allocation_limit e <= p.

Lemma release_permissions sy f spec w rt hs entry code tick pc life v row op post addr n need :
  function_interface sy f = Some spec -> release_caller (bounds spec) w rt ->
  lifetime_history rt hs entry code (bounds spec) w tick life ->
  lifetime_reason (bounds spec) w code pc life v row op post ->
  touches op = Operand addr n need ->
  lifetime_permit sy f (bounds spec) w life op addr n need (effective_address addr v).
Proof.
  intros Spec [Layout _ _ _ Free] Past Reason Touch.
  pose proof (operand_positive _ _ _ _ Touch) as Width.
  destruct Reason as [k stack _ [_ Permission] _ _|name _ -> _ _|e _ -> _ _ _];
    try discriminate.
  rewrite Touch in Permission. destruct Permission as (Permit & PayloadOk & _).
  destruct life as [|e|e u].
  - split; [now left|]. split; [|intros; discriminate]. intro User. left.
    exact (argument_permission _ _ _ _ _ _ _ _ Spec (PayloadOk User)).
  - pose proof (proj1 (proj2 Past)) as Done. split.
    + exact (allocation_allowed _ _ _ _ _ _ Layout Done Free Permit).
    + split; [|intros; discriminate]. intro User.
      destruct (allocation_permission _ _ _ _ _ _ _ Layout Done Free (PayloadOk User))
        as [Original|New].
      * left. exact (argument_permission _ _ _ _ _ _ _ _ Spec Original).
      * right. exists e. now split.
  - destruct Past as (_ & earlier & addr' & s & _ & (_ & Done & _) & _).
    pose proof (released_allowed _ _ _ _ _ _ _ Layout Done Free Width Permit) as Allowed.
    split.
    + destruct Allowed as [Original|Header]; [now left|].
      right. exists e. split; [exact Done|]. now left.
    + split.
      * intro User. left. exact (argument_permission _ _ _ _ _ _ _ _ Spec
          (released_permission _ _ _ _ _ _ _ _ Layout Done Free Width (PayloadOk User))).
      * intros other t Eq. injection Eq as <- <-.
        exact (released_disjoint _ _ _ _ _ _ Layout Done Allowed).
Qed.

(** ## Each step in the procedure

    The result includes permission at a fault and the
    effect of a successful instruction. On a return it
    also includes the caller's stack pointer, saved
    registers and original return address. *)

Definition release_safe_entry sy f spec code :=
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  allocation_contract (bounds spec) w rt -> release_contract (bounds spec) w rt ->
  forall tick pc v, release_arrives rt hs (symbol spec) code (initial w) tick pc v ->
    extends_intact (bounds spec) w v /\
    exists life, lifetime_history rt hs (symbol spec) code (bounds spec) w tick life /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
    let l := Ins name suffix args in
    exists op, audit_decode (release_view l) = Some op /\
      allocation_direct op /\ release_invocation (bounds spec) w life v l op /\
      (forall addr n need, touches op = Operand addr n need ->
        lifetime_permit sy f (bounds spec) w life op addr n need (effective_address addr v)) /\
      forall act t, release_step rt (hs tick pc) l v = Some (act,t) ->
        instruction_effect v t op /\ extends_intact (bounds spec) w t /\
        forall target, act = Stop (Returned target) -> extends_restored (bounds spec) w target t.

Lemma release_instruction_checked a code cx table pc row name suffix args :
  lifetime_certified a code cx table pc row ->
  nth_error code pc = Some (Ins name suffix args) ->
  exists op post, audit_decode (release_view (Ins name suffix args)) = Some op /\
    release_transfer a code cx pc row op = Some post.
Proof.
  intros Certified At. pose proof (release_nth _ _ _ At) as Here.
  unfold release_view in Here |- *. destruct (direct_release _); try unfold ins0 in Here |- *.
  all: destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified Here)
    as (op & post & Decode & Accepted & _); exists op,post; now split.
Qed.

Theorem release_entry_permissions sy f spec rounds code :
  function_interface sy f = Some spec ->
  audit_release rounds (bounds spec) code (symbol spec) (context spec) = true ->
  release_safe_entry sy f spec code.
Proof.
  intros InterfaceOf Checked w rt hs Layout Poll Handler Release tick pc v Seen.
  destruct (release_checked _ _ _ _ _ Checked) as [Free Table].
  assert (Caller : release_caller (bounds spec) w rt) by (constructor; assumption).
  destruct (release_reached _ _ _ _ _ _ _ _ Caller Table _ _ _ Seen)
    as (row & (life & Phase & Past & Known) & Certified).
  split; [exact (lifetime_intact _ _ _ _ _ _ _ _ _ Caller Past (proj1 Known))|].
  exists life. split; [exact Past|]. intros name suffix args At l.
  destruct (release_instruction_checked _ _ _ _ _ _ _ _ _ Certified At)
    as (op & post & Decode & Accepted).
  apply release_seen in Seen.
  pose proof (release_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Seen Past Phase
    Known Accepted) as Reason.
  destruct (release_operands _ _ _ _ _ _ _ _ _ _ At Reason) as [Direct Calls].
  exists op. split; [exact Decode|]. split; [exact Direct|]. split; [exact Calls|]. split.
  - intros addr n need Touch.
    exact (release_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      InterfaceOf Caller Past Reason Touch).
  - intros act t Step. rewrite <- release_step_view, (audit_decode_sound rt _ _ _ _ Decode) in Step.
    split; [exact (audit_effect _ _ _ _ _ _ Step)|]. split.
    + destruct (release_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Seen
        (release_nth _ _ _ At) Decode Past Known Reason Step)
        as (later & _ & History & Facts).
      exact (lifetime_intact _ _ _ _ _ _ _ _ _ Caller History (proj1 Facts)).
    + intros target ->.
      exact (release_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Caller Past Known Reason Step).
Qed.
