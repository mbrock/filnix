(** The prologue and the epilogue contain long runs
    of instructions whose only memory operands belong to
    the frame or the thread. We recognize these instructions
    and prove that they run when the caller provides the
    storage and the linker resolves the names. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Labels Amd64Procedure Amd64ProcedureFlow
  Amd64ProcedureLoop Amd64LoopAttempt Amd64LoopTrace Amd64Observation
  Amd64AuditDecode Amd64AuditDecodeProof Amd64ReadbackTrace.
From Backend Require Import Layout EmitInst Amd64Checks Amd64Guarded Amd64LoopGuard
  Amd64AuditDecodedRange Amd64AuditGuardArrival Amd64LocationEntry.
From Backend Require Import Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditRegisters Amd64AuditEffect Amd64AuditAccess
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditArea Amd64ReadbackCheck Amd64ByteDenial Amd64EmitWalk
  Amd64EmitWalkABI Amd64EmitPrepared.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition private_op rt op : Prop :=
  match op with
  | Ordinary (IMov _ _ _) | Ordinary (IBinary _ _ _ _)
  | Lea _ _ | Leave => True
  | Ordinary (ILoad _ addr _) | Ordinary (IStore _ _ addr)
  | CompareMemory _ addr => local_area addr = true
  | TestByte n addr => local_area addr = true /\ immediate_fits S8 n = true
  | Immediate z n addr => local_area addr = true /\ immediate_fits z n = true
  | Rip name _ => exists p, symbol_address rt name = Some p
  | _ => False
  end.

Lemma local_aux addr : local_area addr = true -> negb (is_payload addr) = true.
Proof. unfold local_area, is_payload. destruct (area_of addr); trivial. Qed.

Lemma private_aux rt op : private_op rt op -> auxiliary op = true.
Proof.
  destruct op; try destruct i; cbn [private_op]; try contradiction; try reflexivity.
  all: intro OK; apply local_aux; intuition.
Qed.

Lemma base_address r v : effective_address (mkAddress r 0) v = get_reg S64 r v.
Proof.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Lemma private_progress a code entry w rt hs tick pc v l op :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some l -> audit_decode l = Some op ->
  private_op rt op ->
  exists t, audit_step rt (hs tick pc) op v = Some (Continue None,t).
Proof.
  intros Call Seen At Decode.
  pose proof (fun addr z need => prepared_operand _ _ _ _ _ _ _ _ _ _ _
    addr z need Call Seen At Decode) as Mapped.
  destruct op as [i| | | | | |name|cc dst|side addr|n addr|addr r|name r|
    z n addr|z r addr|write addr|addr index dst|addr index dst| |addr index src|addr];
    try destruct i; cbn [private_op]; try contradiction; intro OK;
    cbn [audit_step step]; try (eexists; reflexivity).
  - rewrite (Mapped _ z Read eq_refl OK). eexists. reflexivity.
  - rewrite (Mapped _ z Write eq_refl OK). eexists. reflexivity.
  - pose proof (Mapped (mkAddress RBP 0) S64 Read eq_refl eq_refl) as Access.
    rewrite base_address in Access. rewrite Access. eexists. reflexivity.
  - rewrite (Mapped _ (compare_size side) Read eq_refl OK). eexists. reflexivity.
  - rewrite (proj2 OK), (Mapped _ S8 Read eq_refl (proj1 OK)). eexists. reflexivity.
  - destruct OK as (p & Address). rewrite Address. eexists. reflexivity.
  - rewrite (proj2 OK), (Mapped _ z Write eq_refl (proj1 OK)). eexists. reflexivity.
Qed.

Definition avoids_reg r op :=
  match op with
  | Ordinary i => negb (existsb (gpr_eqb r) (writes i))
  | Push | Return => negb (gpr_eqb r RSP)
  | Leave => negb (gpr_eqb r RSP || gpr_eqb r RBP)
  | Lea _ dst | Rip _ dst => negb (gpr_eqb r dst)
  | Jump _ _ | CompareMemory _ _ | TestByte _ _ | Immediate _ _ _
  | Overflow | Fail => true
  | _ => false
  end.

Lemma avoids_other r dst : negb (gpr_eqb r dst) = true -> r <> dst.
Proof. rewrite negb_true_iff. intros Apart ->. now rewrite gpr_eqb_refl in Apart. Qed.

Lemma avoids_reg_sound r op rt h v t :
  avoids_reg r op = true ->
  audit_step rt h op v = Some (Continue None,t) ->
  get_reg S64 r t = get_reg S64 r v.
Proof.
  destruct op as [i| | | | | |name|cc dst|side addr|n addr|addr q|name q|
    z n addr|z q addr|write addr|addr index dst|addr index dst| |addr index src|addr];
    cbn [avoids_reg audit_step]; intros OK Step; try discriminate.
  - destruct (step h i v) as [u|] eqn:Run; [|discriminate].
    injection Step as <-. unfold get_reg. rewrite (step_frame _ _ _ _ _ Run); [reflexivity|].
    apply negb_true_iff in OK. intro Member.
    assert (Found : existsb (gpr_eqb r) (writes i) = true).
    { apply existsb_exists. exists r. split; [exact Member|apply gpr_eqb_refl]. }
    congruence.
  - destruct (accessible _ _ _); [|discriminate]. injection Step as <-.
    rewrite get_set_reg_other; [reflexivity|now apply avoids_other].
  - destruct (accessible _ _ _); [|discriminate]. injection Step as <-.
    rewrite negb_orb, andb_true_iff in OK.
    rewrite !get_set_reg_other; try reflexivity; apply avoids_other; tauto.
  - destruct (accessible _ _ _); discriminate.
  - now injection Step as _ <-.
  - now injection Step as _ <-.
  - destruct (accessible _ _ _); [|discriminate]. now injection Step as <-.
  - destruct (_ && _); [|discriminate]. now injection Step as <-.
  - injection Step as <-. now apply get_set_reg_other, avoids_other.
  - destruct (symbol_address _ _); [|discriminate]. injection Step as <-.
    now apply get_set_reg_other, avoids_other.
  - destruct (_ && _); [|discriminate]. now injection Step as <-.
Qed.

Definition untouched r ops := forallb (avoids_reg r) ops = true.

Lemma run_untouched rt hs tick pc ops v t r :
  advances rt hs tick pc ops v t -> untouched r ops ->
  get_reg S64 r t = get_reg S64 r v.
Proof.
  revert tick pc v. induction ops as [|op ops IH]; intros tick pc v Path Away.
  - cbn [advances] in Path. now subst t.
  - destruct Path as (u & Step & Rest). apply andb_true_iff in Away as [Now Later].
    rewrite (IH _ _ _ Rest Later). exact (avoids_reg_sound _ _ _ _ _ _ Now Step).
Qed.

(** ## Running a sequence

    After each instruction the processor reaches a new
    row of the certificate. That row justifies the next
    access, so the proof can follow a reload even when a
    previous instruction changed the address register. *)

Lemma private_advance a code entry w rt hs tick pc ops v :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  decoded_at code pc ops ->
  Forall (private_op rt) ops ->
  exists t, advances rt hs tick pc ops v t.
Proof.
  intros Call Seen Decode Private. revert tick pc v Seen Decode.
  induction Private as [|op ops OK More IH]; intros tick pc v Seen Decode.
  - exists v. reflexivity.
  - destruct (Decode 0%nat op eq_refl) as (l & At & Read). rewrite Nat.add_0_r in At.
    destruct (private_progress _ _ _ _ _ _ _ _ _ _ _ Call Seen At Read OK) as (u & Step).
    pose proof (walk_silent rt hs code tick pc v l op u At Read Step
      (auxiliary_silent _ _ (private_aux _ _ OK))) as First.
    destruct (IH _ _ _ (walk_arrives _ _ _ _ _ _ _ _ _ _ _ _ First Seen)
      (decoded_tail _ _ _ _ Decode)) as (t & Rest).
    exists t,u. auto.
Qed.

Definition quiet_run w rt hs code tick pc ops v t :=
  walk rt hs code tick pc v [] (tick + List.length ops) (pc + List.length ops) t /\
  keeps_payload w v t /\
  forall r, untouched r ops -> get_reg S64 r t = get_reg S64 r v.

Theorem private_walk a code entry w rt hs tick pc ops v :
  prepared_call a code entry w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  decoded_at code pc ops ->
  Forall (private_op rt) ops ->
  exists t, quiet_run w rt hs code tick pc ops v t.
Proof.
  intros Call Seen Decode Private.
  destruct (private_advance _ _ _ _ _ _ _ _ _ _ Call Seen Decode Private) as (t & Path).
  assert (Aux : Forall (fun op => auxiliary op = true) ops).
  { exact (Forall_impl _ (private_aux rt) Private). }
  destruct (prepared_walk _ _ _ _ _ _ _ _ _ _ _ Call Seen Decode Aux Path) as [Walk Same].
  exists t. split; [exact Walk|]. split; [exact Same|].
  intro r. exact (run_untouched _ _ _ _ _ _ _ _ Path).
Qed.
