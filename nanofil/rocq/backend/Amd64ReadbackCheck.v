(** We check a proposed history of a store and a byte
    load. Each row says how much of that history the
    machine has already executed. Each instruction must
    agree with the next operation or do work that leaves
    the history unchanged.

    We inspect the operation before it executes. This
    catches an extra load even if it would fault or its
    result would immediately be overwritten. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location Amd64Readback.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking an instruction

    The safety table distinguishes payload accesses from
    stack, thread and header traffic. Before the store we
    allow the prologue, checks and failure paths. After
    the store, this version allows only reads and register
    operations until the selected byte load. *)

Definition is_payload addr :=
  match area_of addr with Payload => true | _ => false end.

Definition auxiliary op :=
  match op with
  | Return => false
  | _ =>
      match touches op with
      | Registers => true
      | Operand addr _ _ => negb (is_payload addr)
      | _ => false
      end
  end.

Definition keeps_memory op :=
  match touches op with
  | Registers | Operand _ _ Read => true
  | _ => false
  end.

Definition rb_store q table pc addr :=
  if is_payload addr && rb_target q table pc addr 0 then Some Written else None.

Definition rb_load q table pc addr r :=
  if is_payload addr && rb_target q table pc addr (rb_offset q)
  then Some (Selected r) else None.

Definition rb_start q table pc op :=
  if Nat.eqb pc (rb_literal q) then
    match op with
    | Immediate S64 _ addr => rb_store q table pc addr
    | Ordinary (IMov S64 (SImm _) r) => Some (Prepared r)
    | _ => None
    end
  else if auxiliary op then Some Waiting else None.

Definition rb_after q table pc op :=
  if auxiliary op && keeps_memory op then Some Written
  else
    match op with
    | Ordinary (ILoadExt false S8 S32 addr r) => rb_load q table pc addr r
    | _ => None
    end.

Definition readback_transfer q table pc stage op :=
  match stage with
  | Waiting => rb_start q table pc op
  | Prepared r =>
      match op with
      | Ordinary (IStore S64 src addr) =>
          if gpr_eqb src r then rb_store q table pc addr else None
      | _ => None
      end
  | Written => rb_after q table pc op
  | Selected r =>
      match op with
      | Ordinary (IMov S32 (SReg src) dst) =>
          if gpr_eqb src r then Some (Selected dst) else None
      | Ordinary (IBinary BXor S32 (SReg RAX) RAX) =>
          if gpr_eqb r RDX then Some Returning else None
      | _ => None
      end
  | Returning =>
      match op with Leave | Return => Some Returning | _ => None end
  end.

(** ## What a successful row says

    The machine has to supply the address recorded by the
    IR. The checker can use any register assignment that
    produces the required address at that position. *)

Inductive readback_row q w value v : phase -> opcode -> phase -> Prop :=
| RBWait op :
    auxiliary op = true ->
    readback_row q w value v Waiting op Waiting
| RBPrepare i r :
    wrap S64 i = value ->
    readback_row q w value v Waiting (Ordinary (IMov S64 (SImm i) r)) (Prepared r)
| RBImmediate i addr :
    wrap S64 (signed_at S32 i) = value ->
    area_of addr = Payload ->
    effective_address addr v = rb_base q w ->
    readback_row q w value v Waiting (Immediate S64 i addr) Written
| RBStore r addr :
    area_of addr = Payload ->
    effective_address addr v = rb_base q w ->
    readback_row q w value v (Prepared r) (Ordinary (IStore S64 r addr)) Written
| RBKeep op :
    auxiliary op = true -> keeps_memory op = true ->
    readback_row q w value v Written op Written
| RBLoad addr r :
    area_of addr = Payload ->
    effective_address addr v = rb_base q w + rb_offset q ->
    readback_row q w value v Written (Ordinary (ILoadExt false S8 S32 addr r)) (Selected r)
| RBMove src dst :
    readback_row q w value v (Selected src) (Ordinary (IMov S32 (SReg src) dst)) (Selected dst)
| RBClear :
    readback_row q w value v (Selected RDX)
      (Ordinary (IBinary BXor S32 (SReg RAX) RAX)) Returning
| RBLeave : readback_row q w value v Returning Leave Returning
| RBReturn : readback_row q w value v Returning Return Returning.

Lemma auxiliary_apart op addr n need :
  auxiliary op = true -> touches op = Operand addr n need -> area_of addr <> Payload.
Proof.
  unfold auxiliary. destruct op; try discriminate;
    intros Check Touch; rewrite Touch in Check; unfold is_payload in Check;
    intro Is; rewrite Is in Check; discriminate.
Qed.

Definition rb_targets q table pc w v :=
  forall addr d, rb_target q table pc addr d = true ->
    effective_address addr v = wrap S64 (rb_base q w + d).

Lemma rb_store_at q table pc w v addr post :
  rb_targets q table pc w v ->
  rb_store q table pc addr = Some post ->
  post = Written /\ area_of addr = Payload /\ effective_address addr v = rb_base q w.
Proof.
  intros Known. unfold rb_store.
  destruct (_ && _) eqn:Test; [|discriminate].
  intro Step. injection Step as <-. apply andb_true_iff in Test as [Area Found].
  split; [reflexivity|]. split.
  - unfold is_payload in Area. destruct (area_of addr); congruence.
  - rewrite (Known _ _ Found), Z.add_0_r. apply wrap_small. apply get_reg_range.
Qed.

Lemma rb_load_at a q table pc w value v addr r post :
  0 <= rb_offset q < 8 -> word_written a q w value v ->
  rb_targets q table pc w v ->
  rb_load q table pc addr r = Some post ->
  post = Selected r /\ area_of addr = Payload /\
  effective_address addr v = rb_base q w + rb_offset q.
Proof.
  intros Range Stored Known. unfold rb_load.
  destruct (_ && _) eqn:Test; [|discriminate].
  intro Step. injection Step as <-. apply andb_true_iff in Test as [Area Found].
  split; [reflexivity|]. split.
  - unfold is_payload in Area. destruct (area_of addr); congruence.
  - rewrite (Known _ _ Found). exact (rb_index_exact _ _ _ _ _ Range Stored).
Qed.

Local Ltac inspect_opcode Check :=
  repeat match type of Check with
  | (match ?x with _ => _ end) = Some _ =>
      is_var x; destruct x; try discriminate Check
  end.

Theorem readback_transfer_row a q table pc w v value pre op post :
  0 <= rb_offset q < 8 ->
  rb_targets q table pc w v ->
  (pc = rb_literal q -> encoded_word op = Some value) ->
  phase_holds a q w value pre v ->
  readback_transfer q table pc pre op = Some post ->
  readback_row q w value v pre op post.
Proof.
  intros Range Targets Literal Known Check.
  destruct pre as [|r| |r|]; cbn [readback_transfer] in Check.
  - unfold rb_start in Check.
    destruct (Nat.eqb pc (rb_literal q)) eqn:Index.
    + apply Nat.eqb_eq in Index. specialize (Literal Index).
      inspect_opcode Check.
      * injection Check as <-. injection Literal as <-. now constructor.
      * destruct (rb_store_at _ _ _ _ _ _ _ Targets Check) as [-> [Area At]].
        injection Literal as <-. now constructor.
    + destruct (auxiliary op) eqn:OK; [|discriminate].
      injection Check as <-. now constructor.
  - inspect_opcode Check.
    destruct (gpr_eqb _ _) eqn:Source; [|discriminate]. apply gpr_eqb_eq in Source as ->.
    destruct (rb_store_at _ _ _ _ _ _ _ Targets Check) as [-> [Area At]].
    now constructor.
  - unfold rb_after in Check.
    destruct (_ && _) eqn:Keep.
    + apply andb_true_iff in Keep as [OK Bytes]. injection Check as <-. now constructor.
    + inspect_opcode Check.
      destruct (rb_load_at _ _ _ _ _ _ _ _ _ _ Range Known Targets Check)
        as [-> [Area At]]. now constructor.
  - inspect_opcode Check.
    all: destruct (gpr_eqb _ _) eqn:Source; [|discriminate];
      apply gpr_eqb_eq in Source as ->; injection Check as <-; constructor.
  - inspect_opcode Check.
    all: injection Check as <-; constructor.
Qed.
