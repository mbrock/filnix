(** Before accepting a machine instruction we check its
    operand and any special requirements of the calling
    convention. In particular a return must use the original
    stack pointer, and a poll must use the caller's thread.

    The proof separates an attempted access from the effect of
    a successful step. A fault can stop the step after we have
    already established permission for the entire operand. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64NativeRenew Amd64AuditFindGuard Amd64LoopAttempt
  Amd64AuditSpans Amd64AuditEffect Amd64AuditDecode
  Amd64AuditAccess Amd64AuditRegisters
  Amd64AuditPermit Amd64AuditTransfer Amd64AuditEffectProof Amd64AuditWords Amd64Poll.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The calling convention

    The procedure can call the poll helper. It can also
    stop at the access reporter or the stack overflow handler.
    We reject calls without a contract. *)

Definition at_input k r d :=
  has_origin (Origin r d) (known_reg (words k) r).

Definition convention k op :=
  match op with
  | Trap => false
  | Invoke name => String.eqb name poll_helper && at_input k RDI 0
  | Push | Return => at_input k RSP 0
  | Leave => has_origin (Origin RSP (-8)) (known_reg (words k) RBP)
  | _ => true
  end.

Definition respects w v op :=
  match op with
  | Invoke name => name = poll_helper /\ get_reg S64 RDI v = thread w
  | Push | Return => get_reg S64 RSP v = sp w
  | Leave => get_reg S64 RBP v = sp w - 8
  | _ => True
  end.

Definition poll_contract a w rt :=
  forall v t, get_reg S64 RDI v = thread w ->
    call_helper rt poll_helper v = Some t ->
    kept_regs v t caller_saved /\ preserves a w v t /\
    forall p, sp w - stack_depth a <= p < sp w -> bytes t p = bytes v p.

Lemma input_matches w k v r :
  holds (initial w) v (words k) -> at_input k r 0 = true ->
  get_reg S64 r v = get_reg S64 r (initial w).
Proof.
  intros Valid At. unfold at_input in At. apply has_origin_eq in At.
  rewrite (holds_reg _ _ _ Valid _ _ At). apply input_word.
Qed.

Lemma convention_sound a w k v op :
  well_placed a w -> holds_all a w k v ->
  convention k op = true -> respects w v op.
Proof.
  intros Layout (_ & Known & _) Check.
  destruct op; cbn [convention respects] in *; try exact I;
    try solve [apply (input_matches _ _ _ _ Known Check)].
  - apply has_origin_eq in Check. rewrite (holds_reg _ _ _ Known _ _ Check).
    pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
    change (wrap S64 (sp w + -8) = sp w - 8). rewrite wrap_small by lia. lia.
  - rewrite andb_true_iff, String.eqb_eq in Check.
    split; [exact (proj1 Check)|exact (input_matches _ _ _ _ Known (proj2 Check))].
Qed.

Definition permission a k op :=
  if convention k op then
    match touches op with
    | Operand addr n need => check_operand a k op addr n need
    | IndexedRead _ _ | IndexedWrite _ _ => None
    | _ => Some None
    end
  else None.

Definition permitted a w v op stack :=
  respects w v op /\
  match touches op with
  | Operand addr n need =>
      authorized a w (area_of addr) (effective_address addr v) n need (alignment_of op) stack
  | IndexedRead _ _ | IndexedWrite _ _ => False
  | _ => stack = None
  end.

Theorem permission_sound a w k v op stack :
  well_placed a w -> holds_all a w k v ->
  permission a k op = Some stack -> permitted a w v op stack.
Proof.
  intros Layout Known Test. unfold permission in Test.
  destruct (convention k op) eqn:Ok; [|discriminate].
  split; [exact (convention_sound _ _ _ _ _ Layout Known Ok)|].
  destruct (touches op) as [|addr n need| | |]; try congruence.
  eapply operand_permitted; eassumption.
Qed.

(** ## Preserving the analysis across a step

    A write inside the frame replaces or invalidates any
    overlapping slot. For a payload or thread write we keep
    all the slots because the address is outside the frame. *)

Definition frame_change a w k v t op (stack : option Z) :=
  match stack with
  | None => kept_slots (initial w) v t (words k)
  | Some d => exists addr width, touches op = Operand addr width Write /\
      -stack_depth a <= d /\ d + width <= 0 /\
      effective_address addr v = sp w + d
  end.

Lemma helper_contract rt h a w name v act t :
  poll_contract a w rt -> respects w v (Invoke name) ->
  audit_step rt h (Invoke name) v = Some (act,t) ->
  kept_regs v t caller_saved /\ preserves a w v t /\
  forall p, sp w - stack_depth a <= p < sp w -> bytes t p = bytes v p.
Proof.
  intros Contract [-> ThreadReg] Step. cbn [audit_step] in Step.
  destruct (call_helper rt poll_helper v) as [u|] eqn:Call; [|discriminate].
  injection Step as <- <-. exact (Contract _ _ ThreadReg Call).
Qed.

Lemma checked_effect a w rt h k v op stack act t :
  well_placed a w -> poll_contract a w rt ->
  holds_all a w k v -> permitted a w v op stack ->
  audit_step rt h op v = Some (act,t) ->
  preserves a w v t /\ frame_change a w k v t op stack.
Proof.
  intros Layout Contract (_ & _ & Slots & _) (Convention & Permit) Step.
  pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold instruction_effect in Effect.
  destruct (touches op) as [|addr n need|name| |] eqn:Mode.
  - subst stack. destruct Effect as [Map Bytes].
    split; [now apply preserves_same|now apply kept_slots_same].
  - destruct Permit as (Allowed & _ & Location).
    destruct Effect as (Mapped & Map & Bytes).
    destruct need.
    + destruct stack; [destruct Location as [Never _]; discriminate|].
      split; [now apply preserves_same|now apply kept_slots_same].
    + split; [exact (preserves_write _ _ _ _ _ _ Layout Allowed Map Bytes)|].
      destruct stack as [d|].
      * destruct Location as (_ & Lo & Hi & At).
        exists addr,n. exact (conj Mode (conj Lo (conj Hi At))).
      * exact (kept_slots_apart _ _ _ _ _ _ _ Slots Bytes (Location eq_refl)).
  - subst stack. apply helper_touch in Mode. subst op.
    destruct (helper_contract _ _ _ _ _ _ _ _ Contract Convention Step) as (_ & Safe & Bytes).
    split; [exact Safe|]. exact (kept_slots_inside _ _ _ _ _ Slots Bytes).
  - contradiction.
  - contradiction.
Qed.

Definition propagate op stack k :=
  Knowledge (update_words op stack (words k)) (claims k).

Theorem propagate_sound a w rt h k v op stack act t :
  well_placed a w -> poll_contract a w rt ->
  holds_all a w k v -> permitted a w v op stack ->
  audit_step rt h op v = Some (act,t) ->
  holds_all a w (propagate op stack k) t.
Proof.
  intros Layout Contract Known Permit Step.
  destruct (checked_effect _ _ _ _ _ _ _ _ _ _ Layout Contract Known Permit Step)
    as [Safe FrameStep].
  destruct Known as (Before & Values & Slots & Claims).
  assert (Kept : forall name, op = Invoke name -> kept_regs v t caller_saved).
  { intros name ->. exact (proj1 (helper_contract _ _ _ _ _ _ _ _ Contract (proj1 Permit) Step)). }
  destruct (update_words_sound _ _ _ _ _ _ _ _ _ _ Values Slots
    (proj2 (stack_extent _ _ Layout)) Step (audit_effect _ _ _ _ _ _ Step)
    (audit_stored_word _ _ _ _ _ _ Step) Kept FrameStep) as [After Bounded].
  exact (conj (preserves_trans _ _ _ _ _ Before Safe) (conj After (conj Bounded Claims))).
Qed.
