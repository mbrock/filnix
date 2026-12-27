(** A pointer store can touch the collector's marking flag,
    call a barrier and write an indexed shadow word. We check
    the arguments and addresses of those instructions before
    giving them permission. Every other instruction uses the
    ordinary audit rules. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64Barrier Amd64AuditLines Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditSpans Amd64AuditShadowLayout Amd64AuditDecode
  Amd64AuditDerefPlan Amd64AuditRegisters Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditTransfer Amd64AuditCheck Amd64AuditDirect Amd64AuditWriteLayout
  Amd64AuditWritePrefix Amd64AuditWriteTracker.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The runtime interface

    The marking flag occupies a separate four-byte region.
    A returning barrier must preserve the frame and the
    ordinary protected bytes. We state its contract only
    for a call using this thread and a known lower word. *)

Definition marking_word a w storage rt p :=
  symbol_address rt marking_symbol = Some p /\ metadata_zone a w p 4 /\
  forall x, p <= x < p+4 -> ~shadow_byte w storage x.

Definition marking_grant a w storage rt code pc p :=
  instructions_before code pc marking_load = true /\ marking_word a w storage rt p.

Definition barrier_inputs a w v :=
  get_reg S64 RDI v = thread w /\ write_lower_input a w (get_reg S64 RSI v).

Record store_runtime a w storage rt : Prop := {
  store_poll : poll_contract a w rt;
  marking_location : exists p, marking_word a w storage rt p;
  store_barrier : forall v t,
    barrier_inputs a w v -> call_helper rt barrier_helper v = Some t ->
    kept_regs v t caller_saved /\ preserves a w v t /\ frame_stable a w v t
}.

Definition marking_test := CompareZero (mkAddress RAX 0).
Definition shadow_store := IndexedStore (mkAddress RDX 0) R8 RSI.
Definition primary_store := ins "mov" "q" [reg "r9";mem 0 "rax"].

Definition paired_store code pc := nth_error code (S pc) = Some primary_store.

Lemma paired_store_sound code pc :
  instructions_at code (S pc) [primary_store] = true -> paired_store code pc.
Proof.
  rewrite instructions_at_spec. intro Placed.
  pose proof (Placed O primary_store eq_refl) as At. now rewrite Nat.add_0_r in At.
Qed.

Definition write_extra a w storage rt code pc v op :=
  (op = Invoke barrier_helper /\ barrier_inputs a w v) \/
  (op = marking_test /\ marking_grant a w storage rt code pc (get_reg S64 RAX v)) \/
  (op = shadow_store /\ paired_store code pc /\ write_lower_input a w (get_reg S64 RSI v) /\
   exists root, store_address a w storage root v).

Definition write_allowed a w storage rt code pc v op stack :=
  permitted a w v op stack \/ (stack = None /\ write_extra a w storage rt code pc v op).

(** ## Checking the index and the source word

    The array and the span must belong to the same
    input root. The source lower word must come from
    an input root or from the instructions that clear
    a pointer. The next instruction must write the address
    to the primary word. *)

Definition index_ready k state :=
  match state,write_root k with
  | IndexedArray root, Some found => gpr_eqb root found
  | _,_ => false
  end.

Definition check_extra a code pc k state op :=
  if opcode_dec op (Invoke barrier_helper) then
    at_input k RDI 0 && lower_register a k
  else if opcode_dec op marking_test then instructions_before code pc marking_load
  else if opcode_dec op shadow_store then
    instructions_at code (S pc) [primary_store] && index_ready k state &&
    (lower_register a k || instructions_before code pc clear_inputs)
  else false.

Definition write_permission a code pc cx k state op :=
  match check_permission a code pc cx k op with
  | Some stack => Some stack
  | None => if check_extra a code pc k state op then Some None else None
  end.

Lemma index_ready_sound a w storage k state v :
  well_placed a w -> store_layout a w storage -> holds_all a w k v ->
  tracks a w storage state v -> index_ready k state = true ->
  exists root, store_address a w storage root v.
Proof.
  intros Layout Metadata Known Track Test. destruct state; try discriminate Test.
  unfold index_ready in Test. destruct (write_root k) as [r|] eqn:Root; [|discriminate].
  apply gpr_eqb_eq in Test as <-.
  destruct (write_root_sound _ _ _ _ _ Layout Known Root) as [Lower Grant].
  exists root. exact (shadow_destination_exact _ _ _ _ _ Layout Metadata Lower Grant
    (proj1 Track) (proj2 Track)).
Qed.

Lemma check_extra_sound rt hs entry code s pc n v a w storage k state op :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  holds_all a w k v -> tracks a w storage state v ->
  arrives rt hs entry code s n pc v ->
  check_extra a code pc k state op = true -> write_extra a w storage rt code pc v op.
Proof.
  intros Layout Metadata Runtime Known Track Seen. unfold check_extra.
  destruct (opcode_dec _ _) as [->|].
  - rewrite andb_true_iff. intros [Thread Source]. left. split; [reflexivity|].
    split; [exact (input_matches _ _ _ _ (proj1 (proj2 Known)) Thread)|].
    exact (lower_register_sound _ _ _ _ Known Source).
  - destruct (opcode_dec _ _) as [->|].
    + intro Load. right. left. split; [reflexivity|].
      destruct (marking_location _ _ _ _ Runtime) as (p & Symbol & Area & Apart).
      pose proof (marking_before _ _ _ _ _ _ _ _ _ Symbol Load Seen) as Address.
      destruct Area as (Lo & Size & Hi & Rest).
      rewrite Address, wrap_small by (change (size_modulus S64) with (2^64); lia).
      split; [exact Load|]. exact (conj Symbol (conj (conj Lo (conj Size (conj Hi Rest))) Apart)).
    + destruct (opcode_dec _ _) as [->|]; [|discriminate].
      rewrite !andb_true_iff, orb_true_iff. intros [[Pair Ready] Source].
      right. right. split; [reflexivity|]. split; [now apply paired_store_sound|]. split.
      * destruct Source as [Input|Clear].
        -- exact (lower_register_sound _ _ _ _ Known Input).
        -- left. exact (proj1 (cleared_inputs _ _ _ _ _ _ _ _ Clear Seen)).
      * exact (index_ready_sound _ _ _ _ _ _ Layout Metadata Known Track Ready).
Qed.

Theorem write_permission_sound rt hs entry code s pc n v a w storage cx k state op stack :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  holds_all a w k v -> tracks a w storage state v ->
  arrives rt hs entry code s n pc v ->
  write_permission a code pc cx k state op = Some stack ->
  write_allowed a w storage rt code pc v op stack.
Proof.
  intros Layout Metadata Runtime Known Track Seen. unfold write_permission.
  destruct (check_permission _ _ _ _ _ _) as [old|] eqn:Checked.
  - intro H. injection H as <-. left.
    exact (check_permission_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Seen Known Checked).
  - destruct (check_extra _ _ _ _ _ _) eqn:Extra; [|discriminate].
    intro H. injection H as <-. right. split; [reflexivity|].
    exact (check_extra_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Layout Metadata Runtime Known Track Seen Extra).
Qed.
