(** A native instruction can change both registers and
    memory. We show that the procedure audit preserves its
    account of input words across one such step.

    The memory check supplies the offset of a stack write
    or proves that the known slots survive. A push can
    establish a new stack fact even as it changes the
    register that addresses the stack. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditState Amd64AuditFacts
  Amd64AuditTransfer Amd64AuditRegisters Amd64AuditEffect Amd64AuditEffectProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking a stack write

    We look up the source register before the step. We
    discard every overlapping word even if we cannot
    determine what the instruction stored. *)

Definition store_origin op a :=
  match op with
  | Push => known_reg a RBP
  | Ordinary (IStore S64 src _) => known_reg a src
  | _ => None
  end.

Definition update_words (op : opcode) (stack : option Z) (a : facts) : facts :=
  let b := update_registers op a in
  match stack with
  | None => b
  | Some d =>
      match touches op with
      | Operand _ width Write => store_slot b d width (store_origin op a)
      | _ => b
      end
  end.

Lemma update_words_regs op stack a :
  known_reg (update_words op stack a) = known_reg (update_registers op a).
Proof.
  unfold update_words. destruct stack; [|reflexivity].
  destruct (touches op) as [|addr width need| | |]; [|destruct need| | |]; reflexivity.
Qed.

Lemma store_origin_sound s v t a op addr d width :
  holds s v a -> stored_word op v t ->
  touches op = Operand addr width Write ->
  effective_address addr v = get_reg S64 RSP s + d ->
  stored_origin s t d width (store_origin op a).
Proof.
  intros Valid Stored Touch At o Wide Known. rewrite <- At.
  destruct op as [i| | | | | | | | | | | | | | | | | | |]; try discriminate Known.
  - destruct i as [| | |z src target| | | | | | | | | | | | | | |]; try discriminate Known.
    destruct z; try discriminate Known. injection Touch as <- _.
    exact (eq_trans Stored (holds_reg _ _ _ Valid src o Known)).
  - injection Touch as <- _.
    exact (eq_trans Stored (holds_reg _ _ _ Valid RBP o Known)).
Qed.

Lemma stack_write_effect s v t op addr d width :
  instruction_effect v t op -> touches op = Operand addr width Write ->
  effective_address addr v = get_reg S64 RSP s + d ->
  writes_within v t (get_reg S64 RSP s + d) width.
Proof.
  unfold instruction_effect. intros Effect Touch At. rewrite Touch in Effect.
  rewrite <- At. exact (proj2 (proj2 Effect)).
Qed.

Lemma updated_slots op a d width value :
  slots (store_slot (update_registers op a) d width value) =
  slots (store_slot a d width value).
Proof. cbn [store_slot slots]. now rewrite update_registers_slots. Qed.

(** ## One machine step

    A helper contract preserves the registers that the
    caller can rely on. For a write into the frame, we
    need the offset to agree with the machine address and
    the whole access to fit inside the frame. *)

Theorem update_words_sound rt h op v act t a s depth stack :
  holds s v a ->
  slots_inside depth a ->
  depth <= get_reg S64 RSP s ->
  audit_step rt h op v = Some (act,t) ->
  instruction_effect v t op ->
  stored_word op v t ->
  (forall name, op = Invoke name -> kept_regs v t caller_saved) ->
  (match stack with
   | None => kept_slots s v t a
   | Some d => exists addr width,
       touches op = Operand addr width Write /\
       -depth <= d /\ d + width <= 0 /\
       effective_address addr v = get_reg S64 RSP s + d
   end) ->
  holds s t (update_words op stack a) /\ slots_inside depth (update_words op stack a).
Proof.
  intros Valid Inside Limit Step Effect Stored Calls Frame.
  pose proof (register_effect_all _ _ _ _ _ _ _ _ _ Valid Step Calls Inside Limit) as Regs.
  pose proof (update_registers_inside depth op a Inside) as Bounded.
  destruct stack as [d|]; cbn [update_words].
  - destruct Frame as (addr & width & Touch & Lo & Hi & At).
    rewrite Touch. split; [|exact (store_slot_inside _ _ _ _ _ Bounded Lo Hi)].
    constructor; [exact Regs|]. rewrite updated_slots.
    eapply store_slot_words; [exact Valid| |].
    + exact (stack_write_effect _ _ _ _ _ _ _ Effect Touch At).
    + exact (store_origin_sound _ _ _ _ _ _ _ _ Valid Stored Touch At).
  - split; [|exact Bounded]. constructor; [exact Regs|].
    rewrite update_registers_slots. intros d o Member.
    exact (kept_slot_sound _ _ _ _ _ _ Valid Frame Member).
Qed.
