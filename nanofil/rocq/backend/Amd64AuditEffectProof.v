(** For each instruction we check the byte interval that it
    can read or change. The interval is available even when
    a missing mapping stops execution. For a saved register
    we also recover the exact word written to memory. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect.
Import ListNotations.
Local Open Scope Z_scope.

Definition stored_word op v t :=
  match op with
  | Push =>
      read_at S64 (bytes t) (effective_address (mkAddress RSP (-8)) v) = get_reg S64 RBP v
  | Ordinary (IStore S64 src addr) =>
      read_at S64 (bytes t) (effective_address addr v) = get_reg S64 src v
  | _ => True
  end.

Lemma audit_stored_word rt h op v act t :
  audit_step rt h op v = Some (act,t) -> stored_word op v t.
Proof.
  destruct op; cbn [stored_word]; try solve [intro; exact I].
  - destruct i; try solve [intro; exact I]. destruct z; try solve [intro; exact I].
    cbn [audit_step step]. destruct (accessible _ _ _); [|discriminate].
    intro H. injection H as <- <-. cbn [bytes set_bytes].
    rewrite read_write_at_same. apply wrap_small, get_reg_range.
  - cbn [audit_step]. destruct (accessible _ _ _); [|discriminate].
    intro H. injection H as <- <-. cbn [bytes set_reg set_bytes].
    change (read_at S64 (write_at S64 (bytes v) (wrap S64 (get_reg S64 RSP v - 8))
      (get_reg S64 RBP v)) (wrap S64 (get_reg S64 RSP v - 8)) = get_reg S64 RBP v).
    rewrite read_write_at_same. apply wrap_small, get_reg_range.
Qed.

(** ## Integer operands

    A successful load needs a mapping for the source width,
    even when the destination is wider. A store can change
    only the bytes of its destination. *)

Local Lemma read_effect v t a z :
  accessible z (effective_address a v) v = true ->
  mapped t = mapped v -> bytes t = bytes v ->
  operand_effect v t a (operand_size z) Read.
Proof.
  unfold operand_effect, operand_size. rewrite Nat2Z.id. intros M T B.
  exact (conj M (conj T B)).
Qed.

Local Lemma write_effect v t a z n :
  accessible z (effective_address a v) v = true ->
  mapped t = mapped v -> bytes t = write_at z (bytes v) (effective_address a v) n ->
  operand_effect v t a (operand_size z) Write.
Proof.
  unfold operand_effect, operand_size. rewrite Nat2Z.id. intros M T B.
  split; [exact M|]. split; [exact T|]. rewrite B. apply write_bytes_outside.
Qed.

Local Ltac register_step :=
  let H := fresh in intro H; injection H as _ <-; split; reflexivity.

Local Lemma ordinary_effect rt h i v act t :
  audit_step rt h (Ordinary i) v = Some (act,t) -> instruction_effect v t (Ordinary i).
Proof.
  destruct i; cbn [audit_step step instruction_effect touches ordinary_footprint].
  - register_step.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate].
    intro H. injection H as _ <-. apply read_effect; [exact Map|reflexivity|reflexivity].
  - destruct (size_ltb _ _); [|discriminate]. destruct (accessible _ _ _) eqn:Map; [|discriminate].
    intro H. injection H as _ <-. apply read_effect; [exact Map|reflexivity|reflexivity].
  - destruct (accessible _ _ _) eqn:Map; [|discriminate].
    intro H. injection H as _ <-. eapply write_effect; [exact Map|reflexivity|reflexivity].
  - destruct (size_ltb _ _); [register_step|discriminate].
  - destruct (size_ltb _ _); [register_step|discriminate].
  - destruct (binary_writes _); register_step.
  - destruct o; register_step.
  - register_step.
  - destruct z; try discriminate; register_step.
  - destruct z; try discriminate;
      destruct (divide_words _ _ _ _ _); try discriminate; register_step.
  - destruct z; try discriminate; register_step.
  - destruct z; try discriminate; register_step.
  - register_step.
  - destruct (condition_holds _ _); register_step.
  - destruct z; try discriminate; register_step.
  - destruct z; try discriminate; register_step.
  - register_step.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate].
    intro H. injection H as _ <-. apply read_effect; [exact Map|reflexivity|reflexivity].
Qed.

(** ## The procedure instructions

    The stack pointer and frame pointer already contain
    machine words. Their effective addresses at displacement
    zero are exactly the words the procedure runner uses. *)

Local Lemma at_register r v :
  effective_address (mkAddress r 0) v = get_reg S64 r v.
Proof.
  unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r. apply wrap_small, get_reg_range.
Qed.

Local Lemma exchange_effect h z r v a :
  accessible z (effective_address a v) v = true ->
  operand_effect v (cmpxchg_state h z (effective_address a v) r v) a (operand_size z) Write.
Proof.
  intro Map. unfold cmpxchg_state. destruct (read_at _ _ _ =? get_reg _ _ _).
  - eapply write_effect; [exact Map|reflexivity|reflexivity].
  - unfold operand_effect, operand_size. rewrite Nat2Z.id.
    split; [exact Map|]. split; [reflexivity|]. intros x _. reflexivity.
Qed.

Local Lemma extended_effect write v t a :
  x87_transfer write (effective_address a v) v = Some t ->
  operand_effect v t a 10 (if write then Write else Read).
Proof.
  unfold x87_transfer. destruct (x87_mapped _ _) eqn:Map; [|discriminate].
  destruct write.
  - destruct (x87 v) as [|word tail]; [discriminate|].
    destruct (x87_room _); [|discriminate]. intro H. injection H as <-.
    split; [exact Map|]. split; [reflexivity|]. cbn [bytes set_x87 set_bytes].
    apply write_bytes_outside.
  - destruct (x87_room _); [|discriminate].
    generalize (read_bytes 10 (bytes v) (effective_address a v)) as word.
    intros word H. injection H as <-. split; [exact Map|]. now split.
Qed.

Theorem audit_effect rt h op v act t :
  audit_step rt h op v = Some (act,t) -> instruction_effect v t op.
Proof.
  destruct op.
  1: apply ordinary_effect.
  all: cbn [audit_step instruction_effect touches].
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    split; [exact Map|]. split; [reflexivity|]. apply write_bytes_outside.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    unfold operand_effect. rewrite at_register. split; [exact Map|]. now split.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    unfold operand_effect. rewrite at_register. split; [exact Map|]. now split.
  - register_step.
  - register_step.
  - intro. exact I.
  - register_step.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    eapply read_effect; [exact Map|reflexivity|reflexivity].
  - destruct (Amd64Asm.immediate_fits _ _ && accessible _ _ _) eqn:Valid; [|discriminate].
    apply andb_true_iff in Valid as [_ Map]. intro H. injection H as _ <-.
    split; [exact Map|]. now split.
  - register_step.
  - destruct (symbol_address _ _); [register_step|discriminate].
  - destruct (Amd64Asm.immediate_fits _ _ && accessible _ _ _) eqn:Valid; [|discriminate].
    apply andb_true_iff in Valid as [_ Map]. intro H. injection H as _ <-.
    eapply write_effect; [exact Map|reflexivity|reflexivity].
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    now apply exchange_effect.
  - destruct (x87_transfer _ _ _) eqn:Transfer; [|discriminate]. intro H. injection H as _ <-.
    now apply extended_effect.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    repeat split.
  - register_step.
  - discriminate.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    split; [reflexivity|]. split; [reflexivity|]. apply write_bytes_outside.
  - destruct (accessible _ _ _) eqn:Map; [|discriminate]. intro H. injection H as _ <-.
    split; [exact Map|]. now split.
Qed.

(** The mapping obligation follows from a successful step.
    Its contrapositive rules out a successor for every attempt
    that crosses an unmapped byte. *)
Theorem audit_unmapped rt h op v addr n r :
  touches op = Operand addr n r ->
  all_mapped (Z.to_nat n) (mapped v) (effective_address addr v) = false ->
  audit_step rt h op v = None.
Proof.
  intros Footprint Missing. destruct (audit_step rt h op v) as [[act t]|] eqn:Step; [|reflexivity].
  pose proof (audit_effect _ _ _ _ _ _ Step) as Effect.
  unfold instruction_effect in Effect. rewrite Footprint in Effect.
  destruct Effect as [Present _]. rewrite Missing in Present. discriminate.
Qed.
