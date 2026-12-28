(** We can use the same facts before and after a word access
    when the proof does not depend on registers that the access
    overwrites. This lets us keep a [[capability]] and its range
    across a sequence of instructions of arbitrary length.

    A load may destroy an address that the next access needs.
    We require the invariant to leave the load destination
    unspecified. Stores have no such restriction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI Amd64AuditABIRun
  Amd64AllocatedHome Amd64EmitLinear Amd64EmitReuse Amd64AuditWords.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Lemma knowledge_order k k' :
  weaker k k' = true <->
  supplies (words k) (words k') /\ incl (claims k') (claims k).
Proof.
  unfold weaker, incl.
  rewrite andb_true_iff, facts_weaken_spec, forallb_forall.
  split; intros [Value Claims]; split; auto; intros c Member; now apply knows_spec, Claims.
Qed.

Lemma self_edge k : weaker k k = true.
Proof.
  apply knowledge_order. split; [apply facts_weaken_spec, facts_weaken_refl|apply incl_refl].
Qed.

Lemma stronger_edge k k' table target :
  weaker k k' = true ->
  checked_edge weaker table k' target = true ->
  checked_edge weaker table k target = true.
Proof.
  destruct target as [pc|]; [|discriminate].
  intros Strong Pass. destruct (edge_accepted _ _ _ _ Pass) as (pre & Slot & Weak).
  unfold checked_edge. rewrite Slot.
  apply knowledge_order in Strong as [[R S] C].
  apply knowledge_order in Weak as [[R' S'] C'].
  apply knowledge_order. split; [split|]; eauto using incl_tran.
Qed.

Definition stable_words k need home :=
  known_reg (words k) RAX = None /\
  (need = Read -> known_reg (words k) (home_register home) = None).

(** ## What survives the load or store

    The ABI checker may add permissions to either row.
    The original claims remain valid and both instructions
    leave the tracked frame slots alone. *)

Lemma word_preserves a code cx pc k src off need home :
  stable_words k need home ->
  let mid := after_address a code cx pc k src off in
  weaker (after_data a code cx pc mid need home) k = true.
Proof.
  intros [Scratch Output] mid.
  destruct (learning_preserves a code pc cx k) as [First Keep].
  destruct (learning_preserves a code (S pc) cx mid) as [Second More].
  apply knowledge_order. split; [split|].
  - intros r o Known.
    cbn [after_data propagate words update_words]. rewrite Second.
    unfold mid, after_address. cbn [propagate words update_words]. rewrite First.
    assert (Other : gpr_eqb r RAX = false).
    { destruct (gpr_eqb r RAX) eqn:E; [|reflexivity].
      apply gpr_eqb_eq in E. subst r. congruence. }
    destruct need.
    + assert (Distinct : gpr_eqb r (home_register home) = false).
      { destruct (gpr_eqb r (home_register home)) eqn:E; [|reflexivity].
        apply gpr_eqb_eq in E. subst r. rewrite Output in Known by reflexivity. discriminate. }
      cbn [data_op address_op update_registers ordinary_registers tracked_result remember_reg known_reg].
      now rewrite Distinct, Other.
    + cbn [data_op address_op update_registers ordinary_registers tracked_result writes forget existsb remember_reg known_reg]. now rewrite Other.
  - intros d o Stored.
    cbn [after_data propagate words update_words]. rewrite update_registers_slots, Second.
    unfold mid, after_address. cbn [propagate words update_words].
    now rewrite update_registers_slots, First.
  - intros c Member. apply More, Keep, Member.
Qed.

(** ## Connecting the next fragment

    We place the two instructions and their rows at the same
    offset. If the next fragment accepts the original facts,
    both rows pass the ordinary checker. *)

Definition word_rows a code cx pc k src off :=
  [Some k;Some (after_address a code cx pc k src off)].

Lemma word_edges a code cx table rc b i need p off value src home pc k :
  nm_find p (rc_reg rc) = Some src ->
  nm_find value (rc_reg rc) = Some home ->
  fits_signed S32 off = true ->
  covers_word k src off need ->
  stable_words k need home ->
  placed code pc (reinst_lines rc b (word_site i need p off value)) ->
  placed table pc (word_rows a code cx pc k src off) ->
  checked_edge weaker table k (Some (pc + 2)) = true ->
  checked_edge weaker table k (Some pc) = true /\
  check_rows code weaker (abi_transfer a code cx) table pc
    (word_rows a code cx pc k src off) = true.
Proof.
  intros Pointer Value Fits Covered Stable Here Rows Next.
  pose proof (certify_word a code cx rc b i need p off value src home pc k
    Pointer Value Fits Covered) as Build.
  eapply (fun Exit => proj2 (linear_checked _ _ _ _ _ _ _ _ _ self_edge Build Here Rows Exit)).
  eapply stronger_edge; [exact (word_preserves _ _ _ _ _ _ _ _ _ Stable)|].
  now rewrite (selected_word _ _ _ _ _ _ _ _ _ Pointer Value).
Qed.
