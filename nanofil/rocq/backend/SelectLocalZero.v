(** Before publishing a local to the collector, the machine clears two
    ranges of the [[frame]]. One holds the payload and the other holds
    its [[aux]] words. The same loop leaves every other byte intact. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect
  Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectSpill SelectPhiLiteral.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Clear.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (s : machine) (Bounds : within c s).

Lemma clear_words n d u (post : machine -> Prop) : get_reg S64 RBP u = stack s - 8 ->
  (forall i, 0 <= i < Z.of_nat n -> slot_ok rc s u (d - 8*i)) ->
  (forall t, t = set_bytes (bytes t) u ->
    (forall x, at_slot s d <= x < at_slot s d + 8 * Z.of_nat n -> bytes t x = 0) ->
    (forall x, ~ at_slot s d <= x < at_slot s d + 8 * Z.of_nat n -> bytes t x = bytes u x) -> post t) ->
  trace a c lo l (zero_words n (-d)) u post.
Proof.
  revert d u. induction n as [|n IH]; intros d u BP Slots Done.
  - apply Done; [destruct u; reflexivity|intros; lia|reflexivity].
  - cbn [zero_words]. assert (Slot : slot_ok rc s u d).
    { replace d with (d-8*0) by lia. apply Slots. lia. }
    set (v := set_bytes (write_at S64 (bytes u) (at_slot s d) 0) u).
    destruct (direct_store a c lo l rc s Bounds u d 0 Slot BP eq_refl) as (op & suf & args & Eq & Safe & Step).
    injection Eq as <- <- <-. split; [exact Safe|]. intros h pc. exists v. split; [apply Step|].
    change eight with 8. replace (-d + 8) with (-(d-8)) by lia.
    assert (Rest : forall i, 0 <= i < Z.of_nat n -> slot_ok rc s v (d-8-8*i)).
    { intros i Range. specialize (Slots (i+1) ltac:(lia)). replace (d-8-8*i) with (d-8*(i+1)) by lia.
      destruct Slots. constructor; assumption. }
    apply IH; [exact BP|exact Rest|]. intros t T Zero Outside. apply Done; [exact T| |].
    + intros x Range. destruct (Z_lt_dec x (at_slot s d + 8)); [|apply Zero; unfold at_slot in *; lia].
      rewrite Outside by (unfold at_slot in *; lia).
      change (write_bytes 8 (bytes u) (at_slot s d) 0 x = 0).
      replace x with (at_slot s d + (x-at_slot s d)) by lia. rewrite write_bytes_inside by lia.
      unfold byte_of. rewrite Z.div_0_l by (apply Z.pow_nonzero; lia). reflexivity.
    + intros x Range. rewrite Outside by (unfold at_slot in *; lia). apply write_bytes_outside. cbn. lia.
Qed.

(** The collector finds the shadow words through a pointer in the
    root table. The machine writes the word count before it publishes
    that pointer, even when the payload is empty. *)
Definition published u d root count :=
  let p := at_slot s d in
  let t := set_bytes (write_at S64 (bytes u) p count) u in
  set_bytes (write_at S64 (bytes t) (at_slot s root) p) (set_reg S64 RAX p t).

Lemma publish u d root count (post : machine -> Prop) : get_reg S64 RBP u = stack s - 8 ->
  slot_ok rc s u d -> slot_ok rc s u root -> immediate_fits S64 count = true ->
  post (published u d root count) -> trace a c lo l
    [ins "mov" "q" [imm count; Layout.mem (-d) "rbp"];
     ins "lea" "q" [Layout.mem (-d) "rbp"; reg "rax"];
     ins "mov" "q" [reg "rax"; Layout.mem (-root) "rbp"]] u post.
Proof.
  intros BP D Root Fit Done.
  set (t := set_bytes (write_at S64 (bytes u) (at_slot s d) count) u).
  destruct (direct_store a c lo l rc s Bounds u d count D BP Fit) as (op & suf & args & Eq & Safe & Step).
  injection Eq as <- <- <-. split; [exact Safe|]. intros h pc. exists t. split; [apply Step|].
  set (addr := mkAddress RBP (-d)).
  assert (Decode : audit_decode (Ins "lea" (Some "q") [Layout.mem (-d) "rbp"; reg "rax"]) = Some (Lea addr RAX)).
  { unfold addr. lazy -[fits_signed Z.opp]. now rewrite (slot_disp _ _ _ _ D). }
  split.
  - exists (Basic (Lea addr RAX)). split.
    + exact (f_equal (option_map Basic) Decode).
    + intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intros h' pc'. set (v := set_reg S64 RAX (at_slot s d) t). exists v. split.
    + cbn [file_step ins local_call extra_decode helper_form is_ret].
      match goal with |- context [procedure_step _ _ ?line _] =>
        rewrite (audit_decode_sound rt h' line (Lea addr RAX) t Decode) end. cbn [audit_step].
      change (effective_address addr t) with (effective_address (mkAddress RBP (-d)) u).
      now rewrite (slot_pointer _ _ _ _ D BP).
    + assert (Slot : slot_ok rc s v root) by (destruct Root; constructor; assumption).
      eapply trace_move; [exact (save_slot a c lo l s Bounds rc v root "rax" RAX eq_refl Slot BP)|].
      unfold v. rewrite get_set_reg_same by easy. rewrite wrap_small; [exact Done|].
      pose proof (slot_pointer _ _ _ _ D BP) as Ptr. rewrite <- Ptr. unfold effective_address. apply wrap_range.
Qed.

Definition cleared u t d n := t = set_bytes (bytes t) u /\
  (forall x, at_slot s d <= x < at_slot s d + 8*n -> bytes t x = 0) /\
  (forall x, ~ at_slot s d <= x < at_slot s d + 8*n -> bytes t x = bytes u x).

Lemma cleared_slots u t d n off : cleared u t d n -> slot_ok rc s u off -> slot_ok rc s t off.
Proof. intros [Eq _] Slots. rewrite Eq. destruct Slots. constructor; assumption. Qed.

Lemma initialize b index x obj root u (post : machine -> Prop) :
  let n := ls_padded obj / 8 in let p := ls_payload obj in let d := ls_aux obj in
  nm_find x (cx_locals (rc_cx rc)) = Some obj -> slot (rc_cx rc) (KStackAux x) = Some root ->
  get_reg S64 RBP u = stack s - 8 -> 0 <= n -> immediate_fits S64 n = true ->
  slot_ok rc s u d -> slot_ok rc s u root ->
  (forall i, 0 <= i < n -> slot_ok rc s u (p - 8*i) /\ slot_ok rc s u (d-8-8*i)) ->
  (forall t v, cleared u t p n -> cleared t v (d-8) n -> post (published v d root n)) ->
  trace a c lo l (raction_lines rc b index (AInitializeLocal x)) u post.
Proof.
  intros n p d Obj Root BP Pos Fit D R Slots Done.
  cbn [raction_lines]. rewrite Obj. unfold slot_store,with_slot. rewrite Root. unfold eight. fold n p d.
  replace (8-d) with (-(d-8)) by lia.
  eapply trace_app with (mid:=fun t => cleared u t p n).
  - apply clear_words; [exact BP| |]; rewrite Z2Nat.id by lia; [intros; now apply Slots|intros; now split].
  - intros t First. assert (Base : get_reg S64 RBP t = stack s - 8) by (rewrite (proj1 First); exact BP).
    eapply trace_app with (mid:=fun v => cleared t v (d-8) n).
    + apply clear_words; [exact Base| |]; rewrite Z2Nat.id by lia.
      * intros i Range. eapply cleared_slots; [exact First|now apply Slots].
      * intros. now split.
    + intros v Second. apply publish; [rewrite (proj1 Second); exact Base| | |exact Fit|now apply (Done t)].
      all: eapply cleared_slots; [exact Second|]; eapply cleared_slots; eassumption.
Qed.
End Clear.
