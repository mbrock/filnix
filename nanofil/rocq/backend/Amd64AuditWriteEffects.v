(** We prove that the ordinary instruction rules and the
    three extra permissions preserve the facts needed for
    the next step. A store to the shadow array also gives
    an exact equation for the bytes it wrote. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64Barrier Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditSpans
  Amd64AuditShadowLayout Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditEffectProof Amd64AuditTransfer Amd64AuditWords Amd64AuditCheck
  Amd64AuditWriteLayout Amd64AuditWriteTracker Amd64AuditWriteTrackStep
  Amd64AuditWritePermission.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The saved array word

    An instruction that writes outside the frame leaves
    the saved word alone. The helper contracts require
    the same of every successful call. A frame write
    goes through the ordinary displacement check. *)

Lemma ordinary_frame rt h a w k v op stack act t :
  well_placed a w -> poll_contract a w rt ->
  holds_all a w k v -> permitted a w v op stack ->
  audit_step rt h op v = Some (act,t) ->
  tracked_frame a w k v t op stack.
Proof.
  intros Layout Contract Known Permit Step.
  destruct stack as [d|].
  - exact (proj2 (checked_effect _ _ _ _ _ _ _ _ _ _ Layout Contract Known Permit Step)).
  - destruct Permit as (Convention & Permit).
    pose proof (audit_effect _ _ _ _ _ _ Step) as Effect. unfold instruction_effect in Effect.
    destruct (touches op) as [|addr n need|name| |] eqn:Mode.
    + intros x Inside. now rewrite (proj2 Effect).
    + destruct Permit as (_ & _ & Position). destruct Effect as (_ & _ & Bytes).
      intros x Inside. destruct need.
      * now rewrite Bytes.
      * apply Bytes. specialize (Position eq_refl). lia.
    + apply helper_touch in Mode as ->.
      exact (proj2 (proj2 (helper_contract _ _ _ _ _ _ _ _ Contract Convention Step))).
    + contradiction.
    + contradiction.
Qed.

Lemma extra_frame rt h a w storage code pc v op act t :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  write_extra a w storage rt code pc v op ->
  audit_step rt h op v = Some (act,t) ->
  preserves a w v t /\ frame_stable a w v t /\
  (forall name, op = Invoke name -> kept_regs v t caller_saved).
Proof.
  intros Layout Metadata Runtime [(-> & Inputs)|[(-> & Mark)|(-> & Pair & Source & root & Target)]] Step.
  - cbn [audit_step] in Step.
    destruct (call_helper _ _ _) as [u|] eqn:Call; [|discriminate].
    injection Step as _ <-.
    destruct (store_barrier _ _ _ _ Runtime _ _ Inputs Call) as (Regs & Safe & Stable).
    exact (conj Safe (conj Stable (fun _ _ => Regs))).
  - cbn [marking_test audit_step] in Step.
    destruct (accessible _ _ _) in Step; [|discriminate]. injection Step as _ <-.
    split; [apply preserves_same; reflexivity|]. split; [intros x Inside; reflexivity|discriminate].
  - destruct (shadow_destination_zone _ _ _ _ _ Layout Metadata Target) as [Zone _].
    destruct (audit_effect _ _ _ _ _ _ Step) as (_ & Mapped & Outside).
    destruct (shadow_write_preserves _ _ _ _ _ Layout Zone Mapped Outside) as [Safe Stable].
    split; [exact Safe|]. split; [exact Stable|]. intros name Bad. discriminate Bad.
Qed.

(** ## The next machine state

    We retain the ordinary register and stack facts. A
    helper invalidates the caller-saved registers, and
    a write invalidates any slot it may have changed. *)

Theorem write_effect rt h a w storage code pc k v op stack act t :
  well_placed a w -> store_layout a w storage -> store_runtime a w storage rt ->
  holds_all a w k v -> write_allowed a w storage rt code pc v op stack ->
  audit_step rt h op v = Some (act,t) ->
  holds_all a w (propagate op stack k) t /\ tracked_frame a w k v t op stack.
Proof.
  intros Layout Metadata Runtime Known [Basic|[-> Extra]] Step.
  - pose proof (store_poll _ _ _ _ Runtime) as Contract.
    split; [exact (propagate_sound _ _ _ _ _ _ _ _ _ _ Layout Contract Known Basic Step)|].
    exact (ordinary_frame _ _ _ _ _ _ _ _ _ _ Layout Contract Known Basic Step).
  - destruct (extra_frame _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Runtime Extra Step)
      as (Safe & Frame & Calls).
    split; [|exact Frame]. destruct Known as (Before & Values & Slots & Claims).
    pose proof (kept_slots_inside _ (initial w) _ _ _ Slots Frame) as Kept.
    destruct (update_words_sound rt h op v act t (words k) (initial w) (stack_depth a) None
      Values Slots (proj2 (stack_extent _ _ Layout)) Step (audit_effect _ _ _ _ _ _ Step)
      (audit_stored_word _ _ _ _ _ _ Step) Calls Kept) as [After Bounded].
    exact (conj (preserves_trans _ _ _ _ _ Before Safe) (conj After (conj Bounded Claims))).
Qed.

(** ## The value written to the array

    A missing byte stops the instruction before it writes.
    Otherwise we identify all eight bytes, the actual lower
    word and the next machine state. The new word is either
    null or an authorized root and cannot look like a box. *)

Definition shadow_write_attempt a w storage v :=
  let p := shadow_destination v in
  let word := get_reg S64 RSI v in
  write_lower_input a w word /\ word mod 2 = 0 /\
  (exists c, Amd64NativeHeap.native_root (objects w) (read_only w) word c) /\
  metadata_zone a w p 8 /\
  exists root, store_address a w storage root v /\
    isolated_slot w storage (root_word w root) p.

Lemma shadow_write_ready a w storage rt code pc v stack addr index op :
  well_placed a w -> store_layout a w storage ->
  write_allowed a w storage rt code pc v op stack ->
  touches op = IndexedWrite addr index ->
  op = shadow_store /\ addr = mkAddress RDX 0 /\ index = R8 /\
  paired_store code pc /\ shadow_write_attempt a w storage v.
Proof.
  intros Layout Metadata [[_ Basic]|[_ [(-> & _)|[(-> & _)|(-> & Pair & Source & root & Target)]]]]
    Mode; try discriminate Mode.
  - rewrite Mode in Basic. contradiction.
  - injection Mode as <- <-.
    destruct (write_lower_input_sound _ _ _ _ Layout Metadata Source) as [Even Input].
    destruct (shadow_destination_zone _ _ _ _ _ Layout Metadata Target) as [Zone Apart].
    do 3 (split; [reflexivity|]). split; [exact Pair|].
    split; [exact Source|]. split; [exact Even|]. split; [exact Input|]. split; [exact Zone|].
    exists root. now split.
Qed.

Lemma shadow_write_result rt h v :
  let p := shadow_destination v in
  let word := get_reg S64 RSI v in
  let out := set_bytes (write_at S64 (bytes v) p word) v in
  (accessible S64 p v = false -> audit_step rt h shadow_store v = None) /\
  (accessible S64 p v = true ->
    audit_step rt h shadow_store v = Some (Continue None,out) /\
    read_at S64 (bytes out) p = word).
Proof.
  intros p word out. cbn [audit_step shadow_store]. fold (shadow_destination v) p word out.
  destruct (accessible S64 p v); split; try discriminate; try reflexivity.
  intro. split; [reflexivity|]. unfold out. rewrite bytes_set_bytes, read_write_at_same.
  apply wrap_small, get_reg_range.
Qed.
