(** A live pointer has two words. The allocator can
    leave the address in a register or spill it to a
    stack slot. The frame holds the [[lower]] word even
    when the address stays in a register.

    We check a proposed pair of locations at a program
    counter. The machine may reach that counter along
    any path from the entry label. We read both words
    before it tries the instruction there. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Frame Amd64AllocatedHome
  Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditSpans Amd64AuditControl Amd64AuditCheck
  Amd64AuditRun Amd64AuditABI Amd64AuditABIRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Checking the proposed locations

    The allocator measures offsets down from the frame
    pointer. The audit measures displacements from the
    stack pointer on entry. The saved frame pointer
    accounts for eight bytes between these origins. *)

Record pointer_claim := PointerClaim {
  hint_address : pm_loc;
  hint_lower : Z;
  hint_input : gpr;
  hint_delta : Z;
  hint_root : gpr
}.

Definition slot_delta off := -8 - off.

Definition home_matches a loc src :=
  match loc with
  | PmReg r => has_origin src (known_reg a (home_register r))
  | PmSlot off => (8 <=? off) && has_origin src (known_slot a (slot_delta off))
  | PmCycleTmp => false
  end.

Definition separate_homes loc lower :=
  match loc with
  | PmReg _ => true
  | PmSlot off => (off + 8 <=? lower) || (lower + 8 <=? off)
  | PmCycleTmp => false
  end.

Definition location_row k c :=
  let a := words k in
  has_origin (Origin RSP (-8)) (known_reg a RBP) &&
  separate_homes (hint_address c) (hint_lower c) &&
  home_matches a (hint_address c) (Origin (hint_input c) (hint_delta c)) &&
  home_matches a (PmSlot (hint_lower c)) (Origin (hint_root c) 0).

Definition locations_at table pc c :=
  match nth_error table pc with
  | Some (Some k) => location_row k c
  | _ => false
  end.

(** ## Reading the machine

    An instruction reads the low 64 bits of a register.
    For a spill we use that frame pointer and read eight
    bytes at its actual displacement. We also prove that
    the whole slot lies inside the caller's stack area. *)

Definition location_word v loc :=
  match loc with
  | PmSlot off => read_at S64 (bytes v) (get_reg S64 RBP v - off)
  | _ => read_home v loc
  end.

Definition inside_frame a w v loc :=
  match loc with
  | PmReg _ => True
  | PmSlot off =>
      let base := get_reg S64 RBP v in
      sp w - stack_depth a <= base - off /\ base - off + 8 <= base
  | PmCycleTmp => False
  end.

Definition disjoint_locations loc lower :=
  match loc with
  | PmReg _ => True
  | PmSlot off => off + 8 <= lower \/ lower + 8 <= off
  | PmCycleTmp => False
  end.

Record locations_hold a w v c : Prop := {
  location_base : get_reg S64 RBP v = sp w - 8;
  location_address :
    location_word v (hint_address c) =
      word_of (initial w) (Origin (hint_input c) (hint_delta c));
  location_lower :
    read_at S64 (bytes v) (get_reg S64 RBP v - hint_lower c) = root_word w (hint_root c);
  address_inside : inside_frame a w v (hint_address c);
  lower_inside : inside_frame a w v (PmSlot (hint_lower c));
  location_separate : disjoint_locations (hint_address c) (hint_lower c)
}.

Lemma home_matches_sound a w k v loc src :
  holds_all a w k v -> get_reg S64 RBP v = sp w - 8 ->
  home_matches (words k) loc src = true ->
  location_word v loc = word_of (initial w) src /\ inside_frame a w v loc.
Proof.
  intros (_ & Known & Range & _) Frame Check.
  destruct loc as [r|off|]; [| |discriminate].
  - apply has_origin_eq in Check. split; [|exact I].
    exact (holds_reg _ _ _ Known _ _ Check).
  - apply andb_true_iff in Check as [Above Slot].
    apply Z.leb_le in Above. apply has_origin_eq in Slot.
    pose proof (known_slot_inside _ _ _ _ Range Slot) as Bounds.
    pose proof (known_slot_sound _ _ _ _ _ Known Slot) as Value.
    cbn [location_word inside_frame]. rewrite Frame.
    unfold slot_delta in Value, Bounds. fold (sp w) in Value.
    split; [|lia]. replace (sp w - 8 - off) with (sp w + (-8 - off)) by lia.
    exact Value.
Qed.

Lemma location_row_sound a w k v c :
  well_placed a w -> holds_all a w k v ->
  location_row k c = true -> locations_hold a w v c.
Proof.
  intros Layout Known Row. unfold location_row in Row.
  repeat rewrite andb_true_iff in Row.
  destruct Row as [[[Base Apart] Address] Lower].
  apply has_origin_eq in Base.
  assert (Frame : get_reg S64 RBP v = sp w - 8).
  { rewrite (holds_reg _ _ _ (proj1 (proj2 Known)) _ _ Base).
    change (wrap S64 (sp w + -8) = sp w - 8).
    pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
    rewrite wrap_small by lia. lia. }
  destruct (home_matches_sound _ _ _ _ _ _ Known Frame Address) as [Value Inside].
  destruct (home_matches_sound _ _ _ _ _ _ Known Frame Lower) as [Root Safe].
  rewrite input_word in Root. constructor; try assumption.
  destruct (hint_address c); [exact I| |discriminate].
  apply orb_true_iff in Apart. now rewrite !Z.leb_le in Apart.
Qed.

(** ## Every path to the claimed location

    Either version of the procedure checker supplies the
    same facts about the stack and registers. We also
    accept a table from the compiler if it passes the
    control flow check. *)

Definition location_table a code entry table :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    exists k, nth_error table pc = Some (Some k) /\ holds_all a w k v.

Lemma control_location_table a code entry table transfer :
  check_control code entry starts weaker transfer table = true ->
  (forall w rt hs, well_placed a w -> poll_contract a w rt ->
    transfer_preserves rt hs entry code (initial w) transfer (holds_all a w)) ->
  location_table a code entry table.
Proof.
  intros Checked Edges w rt hs Layout Poll n pc v Seen.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    transfer table (holds_all a w) Checked (starts_sound a w) (weaker_sound a w)
    (Edges w rt hs Layout Poll) n pc v Seen) as (k & Slot & Known & _).
  exists k. exact (conj Slot Known).
Qed.

Lemma checked_location_table a code entry cx table :
  check_table a code entry cx table = true -> location_table a code entry table.
Proof.
  intro Checked. eapply control_location_table; [exact Checked|].
  intros w rt hs. apply edge_safe.
Qed.

Lemma abi_location_table a code entry cx table :
  abi_table a code entry cx table = true -> location_table a code entry table.
Proof.
  intro Checked. eapply control_location_table; [exact Checked|].
  intros w rt hs Layout Poll.
  exact (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe a w rt hs entry code cx Layout Poll)).
Qed.

Theorem locations_at_sound a code entry table pc c :
  location_table a code entry table ->
  locations_at table pc c = true ->
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n v, arrives rt hs entry code (initial w) n pc v ->
    locations_hold a w v c.
Proof.
  intros Rows Claim w rt hs Layout Poll n v Seen.
  destruct (Rows _ _ _ Layout Poll _ _ _ Seen) as (k & Row & Known).
  unfold locations_at in Claim. rewrite Row in Claim.
  exact (location_row_sound _ _ _ _ _ Layout Known Claim).
Qed.
