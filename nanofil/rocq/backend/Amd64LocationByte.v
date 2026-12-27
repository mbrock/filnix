(** We follow the pointer across both blocks of the
    byte load family. The constant changes the length
    of the store sequence. The allocator keeps the
    pointer address in the same register in both cases.

    We check the address and [[lower]] word before the
    first guard, at the store and again at the reused
    load. At the load we also follow the temporary for
    the displaced address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Frame Amd64LoopGuard Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64NativeReuseFlight Amd64StaticUsesLines
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditSpans
  Amd64AuditLines Amd64AuditCheck Amd64AuditABIRun Amd64AuditInterface Amd64AuditOperand
  Amd64Location Amd64LocationChoice Amd64LocationAgreement Amd64LocationSetup
  Amd64LocationCheck Amd64LocationSelected Amd64ByteFamily Amd64ByteCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The hints

    The incoming pointer arrives in the third and fourth
    integer argument registers. The allocator numbers it
    first. It assigns the displaced pointer a second
    register and the same lower slot. *)

Definition original_hint :=
  LocationHint (TAtom "p") 0 (TAtom "p") 0 (PointerClaim (PmReg HR10) 32 RDX 0 RCX).

Definition displaced_hint d :=
  LocationHint (TAtom "a") 2 (TAtom "p") 0 (PointerClaim (PmReg HR11) 32 RDX d RCX).

Definition byte_store_pc form :=
  match form with ShortStore _ => 27%nat | WideStore _ => 28%nat end.

Definition byte_reuse_pc form :=
  match form with ShortStore _ => 30%nat | WideStore _ => 31%nat end.

Definition byte_sites form d : location_sites :=
  [(14%nat,[original_hint]); (16%nat,[original_hint]); (byte_store_pc form,[original_hint]);
   (byte_reuse_pc form,[original_hint;displaced_hint d]);
   (S (byte_reuse_pc form),[original_hint;displaced_hint d])].

Definition byte_guard_setup rc :=
  pointer_reuse_setup (ReuseAllocated rc) (Tmp (TAtom "p")) 0.

Definition byte_reuse_setup rc d :=
  reuse_setup (ReuseAllocated rc) (Tmp (TAtom "p")) d.

Definition site_layout code rc form d :=
  (Nat.eqb (List.length (byte_guard_setup rc)) 2 &&
   instructions_at code 14 (byte_guard_setup rc)) &&
  (Nat.eqb (List.length (byte_reuse_setup rc d)) 1 &&
   instructions_at code (byte_reuse_pc form) (byte_reuse_setup rc d)).

Definition byte_claims n form d :=
  selected_claims (byte_sy n d) (byte_function n d) (byte_certificate form d)
    (byte_sites form d) (fun rc => site_layout (byte_template form d) rc form d).

Lemma byte_hints n form d :
  0 <= d < 8 -> byte_claims n form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

(** ## The register map for the whole family

    Lowering selects the frame and the physical
    registers. We retain that context in the result.
    The same checked table supplies the facts at the
    guard, the store and the byte load. *)

Record byte_allocation n d pl rc : Prop := {
  family_plan : lower_function (byte_sy n d) (byte_function n d) = Some pl;
  family_emission : function_code_allocated (byte_sy n d) (byte_function n d) pl =
    Some (byte_template (choose_store n) d);
  family_context : allocated_context (byte_sy n d) (byte_function n d) pl = Some rc;
  family_bounds : bounds (from_plan pl (rc_cx rc)) = byte_bounds;
  family_entry : symbol (from_plan pl (rc_cx rc)) = byte_entry;
  family_guard_length : List.length (byte_guard_setup rc) = 2%nat;
  family_guard : placed_at (byte_template (choose_store n) d) 14 (byte_guard_setup rc);
  family_reuse_length : List.length (byte_reuse_setup rc d) = 1%nat;
  family_reuse : placed_at (byte_template (choose_store n) d)
    (byte_reuse_pc (choose_store n)) (byte_reuse_setup rc d);
  family_verified : verified_sites (byte_function n d) pl rc
    (byte_template (choose_store n) d) (byte_sites (choose_store n) d)
}.

Theorem byte_locations n d :
  0 <= d < 8 -> exists pl rc, byte_allocation n d pl rc.
Proof.
  intro Range.
  destruct (selected_claims_sound (byte_sy n d) (byte_function n d)
    (byte_template (choose_store n) d) (byte_certificate (choose_store n) d)
    (byte_sites (choose_store n) d)
    (fun rc => site_layout (byte_template (choose_store n) d) rc (choose_store n) d)
    byte_bounds byte_entry byte_context eq_refl (byte_emission n d Range)
    (byte_caller n d Range) (byte_hints n (choose_store n) d Range)
    (byte_checked _ _ (store_fits n) Range))
    as (pl & rc & Lower & Emit & Context & Bounds & Entry & Steps & Verified).
  unfold site_layout in Steps.
  rewrite !andb_true_iff, !Nat.eqb_eq, !instructions_at_spec in Steps.
  destruct Steps as [[First Guard] [Length Reuse]].
  exists pl,rc. now constructor.
Qed.

(** ## Values before each instruction

    We state the result using ordinary AMD64 registers
    and stack bytes. Each equality holds before the
    instruction executes, even if a missing byte will
    prevent the next transition. *)

Lemma byte_measurement n d pl rc pc hints h w rt hs :
  byte_allocation n d pl rc ->
  In (pc,hints) (byte_sites (choose_store n) d) ->
  In h hints ->
  well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  measured_at rt hs byte_entry (byte_template (choose_store n) d) pc
    (byte_function n d) pl rc byte_bounds w h.
Proof.
  intros Pick Site Member Layout Poll.
  pose proof (verified_measurement _ _ _ _ _ _ _ _ (family_verified _ _ _ _ Pick)
    Site Member w rt hs) as Measured.
  rewrite (family_bounds _ _ _ _ Pick), (family_entry _ _ _ _ Pick) in Measured.
  exact (Measured Layout Poll).
Qed.

Definition original_words w v :=
  get_reg S64 RBP v = sp w - 8 /\
  get_reg S64 R10 v = get_reg S64 RDX (initial w) /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 32) = get_reg S64 RCX (initial w).

Local Lemma original_present form d pc hints :
  In (pc,hints) (byte_sites form d) -> In original_hint hints.
Proof.
  intros [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as _ <-; now left.
Qed.

Theorem byte_original n d w rt hs tick pc v :
  0 <= d < 8 ->
  In pc (map fst (byte_sites (choose_store n) d)) ->
  well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick pc v ->
  original_words w v.
Proof.
  intros Range Position Layout Poll Seen.
  destruct (byte_locations n d Range) as (pl & rc & Pick).
  apply in_map_iff in Position as ([i hints] & <- & Site).
  destruct (byte_measurement _ _ _ _ _ _ _ _ _ _ Pick Site
    (original_present _ _ _ _ Site) Layout Poll _ _ Seen) as (_ & _ & Actual & _).
  split; [exact (location_base _ _ _ _ Actual)|].
  split; [|exact (location_lower _ _ _ _ Actual)].
  exact (eq_trans (location_address _ _ _ _ Actual) (input_word w RDX)).
Qed.

Theorem byte_guard_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick 16 v ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w) /\
  original_words w v.
Proof.
  intros Range Layout Poll Seen.
  destruct (byte_locations n d Range) as (pl & rc & Pick).
  pose proof (byte_measurement n d pl rc 14 [original_hint] original_hint w rt hs
    Pick (or_introl eq_refl) (or_introl eq_refl) Layout Poll) as Measured.
  pose proof (measured_pair _ _ _ _ _ _ _ _ _ _ _ 0 tick v Layout Measured
    (family_guard _ _ _ _ Pick)) as Pair.
  cbn [hint_name original_hint] in Pair. fold (byte_guard_setup rc) in Pair.
  rewrite (family_guard_length _ _ _ _ Pick) in Pair.
  destruct (Pair Seen) as (Address & Lower & _).
  split.
  - rewrite Address. change (raw_address (word_of (initial w) (Origin RDX 0)) 0 =
      get_reg S64 RDX (initial w)).
    rewrite input_word. unfold raw_address. rewrite Z.add_0_r.
    apply Z.mod_small. apply get_reg_range.
  - split; [exact Lower|]. refine (byte_original _ _ _ _ _ _ _ _ Range _ Layout Poll Seen).
    right. now left.
Qed.

Theorem byte_load_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed byte_bounds w -> poll_contract byte_bounds w rt ->
  arrives rt hs byte_entry (byte_template (choose_store n) d) (initial w) tick
    (S (byte_reuse_pc (choose_store n))) v ->
  get_reg S64 RAX v = raw_address (get_reg S64 RDX (initial w)) d /\
  get_reg S64 R11 v = raw_address (get_reg S64 RDX (initial w)) d /\
  original_words w v.
Proof.
  intros Range Layout Poll Seen.
  destruct (byte_locations n d Range) as (pl & rc & Pick).
  set (pc := byte_reuse_pc (choose_store n)).
  set (hints := [original_hint;displaced_hint d]).
  assert (Start : In (pc,hints) (byte_sites (choose_store n) d)).
  { right. right. right. now left. }
  assert (End : In (S pc,hints) (byte_sites (choose_store n) d)).
  { right. right. right. right. now left. }
  pose proof (byte_measurement n d pl rc pc hints original_hint w rt hs
    Pick Start (or_introl eq_refl) Layout Poll) as Measured.
  pose proof (measured_reuse _ _ _ _ _ _ _ _ _ _ _ d tick v Layout Measured
    (family_reuse _ _ _ _ Pick)) as Load.
  cbn [hint_name original_hint] in Load. fold (byte_reuse_setup rc d) in Load.
  rewrite (family_reuse_length _ _ _ _ Pick), Nat.add_1_r in Load.
  destruct (Load Seen) as [Address _].
  split.
  - rewrite Address. f_equal. exact (input_word w RDX).
  - destruct (byte_measurement n d pl rc (S pc) hints (displaced_hint d) w rt hs
      Pick End (or_intror (or_introl eq_refl)) Layout Poll _ _ Seen) as (_ & _ & Actual & _).
    split; [exact (location_address _ _ _ _ Actual)|].
    refine (byte_original _ _ _ _ _ _ _ _ Range _ Layout Poll Seen).
    exact (in_map fst _ _ End).
Qed.
