(** We follow both halves of a pointer through the
    larger frame. The first block reloads the pair from
    the stack. The second keeps the displaced address
    in a slot of its own.

    The byte offset can change the number of instructions
    between the reload and the access. We check the
    actual reload sequence for each offset. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Frame Amd64LoopGuard Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64NativeReuseFlight Amd64StaticUsesLines
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditSpans
  Amd64AuditLines Amd64AuditCheck Amd64AuditABIRun Amd64AuditInterface Amd64AuditOperand
  Amd64Location Amd64LocationChoice Amd64LocationAgreement Amd64LocationSetup
  Amd64LocationCheck Amd64LocationSelected Amd64ByteFamily Amd64ByteCertificate
  Amd64LocationByte Amd64LocationSpills Amd64PressureFamily Amd64PressureCertificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The sites

    The two blocks share the lower slot. The displaced
    address shares the input slot only as a source
    for the reload, even when the offset is zero. *)

Definition spilled_delta d :=
  LocationHint (TAtom "h") 9 (TAtom "p") 0 (PointerClaim (PmSlot 24) 96 RDX d RCX).

Definition spilled_store_pc form :=
  match form with ShortStore _ => 40%nat | WideStore _ => 41%nat end.

Definition spilled_setup_pc form :=
  match form with ShortStore _ => 45%nat | WideStore _ => 46%nat end.

Definition spilled_steps d := if d =? 0 then 1%nat else 2%nat.

Definition spilled_load_pc form d := (spilled_setup_pc form + spilled_steps d)%nat.

Definition spilled_sites form d : location_sites :=
  [(27%nat,[pressure_hint]); (29%nat,[pressure_hint]); (spilled_store_pc form,[pressure_hint]);
   (spilled_setup_pc form,[pressure_hint;spilled_delta d]);
   (spilled_load_pc form d,[pressure_hint;spilled_delta d])].

Definition spilled_layout code rc form d :=
  (Nat.eqb (List.length (byte_guard_setup rc)) 2 &&
   instructions_at code 27 (byte_guard_setup rc)) &&
  (Nat.eqb (List.length (byte_reuse_setup rc d)) (spilled_steps d) &&
   instructions_at code (spilled_setup_pc form) (byte_reuse_setup rc d)).

Definition spilled_claims n form d :=
  selected_claims (spilled_sy n d) (spilled_function n d) (spilled_certificate form d)
    (spilled_sites form d) (fun rc => spilled_layout (spilled_template form d) rc form d).

Lemma spilled_hints n form d :
  0 <= d < 8 -> spilled_claims n form d = true.
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

(** ## The compiler's choices

    We recover the plan and the allocation used for
    emission. We can then use the same pair of proofs
    for the guard and for the second reload. *)

Theorem spilled_locations n d :
  0 <= d < 8 ->
  exists pl rc,
    lower_function (spilled_sy n d) (spilled_function n d) = Some pl /\
    function_code_allocated (spilled_sy n d) (spilled_function n d) pl = Some (spilled_code n d) /\
    allocated_context (spilled_sy n d) (spilled_function n d) pl = Some rc /\
    List.length (byte_guard_setup rc) = 2%nat /\
    placed_at (spilled_code n d) 27 (byte_guard_setup rc) /\
    List.length (byte_reuse_setup rc d) = spilled_steps d /\
    placed_at (spilled_code n d) (spilled_setup_pc (choose_store n)) (byte_reuse_setup rc d) /\
    forall pc hints h, In (pc,hints) (spilled_sites (choose_store n) d) ->
      In h hints -> forall w rt hs, well_placed pressure_bounds w ->
      poll_contract pressure_bounds w rt ->
      measured_at rt hs byte_entry (spilled_code n d) pc
        (spilled_function n d) pl rc pressure_bounds w h.
Proof.
  intro Range.
  destruct (selected_claims_sound (spilled_sy n d) (spilled_function n d)
    (spilled_code n d) (spilled_certificate (choose_store n) d)
    (spilled_sites (choose_store n) d)
    (fun rc => spilled_layout (spilled_code n d) rc (choose_store n) d)
    pressure_bounds byte_entry byte_context eq_refl (spilled_emission n d Range)
    (spilled_caller n d Range) (spilled_hints n (choose_store n) d Range)
    (spilled_checked _ _ (store_fits n) Range))
    as (pl & rc & Lower & Emit & Context & Bounds & Entry & Steps & Verified).
  unfold spilled_layout in Steps.
  rewrite !andb_true_iff, !Nat.eqb_eq, !instructions_at_spec in Steps.
  destruct Steps as [[First Guard] [Length Reuse]].
  exists pl,rc. split; [exact Lower|]. split; [exact Emit|]. split; [exact Context|].
  split; [exact First|]. split; [exact Guard|]. split; [exact Length|]. split; [exact Reuse|].
  intros pc hints h Site Member w rt hs Layout Poll.
  pose proof (verified_measurement _ _ _ _ _ _ _ _ Verified Site Member w rt hs) as Measured.
  rewrite Bounds, Entry in Measured. exact (Measured Layout Poll).
Qed.

Theorem spilled_original n d w rt hs tick pc v :
  0 <= d < 8 ->
  In pc (map fst (spilled_sites (choose_store n) d)) ->
  well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick pc v ->
  pressure_original w v.
Proof.
  intros Range Position Layout Poll Seen.
  destruct (spilled_locations n d Range) as (pl & rc & _ & _ & _ & _ & _ & _ & _ & Measure).
  apply in_map_iff in Position as ([i hints] & <- & Site).
  assert (Member : In pressure_hint hints).
  { destruct Site as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as _ <-; now left. }
  destruct (Measure _ _ _ Site Member w rt hs Layout Poll _ _ Seen) as (_ & _ & Actual & _).
  split; [exact (location_base _ _ _ _ Actual)|].
  split; [|exact (location_lower _ _ _ _ Actual)].
  exact (eq_trans (location_address _ _ _ _ Actual) (input_word w RDX)).
Qed.

(** ## Values at each reload

    We state the results in terms of actual registers
    and stack bytes. The arithmetic for a displaced
    pointer wraps at the machine word size. *)

Theorem spilled_guard_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick 29 v ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w) /\
  pressure_original w v.
Proof.
  intros Range Layout Poll Seen.
  destruct (spilled_locations n d Range) as (pl & rc & _ & _ & _ & Len & Guard & _ & _ & Measure).
  pose proof (Measure 27%nat [pressure_hint] pressure_hint
    (or_introl eq_refl) (or_introl eq_refl) w rt hs Layout Poll) as Measured.
  pose proof (measured_pair _ _ _ _ _ _ _ _ _ _ _ 0 tick v Layout Measured Guard) as Pair.
  cbn [hint_name pressure_hint] in Pair. fold (byte_guard_setup rc) in Pair.
  rewrite Len in Pair. destruct (Pair Seen) as (Address & Lower & _).
  split.
  - rewrite Address. change (raw_address (word_of (initial w) (Origin RDX 0)) 0 =
      get_reg S64 RDX (initial w)).
    rewrite input_word. unfold raw_address. rewrite Z.add_0_r.
    apply Z.mod_small. apply get_reg_range.
  - split; [exact Lower|]. refine (spilled_original _ _ _ _ _ _ _ _ Range _ Layout Poll Seen).
    right. now left.
Qed.

Theorem spilled_load_inputs n d w rt hs tick v :
  0 <= d < 8 -> well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry (spilled_code n d) (initial w) tick
    (spilled_load_pc (choose_store n) d) v ->
  get_reg S64 RAX v = raw_address (get_reg S64 RDX (initial w)) d /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 24) = raw_address (get_reg S64 RDX (initial w)) d /\
  pressure_original w v.
Proof.
  intros Range Layout Poll Seen.
  destruct (spilled_locations n d Range) as (pl & rc & _ & _ & _ & _ & _ & Len & Reuse & Measure).
  set (pc := spilled_setup_pc (choose_store n)).
  set (hints := [pressure_hint;spilled_delta d]).
  assert (Start : In (pc,hints) (spilled_sites (choose_store n) d)).
  { right. right. right. now left. }
  assert (End : In (spilled_load_pc (choose_store n) d,hints) (spilled_sites (choose_store n) d)).
  { do 4 right. now left. }
  pose proof (Measure pc hints pressure_hint Start
    (or_introl eq_refl) w rt hs Layout Poll) as Measured.
  pose proof (measured_reuse _ _ _ _ _ _ _ _ _ _ _ d tick v Layout Measured Reuse) as Load.
  cbn [hint_name pressure_hint] in Load. fold (byte_reuse_setup rc d) in Load.
  rewrite Len in Load. destruct (Load Seen) as [Address _].
  split.
  - rewrite Address. f_equal. exact (input_word w RDX).
  - destruct (Measure _ _ (spilled_delta d) End (or_intror (or_introl eq_refl))
      w rt hs Layout Poll _ _ Seen) as (_ & _ & Actual & _).
    split; [exact (location_address _ _ _ _ Actual)|].
    refine (spilled_original _ _ _ _ _ _ _ _ Range _ Layout Poll Seen).
    exact (in_map fst _ _ End).
Qed.
