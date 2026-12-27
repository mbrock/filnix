(** We check the allocation of the byte load under
    register pressure. The caller supplies both words
    in registers, but the body can reload them only
    from their separate frame slots.

    We check the slots both before and after the
    jump. At the second load, we can also recover
    the displaced pointer in a third slot. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditSpans
  Amd64AuditCheck Amd64AuditABIRun Amd64AuditInterface Amd64AuditOperand
  Amd64Location Amd64LocationChoice Amd64LocationAgreement Amd64LocationSetup
  Amd64LocationCheck Amd64LocationPressure Amd64ByteFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The proposed locations

    The later pointer shares the original lower slot.
    Its address is three bytes above the original address,
    so the two addresses need separate storage. *)

Definition pressure_hint :=
  LocationHint (TAtom "p") 0 (TAtom "p") 0 (PointerClaim (PmSlot 16) 96 RDX 0 RCX).

Definition pressure_delta :=
  LocationHint (TAtom "h") 9 (TAtom "p") 0 (PointerClaim (PmSlot 24) 96 RDX 3 RCX).

Definition pressure_sites : location_sites :=
  [(27%nat,[pressure_hint]); (29%nat,[pressure_hint]); (40%nat,[pressure_hint]);
   (45%nat,[pressure_hint;pressure_delta]); (47%nat,[pressure_hint;pressure_delta])].

Example pressure_checked :
  emit_locations 2 pressure_symbols pressure_byte pressure_sites = Some pressure_code.
Proof. vm_compute. reflexivity. Qed.


Definition pressure_bounds := CallBounds 136 [RCX].

Lemma pressure_interface :
  option_map (fun spec => (bounds spec,symbol spec))
    (function_interface pressure_symbols pressure_byte) = Some (pressure_bounds,byte_entry).
Proof. vm_compute. reflexivity. Qed.

Local Lemma split_fields (a b : call_bounds) (x y : string) :
  Some (a,x) = Some (b,y) -> a = b /\ x = y.
Proof. intro Eq. injection Eq as -> ->. now split. Qed.

Theorem pressure_measurement pc hints h w rt hs tick v :
  In (pc,hints) pressure_sites -> In h hints ->
  well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry pressure_code (initial w) tick pc v ->
  locations_hold pressure_bounds w v (hint_words h).
Proof.
  intros Site Member Layout Poll Seen.
  destruct (emit_locations_sound _ _ _ _ _ pressure_checked)
    as (_ & pl & rc & _ & _ & _ & Spec & Verified).
  pose proof pressure_interface as Interface.
  rewrite Spec in Interface. cbn [option_map] in Interface.
  destruct (split_fields _ _ _ _ Interface) as [Bounds Entry].
  pose proof (verified_measurement _ _ _ _ _ _ _ _ Verified Site Member w rt hs) as Measure.
  rewrite Bounds, Entry in Measure.
  destruct (Measure Layout Poll _ _ Seen) as (_ & _ & Actual & _). exact Actual.
Qed.


(** ## Values across the jump

    Every measured site retains the original pointer.
    At the byte load, we can name three distinct stack
    words using the current frame pointer. *)

Definition pressure_original w v :=
  get_reg S64 RBP v = sp w - 8 /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 16) = get_reg S64 RDX (initial w) /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 96) = get_reg S64 RCX (initial w).

Theorem pressure_across w rt hs tick pc v :
  In pc (map fst pressure_sites) ->
  well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry pressure_code (initial w) tick pc v ->
  pressure_original w v.
Proof.
  intros Site Layout Poll Seen.
  apply in_map_iff in Site as ([i hints] & <- & Site).
  assert (Member : In pressure_hint hints).
  { destruct Site as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as _ <-; now left. }
  pose proof (pressure_measurement _ _ _ _ _ _ _ _ Site Member Layout Poll Seen) as Actual.
  split; [exact (location_base _ _ _ _ Actual)|].
  split; [|exact (location_lower _ _ _ _ Actual)].
  exact (eq_trans (location_address _ _ _ _ Actual) (input_word w RDX)).
Qed.

Theorem pressure_at_load w rt hs tick v :
  well_placed pressure_bounds w -> poll_contract pressure_bounds w rt ->
  arrives rt hs byte_entry pressure_code (initial w) tick 47 v ->
  pressure_original w v /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 24) =
    raw_address (read_at S64 (bytes v) (get_reg S64 RBP v - 16)) 3.
Proof.
  intros Layout Poll Seen.
  assert (At : In (47%nat,[pressure_hint;pressure_delta]) pressure_sites).
  { do 4 right. now left. }
  pose proof (pressure_across _ _ _ _ _ _ (in_map fst _ _ At) Layout Poll Seen) as Original.
  pose proof (pressure_measurement _ _ pressure_delta _ _ _ _ _ At
    (or_intror (or_introl eq_refl)) Layout Poll Seen) as Actual.
  split; [exact Original|]. rewrite (proj1 (proj2 Original)).
  exact (location_address _ _ _ _ Actual).
Qed.
