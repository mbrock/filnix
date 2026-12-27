(** We look up the three loads that needed two checked
    ranges. In each case the result specifies the original
    argument and an exact byte displacement. The proof
    accounts for every arrival at that load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditSpans Amd64AuditCheck Amd64Location Amd64LocationChoice
  Amd64LocationAgreement Amd64CursorTransfer Amd64CursorLocation Amd64CursorEvidence
  Amd64CursorVisit Amd64ReusedExamples Amd64CursorHull Amd64CursorBranch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The incoming pointer and the attempted read

    The caller passes the address in [%rdx] and the
    lower word in [%rcx]. The allocator can move a
    derived address to a different register. We combine
    the two offsets to express the read at the input. *)

Definition read32_at a entry code pc d :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick v, arrives rt hs entry code (initial w) tick pc v ->
    let addr := mkAddress RAX 0 in
    let p := effective_address addr v in
    p = raw_address (get_reg S64 RDX (initial w)) d /\
    access_res (objects w) p (authority w RCX) 4 Read 1 = Some ok /\
    exists l, nth_error code pc = Some l /\ cursor_payload a w rt (hs tick pc)
      l v RCX S32 addr Read 1.

Definition read32_evidence pc nm num home lower delta off :=
  let h := LocationHint (TAtom nm) num (TAtom "p") 0
    (PointerClaim (PmReg home) lower RDX delta RCX) in
  CursorEvidence pc h RAX (XLoad (LdNarrow Uw)) off Read S32.

Lemma read32_lookup md f code ordinal k a entry pc nm num home lower delta off :
  valid md = Some true -> In (IFunc f) md ->
  item_code_allocated (module_symbols md) (IFunc f) = Some code ->
  visit_at 3 md f code ordinal k =
    Some (a,entry,read32_evidence pc nm num home lower delta off) ->
  read32_at a entry code pc (delta + off).
Proof.
  intros Valid Fn Built Found w rt hs Layout Poll tick v Seen.
  destruct (visit_at_sound _ _ _ _ _ _ _ _ _ Valid Fn Built Found) as [Visit _].
  destruct (Visit w rt hs Layout Poll tick v Seen) as (Address & [Grant _] & Transfer).
  rewrite <- cursor_origin_address in Address.
  exact (conj Address (conj Grant Transfer)).
Qed.

Definition hull_entry := "pizlonatedFIP1066_hull_load".
Definition bridge_entry := "pizlonatedFIP2529_bridge".

Example hull_address :
  read32_at (CallBounds 72 [RCX]) hull_entry hull_code 44 8.
Proof.
  apply (read32_lookup hull_ir hull_load hull_code 0 5
    _ _ _ "v" 2 HR10 32 12 (-4)).
  - exact (proj1 actual_hull).
  - now left.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** ## The two sides of the branch

    The first successor reads four bytes before the
    second pointer in [%r11]. The other reads four
    bytes after the original address in [%r10]. Both
    use the lower word at offset 48 in the frame. *)

Theorem branch_addresses :
  read32_at (CallBounds 88 [RCX]) bridge_entry bridge_code 46 8 /\
  read32_at (CallBounds 88 [RCX]) bridge_entry bridge_code 55 4.
Proof.
  split.
  - apply (read32_lookup bridge_ir bridge bridge_code 1 1
      _ _ _ "v" 3 HR11 48 12 (-4)); vm_compute; auto.
  - apply (read32_lookup bridge_ir bridge bridge_code 2 1
      _ _ _ "p" 0 HR10 48 0 4); vm_compute; auto.
Qed.
