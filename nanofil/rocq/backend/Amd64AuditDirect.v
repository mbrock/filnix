(** A function can compute an address from an array and
    an index. The result may be impossible to express as
    one input word plus a constant. A full bounds check
    still establishes permission for the operand that
    immediately follows it.

    We take the address from the accumulator on this
    visit. Only the [[capability]] must come from an
    argument. We do not save any reusable fact about an
    address that the checker cannot track. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64AuditFindGuard Amd64LoopAttempt Amd64AuditSpans
  Amd64AuditEffect Amd64AuditDecode Amd64AuditAccess Amd64AuditPermit Amd64AuditCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The current address

    A full check authorizes a range starting at the current
    address. The instruction can use a smaller part of that
    range. Its alignment and direction must also agree. *)

Definition contains_operand g addr width need al :=
  let d := address_displacement addr in
  match test_side g with
  | Some _ => false
  | None =>
      gpr_eqb (address_base addr) RAX && (0 <=? d) && (d + width <=? test_size g) &&
      (0 <? width) && (0 <? al) && (test_align g mod al =? 0) &&
      (d mod al =? 0) && rights_allow (test_need g) need
  end.

Lemma computed_payload a w v root g addr width need al :
  well_placed a w -> intact a w v -> In root (root_registers a) ->
  get_reg S64 RCX v = root_word w root ->
  supported_check (test_size g) (test_align g) ->
  native_policy v (test_side g) (test_size g) (test_need g) (test_align g) ->
  contains_operand g addr width need al = true ->
  admitted_payload a w (effective_address addr v) width need al.
Proof.
  intros Layout Safe Root Lower Supported Policy Match.
  destruct g as [side n r alignment], addr as [base d], side as [side|]; [discriminate|].
  cbn [contains_operand test_size test_side test_need test_align address_displacement address_base] in Match.
  rewrite !andb_true_iff, gpr_eqb_eq, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Match.
  destruct Match as (((((((-> & Begin) & End) & Size) & Positive) & Align) & Delta) & Rights).
  pose proof (headers_at_operand _ _ _ _ _ _ (intact_headers _ _ _ Layout Safe)
    (entry_roots _ _ Layout _ Root) eq_refl eq_refl Lower) as Input.
  destruct Supported as [[Width _] _].
  pose proof (proj1 (native_permission _ _ _ _ _ _ _ Width Lower Input) Policy) as Pass.
  apply (root_payload _ _ root _ _ _ _ Layout Root).
  apply (cap_access_covered _ _ (get_reg S64 RAX v) 0 n r alignment d
    _ _ _ (addresses_fit _ _ Layout)); try assumption.
  - rewrite Z.sub_0_r. replace (raw_address (get_reg S64 RAX v) 0)
      with (get_reg S64 RAX v); [exact Pass|].
    unfold raw_address. rewrite Z.add_0_r. symmetry. apply Z.mod_small. apply get_reg_range.
  - now rewrite Z.sub_0_r.
Qed.

Definition direct_check a code pc cx k op :=
  match touches op, known_reg (words k) RCX with
  | Operand addr width need, Some (Origin root d) =>
      if (d =? 0) && supplied a root then
        match find_guard code pc cx with
        | Some g => contains_operand g addr width need (alignment_of op)
        | None => false
        end
      else false
  | _, _ => false
  end.

Lemma direct_from_evidence a w code pc v cx k op :
  well_placed a w ->
  guard_evidence code pc v ->
  holds_all a w k v ->
  convention k op = true -> direct_check a code pc cx k op = true ->
  permitted a w v op None.
Proof.
  intros Layout Seen Known Convention Test.
  split; [exact (convention_sound _ _ _ _ _ Layout Known Convention)|].
  unfold direct_check in Test.
  destruct (touches op) as [|addr width need| | |]; try discriminate.
  destruct (known_reg (words k) RCX) as [[root d]|] eqn:Lower; [|discriminate].
  destruct ((d =? 0) && supplied a root) eqn:Root; [|discriminate].
  rewrite andb_true_iff, Z.eqb_eq, supplied_spec in Root. destruct Root as [-> Root].
  destruct (find_guard _ _ _) as [g|] eqn:Found; [|discriminate].
  pose proof (find_guard_sound _ _ _ _ Found) as Checked.
  pose proof (computed_payload _ _ _ _ _ _ _ _ _ Layout (proj1 Known) Root
    (root_in_register _ _ _ _ _ Known Lower)
    (proj1 (proj1 (guard_before_spec _ _ _ _) Checked))
    (proj2 Seen _ _ Checked) Test) as Grant.
  split; [exact (payload_allowed _ _ _ _ _ _ Grant)|].
  split; [intros; exact Grant|]. intros. exact (payload_apart _ _ _ _ _ _ Layout Grant).
Qed.

Lemma direct_permission a w rt hs entry code n pc v cx k op s :
  well_placed a w ->
  arrives rt hs entry code s n pc v ->
  holds_all a w k v ->
  convention k op = true -> direct_check a code pc cx k op = true ->
  permitted a w v op None.
Proof.
  intros Layout Seen. exact (direct_from_evidence a w code pc v cx k op
    Layout (arrival_evidence _ _ _ _ _ _ _ _ Seen)).
Qed.

(** ## Retrying an untracked access

    We first try the ordinary rules for a stack, thread,
    header or object access. If they fail, a full check
    immediately before this instruction can justify the
    access without tracing its address back to the caller. *)

Definition immediate_permission a code pc cx k op :=
  convention k op && direct_check a code pc cx k op.

Definition check_permission a code pc cx k op :=
  match permission a k op with
  | Some stack => Some stack
  | None => if immediate_permission a code pc cx k op then Some None else None
  end.

Theorem check_from_evidence a w code pc v cx k op stack :
  well_placed a w ->
  guard_evidence code pc v ->
  holds_all a w k v ->
  check_permission a code pc cx k op = Some stack ->
  permitted a w v op stack.
Proof.
  intros Layout Seen Known Check.
  unfold check_permission in Check. destruct (permission a k op) as [old|] eqn:Basic.
  - injection Check as <-. exact (permission_sound _ _ _ _ _ _ Layout Known Basic).
  - destruct (immediate_permission _ _ _ _ _ _) eqn:Test; [|discriminate].
    injection Check as <-. apply andb_true_iff in Test as [Convention Test].
    exact (direct_from_evidence _ _ _ _ _ _ _ _ Layout Seen Known Convention Test).
Qed.

Theorem check_permission_sound a w rt hs entry code n pc v cx k op stack s :
  well_placed a w ->
  arrives rt hs entry code s n pc v ->
  holds_all a w k v ->
  check_permission a code pc cx k op = Some stack ->
  permitted a w v op stack.
Proof.
  intros Layout Seen. exact (check_from_evidence a w code pc v cx k op stack
    Layout (arrival_evidence _ _ _ _ _ _ _ _ Seen)).
Qed.
