(** We ask about one instruction of a checked procedure.
    The procedure theorem classifies every attempt.
    A table entry can also tell us exactly which word
    an array read, a [[box]] read or a primary pointer
    read will address. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Procedure
  Amd64LoopAttempt Amd64AuditLines
  Amd64PointerReadAttemptState Amd64AuditWorld Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditABI Amd64AuditShadowSpan Amd64AuditShadowLayout
  Amd64AuditShadowMatch Amd64AuditShadowAttempt Amd64AuditShadowSelect
  Amd64AuditShadowRun Amd64AuditShadowABI.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Looking up a permission

    We infer the same table as the procedure checker
    and validate all of its rows. At the requested line
    we also require a span for a pointer-sized read
    with the very same [[lower]] word. *)

Definition shadow_rows rounds a code entry cx :=
  infer_table rounds code entry starts weaker (with_saves (shadow_transfer a code cx)) common.

Definition checked_shadow_row rounds a code entry cx pc :=
  let table := shadow_rows rounds a code entry cx in
  if shadow_abi_table a code entry cx table then
    match nth_error table pc with
    | Some (Some k) => shadow_ready k
    | _ => false
    end
  else false.

Lemma checked_shadow_arrival rounds a w storage code entry cx pc rt hs n v :
  checked_shadow_row rounds a code entry cx pc = true ->
  well_placed a w -> shadow_layout a w storage ->
  poll_contract a w rt -> shadow_poll w storage rt ->
  arrives rt hs entry code (initial w) n pc v ->
  exists k, shadow_holds a w storage k v /\ shadow_ready k = true.
Proof.
  unfold checked_shadow_row. cbv zeta.
  destruct (shadow_abi_table _ _ _ _ _) eqn:Checked; [|discriminate].
  intros Ready Layout Metadata Contract Poll Seen.
  pose proof (with_saves_invariant _ _ _ _ _ _ _ (shadow_intact w storage) Layout
    (shadow_edge a w storage rt hs entry code cx Layout Metadata Contract Poll)) as Edges.
  destruct (control_sound rt hs entry code (initial w) starts weaker
    (with_saves (shadow_transfer a code cx)) _ (shadow_holds a w storage) Checked
    (shadow_starts _ _ _) (shadow_weaker _ _ _) Edges n pc v Seen)
    as (pre & Slot & Known & Line).
  rewrite Slot in Ready. now exists pre.
Qed.

Definition metadata_call a code entry pc part :=
  nth_error code pc = Some (read_instruction part) /\
  forall w storage rt hs,
    well_placed a w -> shadow_layout a w storage ->
    poll_contract a w rt -> shadow_poll w storage rt ->
    forall n v, arrives rt hs entry code (initial w) n pc v ->
      metadata_attempt rt (hs n pc) a w storage part (read_instruction part) v.

Theorem checked_metadata_call rounds a code entry cx pc part :
  checked_shadow_row rounds a code entry cx pc = true ->
  metadata_matches code pc part = true ->
  metadata_call a code entry pc part.
Proof.
  intros Checked Match. pose proof (metadata_match_line _ _ _ Match) as At.
  split; [exact At|]. intros w storage rt hs Layout Metadata Contract Poll n v Seen.
  destruct (checked_shadow_arrival _ _ _ _ _ _ _ _ _ _ _ _ Checked
              Layout Metadata Contract Poll Seen) as (k & (Known & Stable) & Ready).
  exact (metadata_match_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
           Layout Metadata Known Stable Ready Match Seen At).
Qed.

(** ## The primary word

    The lookup ends by reading the pointer's address
    into [%rax]. That word can contain any bits. We
    recover permission for its source before checking
    whether the machine can complete the instruction. *)

Local Open Scope Z_scope.

Definition primary_attempt rt h a w v :=
  let p := get_reg S64 RAX v in
  let base := get_reg S64 RCX v in
  (exists root obj, base = root_word w root /\ pointer_grant a w root p /\
    object_region (root_id w root) (m_regions (objects w)) = Some obj /\
    base <= p /\ p+8 <= r_end obj /\ p mod 8 = 0) /\
  procedure_step rt h (read_instruction AddressPart) v =
    if accessible S64 p v then
      Some (Continue None, set_reg S64 RAX (read_at S64 (bytes v) p) v)
    else None.

Lemma primary_step rt h a w k v :
  well_placed a w -> holds_all a w k v -> shadow_ready k = true ->
  primary_attempt rt h a w v.
Proof.
  intros Layout Known Ready.
  destruct (matched_span _ _ _ _ Layout Known Ready) as (root & Base & Grant).
  destruct (pointer_region _ _ _ _ Layout Grant) as (obj & Region & Begin & End & Align).
  split; [|exact (read_instruction_step rt h AddressPart v)].
  exists root,obj. split; [exact Base|]. split; [exact Grant|].
  rewrite Base. exact (conj Region (conj Begin (conj End Align))).
Qed.

Definition primary_call a code entry pc :=
  nth_error code pc = Some (read_instruction AddressPart) /\
  forall w storage rt hs,
    well_placed a w -> shadow_layout a w storage ->
    poll_contract a w rt -> shadow_poll w storage rt ->
    forall n v, arrives rt hs entry code (initial w) n pc v ->
      primary_attempt rt (hs n pc) a w v.

Theorem checked_primary_call rounds a code entry cx pc :
  checked_shadow_row rounds a code entry cx pc = true ->
  nth_error code pc = Some (read_instruction AddressPart) ->
  primary_call a code entry pc.
Proof.
  intros Checked At. split; [exact At|].
  intros w storage rt hs Layout Metadata Contract Poll n v Seen.
  destruct (checked_shadow_arrival _ _ _ _ _ _ _ _ _ _ _ _ Checked
              Layout Metadata Contract Poll Seen) as (k & (Known & _) & Ready).
  exact (primary_step _ _ _ _ _ _ Layout Known Ready).
Qed.
