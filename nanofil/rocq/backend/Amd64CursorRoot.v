(** We combine range checks on pointers derived from
    the same object base. The base can become available
    during the procedure. For example, an allocation
    helper can supply a new [[capability]].

    We use the register names in the current world.
    A caller of this checker must explain how the world
    got each of its roots. The checker reads no argument
    position or calling convention from the register name. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditAccess Amd64Location
  Amd64LocationChoice Amd64CursorPermission Amd64CursorLocation Amd64CursorRules
  Amd64CursorSuggest Amd64CursorClaims.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the lower word

    The incoming row tells us the displacement of the
    address from the object base. The lower word must
    equal the base itself. The row also has to justify
    each span that the [[validator]] used. *)

Definition root_words root r d :=
  PointerClaim (rule_home r) (rule_lower r) root d root.

Definition root_span root d lo hi need al :=
  Span root (Origin root (d + lo)) (hi - lo) need al.

Definition root_ranges k root r d :=
  let fa := rule_fact r in
  knows (claims k) (root_span root d (f_lo fa) (f_hi fa) (f_r fa) (f_al fa)) &&
  forallb (fun '(lo,hi,need) => knows (claims k) (root_span root d lo hi need 1))
    (rule_extra r).

Definition test_root root k r :=
  match address_origin_at (words k) (rule_home r) with
  | Some (Origin src d) =>
      if gpr_eqb src root && location_row k (root_words root r d) &&
         root_ranges k root r d && (0 <? rule_width r) && (0 <? rule_align r)
      then Some d else None
  | None => None
  end.

Lemma tested_root root k r d :
  test_root root k r = Some d ->
  location_row k (root_words root r d) = true /\
  root_ranges k root r d = true /\ 0 < rule_width r /\ 0 < rule_align r.
Proof.
  unfold test_root. destruct (address_origin_at _ _) as [[src off]|]; [|discriminate].
  destruct (_ && _) eqn:Checked; [|discriminate]. intro At. injection At as ->.
  rewrite !andb_true_iff, !Z.ltb_lt in Checked. tauto.
Qed.

Definition root_conclusion root r d :=
  Span root (Origin root (d + rule_offset r))
    (rule_width r) (rule_need r) (rule_align r).

Lemma root_claim_sound a w v k root r d :
  well_placed a w -> holds_all a w k v ->
  rule_ok r -> test_root root k r = Some d ->
  claim_holds a w (root_conclusion root r d).
Proof.
  intros Layout Known Rule Test.
  destruct (tested_root _ _ _ _ Test) as (_ & Ranges & Width & Align).
  (* The range lemma reads only the two words of a hint. *)
  pose (h := LocationHint (rule_name r) 0 (rule_name r) 0 (root_words root r d)).
  change (cursor_claims k h (rule_fact r) (rule_extra r) = true) in Ranges.
  pose proof (cursor_claims_sound _ _ _ _ _ _ _ Known Ranges) as Accepted.
  pose proof (Rule (objects w) (proposed_pointer w h)
    (regions_fit _ _ (addresses_fit _ _ Layout)) Accepted) as Grant.
  apply andb_true_iff in Ranges as [First _]. apply knows_spec in First.
  destruct Known as (_ & _ & _ & All). rewrite Forall_forall in All.
  destruct (All _ First) as (Root & Nonzero & _).
  split; [exact Root|]. split; [exact Nonzero|].
  split; [exact Width|]. split; [exact Align|].
  change (access_res (objects w) (word_of (initial w) (cursor_origin h (rule_offset r)))
    (authority w root) (rule_width r) (rule_need r) (rule_align r) = Some ok).
  rewrite cursor_origin_address. exact Grant.
Qed.

(** ## Adding facts before a step

    All candidates at one line consult the same incoming
    row. A new range can help later instructions only
    through the normal transfer and edge checks. *)

Fixpoint root_supplement root (rules : list span_rule) pc k :=
  match rules with
  | [] => k
  | r :: more =>
      let next := root_supplement root more pc k in
      if Nat.eqb (rule_pc r) pc then
        match test_root root k r with
        | Some d => add_claim next (root_conclusion root r d)
        | None => next
        end
      else next
  end.

Theorem root_supplement_sound a w v root rules pc k :
  well_placed a w -> holds_all a w k v ->
  Forall rule_ok rules ->
  holds_all a w (root_supplement root rules pc k) v.
Proof.
  intros Layout Known Rules. induction Rules as [|r more Rule Rest IH]; [exact Known|].
  cbn [root_supplement]. destruct (Nat.eqb (rule_pc r) pc); [|exact IH].
  destruct (test_root _ _ _) as [d|] eqn:Test; [|exact IH].
  apply add_claim_sound; [exact IH|].
  exact (root_claim_sound _ _ _ _ _ _ _ Layout Known Rule Test).
Qed.

(** Both locations have their measured values at the
    moment the rule applies, before the address setup
    overwrites any scratch registers. *)

Corollary tested_root_locations a w k v root r d :
  well_placed a w -> holds_all a w k v -> test_root root k r = Some d ->
  locations_hold a w v (root_words root r d).
Proof.
  intros Layout Known Test.
  exact (location_row_sound _ _ _ _ _ Layout Known (proj1 (tested_root _ _ _ _ Test))).
Qed.
