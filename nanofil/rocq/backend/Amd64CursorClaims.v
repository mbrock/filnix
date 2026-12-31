(** We turn each accepted rule into an ordinary range
    claim about the caller's entry words. The proof uses
    the earlier successful checks as premises. A rule is
    never an independent source of permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditAccess Amd64Location
  Amd64LocationChoice Amd64CursorPermission Amd64CursorLocation Amd64CursorRules
  Amd64CursorSuggest.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The object behind an input

    The local cursor proof looks at just the object
    named by the pointer. The caller's placement gives
    us the required address bound for any such object. *)

Lemma regions_fit m c :
  objects_fit (m_regions m) -> objects_fit (cursor_regions m c).
Proof.
  intro Fit. destruct c as [|base|base| | | | ]; try solve [intros ? ?; discriminate].
  all: destruct (object_region base (m_regions m)) as [reg|] eqn:Here;
    [|unfold cursor_regions; rewrite Here; intros b reg; discriminate].
  all: destruct (Fit _ _ Here) as [Low High];
    eapply cursor_fits; [now auto|exact Here|exact Low|exact High].
Qed.

Theorem rule_claim a w v f pl rc k r h :
  well_placed a w -> holds_all a w k v ->
  rule_ok r -> test_rule f pl rc k r = Some h ->
  claim_holds a w (conclusion h r).
Proof.
  intros Layout Known Rule Test.
  destruct (test_rule_ok _ _ _ _ _ _ Test) as (_ & Claims & Width & Align).
  pose proof (cursor_claims_sound _ _ _ _ _ _ _ Known Claims) as Accepted.
  pose proof (Rule (objects w) (proposed_pointer w h)
    (regions_fit _ _ (addresses_fit _ _ Layout)) Accepted) as Grant.
  apply andb_true_iff in Claims as [First _]. apply knows_spec in First.
  destruct Known as (_ & _ & _ & All). rewrite Forall_forall in All.
  destruct (All _ First) as (Root & Nonzero & _).
  split; [exact Root|]. split; [exact Nonzero|].
  split; [exact Width|]. split; [exact Align|].
  rewrite cursor_origin_address. exact Grant.
Qed.

(** ## Combining the conclusions

    The incoming facts name the addresses and capabilities
    used in every premise. We do not change any register
    or slot origin when we extend the list of claims. *)

Lemma supplement_words f pl rc rules pc k :
  words (supplement f pl rc rules pc k) = words k.
Proof.
  induction rules as [|r more IH]; [reflexivity|]. cbn [supplement].
  destruct (try_rule _ _ _ _ _ _); [|exact IH]. unfold add_claim.
  destruct (knows _ _); exact IH.
Qed.

Theorem supplement_sound a w v f pl rc rules pc k :
  well_placed a w -> holds_all a w k v ->
  Forall rule_ok rules ->
  holds_all a w (supplement f pl rc rules pc k) v.
Proof.
  intros Layout Known Rules. induction Rules as [|r more Rule Rest IH]; [exact Known|].
  cbn [supplement]. unfold try_rule.
  destruct (Nat.eqb (rule_pc r) pc); [|exact IH].
  destruct (test_rule _ _ _ _ _) as [h|] eqn:Test; [|exact IH].
  apply add_claim_sound; [exact IH|].
  exact (rule_claim _ _ _ _ _ _ _ _ _ Layout Known Rule Test).
Qed.

Corollary cursor_claims_at a w v sy md f pl rc pc k :
  well_placed a w -> holds_all a w k v ->
  holds_all a w (supplement f pl rc (cursor_rules sy md f pl rc) pc k) v.
Proof.
  intros Layout Known.
  exact (supplement_sound _ _ _ _ _ _ _ _ _ Layout Known (cursor_rules_ok _ _ _ _ _)).
Qed.
