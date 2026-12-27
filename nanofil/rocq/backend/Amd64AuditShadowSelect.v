(** We select the shadow reads of an ordinary pointer
    load before consulting the usual operand rules.
    An indexed move needs a preceding lookup. A read
    from [%rsi] may address either a [[box]] or a field
    of the runtime thread.

    The selector checks the current line first. Only
    two instructions can require a look back through
    the procedure. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64LoopAttempt
  Amd64PointerReadAttemptState Amd64AuditLines Amd64AuditWorld Amd64AuditClaims
  Amd64AuditShadowSpan Amd64AuditShadowLayout Amd64AuditShadowAttempt
  Amd64AuditShadowMatch.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Finding the metadata read

    The destination and addressing mode distinguish
    the array read from the box read. We check the
    prefix that belongs to the instruction we find. *)

Definition shadow_kind l :=
  if line_dec l (read_instruction ArrayPart) then Some ArrayPart
  else if line_dec l (read_instruction BoxPart) then Some BoxPart
  else None.

Definition shadow_selector code pc :=
  match nth_error code pc with
  | Some l =>
      match shadow_kind l with
      | Some part => if metadata_matches code pc part then Some part else None
      | None => None
      end
  | None => None
  end.

Theorem shadow_selector_spec code pc part :
  shadow_selector code pc = Some part <-> metadata_matches code pc part = true.
Proof.
  unfold shadow_selector. split.
  - destruct (nth_error code pc) as [l|]; [|discriminate].
    destruct (shadow_kind l) as [p|]; [|discriminate].
    destruct (metadata_matches code pc p) eqn:Match; [|discriminate].
    intro Eq. injection Eq as <-. exact Match.
  - intro Match. rewrite (metadata_match_line _ _ _ Match).
    assert (Kind : shadow_kind (read_instruction part) = Some part).
    { destruct (proj1 (metadata_matches_spec _ _ _ Match)) as [->| ->]; reflexivity. }
    now rewrite Kind, Match.
Qed.

Definition shadow_only code pc pre :=
  match shadow_selector code pc with
  | Some _ => if shadow_ready pre then Some (after_metadata pre) else None
  | None => None
  end.

Lemma shadow_only_spec code pc pre post :
  shadow_only code pc pre = Some post <->
  (exists part, metadata_matches code pc part = true) /\
  shadow_ready pre = true /\ post = after_metadata pre.
Proof.
  unfold shadow_only. split.
  - destruct (shadow_selector code pc) as [part|] eqn:Select; [|discriminate].
    destruct (shadow_ready pre) eqn:Ready; [|discriminate].
    intro Eq. injection Eq as <-. split; [|now split].
    exists part. now apply shadow_selector_spec.
  - intros ((part & Match) & Ready & ->). apply shadow_selector_spec in Match.
    now rewrite Match, Ready.
Qed.

(** ## Using a successful selection

    We state the result in terms of the instruction
    the machine visits. A transfer on that instruction
    preserves the abstract facts and the contents of
    shadow storage. *)

Definition shadow_holds a w storage pre v :=
  holds_all a w pre v /\ shadow_intact w storage v.

Lemma shadow_only_attempt rt hs entry code s n pc v a w storage pre post l :
  well_placed a w -> shadow_layout a w storage ->
  shadow_holds a w storage pre v -> shadow_only code pc pre = Some post ->
  arrives rt hs entry code s n pc v -> nth_error code pc = Some l ->
  exists part, metadata_attempt rt (hs n pc) a w storage part l v.
Proof.
  intros Layout Metadata (Known & Stable) Test Seen At.
  apply shadow_only_spec in Test as ((part & Match) & Ready & _).
  exists part. exact (metadata_match_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _
                       Layout Metadata Known Stable Ready Match Seen At).
Qed.

Lemma shadow_only_step rt hs entry code s n pc v a w storage pre post l act t :
  well_placed a w -> shadow_layout a w storage ->
  shadow_holds a w storage pre v -> shadow_only code pc pre = Some post ->
  arrives rt hs entry code s n pc v -> nth_error code pc = Some l ->
  procedure_step rt (hs n pc) l v = Some (act,t) ->
  shadow_holds a w storage post t.
Proof.
  intros Layout Metadata Known Test Seen At Step.
  destruct (shadow_only_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Metadata Known Test Seen At)
    as (part & Attempt).
  apply shadow_only_spec in Test as (_ & _ & ->).
  destruct (metadata_step _ _ _ _ _ _ _ _ _ _ _ (proj1 Known) (proj2 Known) Attempt Step)
    as (_ & _ & _ & _ & _ & All).
  exact All.
Qed.
