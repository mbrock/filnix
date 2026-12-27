(** We propose a pointer for each rule at the line that
    starts a reused access. A proposal names an input
    parameter and a displacement. We check the assigned
    locations of both words and every range in the rule
    against the incoming facts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64AllocatedHome Amd64AuditState Amd64AuditClaims Amd64Location
  Amd64LocationChoice Amd64CursorPermission Amd64CursorLocation Amd64CursorRules.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Finding the parameter

    We recover the input register from the current origin
    of the address. We use the position of that register
    in the calling convention to propose a parameter name.
    The input check also compares the adjacent lower word. *)

Definition address_origin_at a home :=
  match home with
  | PmReg r => known_reg a (home_register r)
  | PmSlot off => known_slot a (slot_delta off)
  | PmCycleTmp => None
  end.

Definition parameter_at pl src :=
  let has_address i :=
    match register_word pl i with
    | Some (KTmp _,r) => gpr_eqb src r
    | _ => false
    end in
  match find has_address (seq 0 (List.length (pl_incoming pl))) with
  | None => None
  | Some i =>
      match register_word pl i with
      | Some (KTmp p,_) => Some (p,i)
      | _ => None
      end
  end.

Definition propose_hint f pl k r :=
  let a := words k in
  let '(tm,_,_,_) := location_numbers f in
  match nm_find (rule_name r) tm, address_origin_at a (rule_home r),
        known_slot a (slot_delta (rule_lower r)) with
  | Some num,Some (Origin src delta),Some (Origin root _) =>
      match parameter_at pl src with
      | Some (p,i) =>
          Some (LocationHint (rule_name r) num p i
            (PointerClaim (rule_home r) (rule_lower r) src delta root))
      | None => None
      end
  | _,_,_ => None
  end.

(** ## Checking the proposal

    The location check normally reads a row of a procedure
    table. We use the row just before this step. The final
    control flow check will justify it on every incoming edge. *)

Definition rule_test f pl rc k r h :=
  check_hint f pl rc [Some k] 0 h &&
  cursor_claims k h (rule_fact r) (rule_extra r) &&
  (0 <? rule_width r) && (0 <? rule_align r).

Definition test_rule f pl rc k r :=
  match propose_hint f pl k r with
  | Some h => if rule_test f pl rc k r h then Some h else None
  | None => None
  end.

Definition conclusion h r :=
  Span (hint_root (hint_words h)) (cursor_origin h (rule_offset r))
    (rule_width r) (rule_need r) (rule_align r).

Lemma test_rule_ok f pl rc k r h :
  test_rule f pl rc k r = Some h ->
  check_hint f pl rc [Some k] 0 h = true /\
  cursor_claims k h (rule_fact r) (rule_extra r) = true /\
  0 < rule_width r /\ 0 < rule_align r.
Proof.
  unfold test_rule. destruct (propose_hint _ _ _ _) as [c|]; [|discriminate].
  destruct (rule_test _ _ _ _ _ _) eqn:Test; [|discriminate].
  intro Eq. injection Eq as <-. unfold rule_test in Test.
  rewrite !andb_true_iff, !Z.ltb_lt in Test. tauto.
Qed.

Lemma test_at_position f pl rc table pc k r h :
  nth_error table pc = Some (Some k) ->
  test_rule f pl rc k r = Some h ->
  check_hint f pl rc table pc h = true /\
  claims_at table pc h (rule_fact r) (rule_extra r) = true.
Proof.
  intros At Test.
  destruct (test_rule_ok _ _ _ _ _ _ Test) as (Hint & Claims & _).
  split.
  - unfold check_hint, locations_at in *. now rewrite At.
  - unfold claims_at. now rewrite At.
Qed.

(** ## Multiple rules at a line

    Each rule sees the original incoming row. We add
    all the conclusions that pass. The checker cannot
    use one conclusion at this line to justify another
    without taking a step. *)

Definition try_rule f pl rc pc k r :=
  if Nat.eqb (rule_pc r) pc then
    option_map (fun h => conclusion h r) (test_rule f pl rc k r)
  else None.

Fixpoint supplement f pl rc rules pc k :=
  match rules with
  | [] => k
  | r :: more =>
      let next := supplement f pl rc more pc k in
      match try_rule f pl rc pc k r with
      | Some c => add_claim next c
      | None => next
      end
  end.
