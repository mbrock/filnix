(** We collect the [[validator]]'s reasons for each
    [[raw-access|raw access]] that reuses a check. A
    reason refers to the original pointer and to the
    ranges that the validator combined around it. The
    machine checker will have to establish those ranges
    before it can use the reason. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64StaticUsesMap
  Amd64CursorPermission Amd64LocationChoice.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## One implication per instruction

    We record the line that starts the address calculation.
    We also record both words of the temporary as the
    allocator placed them. A rule states an implication
    about a pointer, without assuming its current value. *)

Record span_rule := SpanRule {
  rule_pc : nat;
  rule_name : name;
  rule_home : pm_loc;
  rule_lower : Z;
  rule_fact : fact;
  rule_extra : list cursor_span;
  rule_offset : Z;
  rule_width : Z;
  rule_need : rights;
  rule_align : Z
}.

Definition rule_ok r :=
  forall m pp,
    objects_fit (cursor_regions m (ptr_cap pp)) ->
    cursor_accepts m pp (rule_fact r) (rule_extra r) = true ->
    access_res m (raw_address (ptr_addr pp) (rule_offset r)) (ptr_cap pp)
      (rule_width r) (rule_need r) (rule_align r) = Some ok.

Definition from_cursor sy md f pl rc ordinal b k : option span_rule :=
  match skipn k (b_insts b) with
  | [] => None
  | raw :: _ =>
      match Validate.raw_access raw with
      | Some (_,x,off,need) =>
          match cursor_witness md f b k with
          | Some (fa,extra) =>
              match f_p fa with
              | Tmp d =>
                  let key := KTmp d in
                  match key_pm_loc rc key,slot (rc_cx rc) (KLower key),
                        located_lines sy f pl ordinal k with
                  | Some home, Some lower, Some (pc,_) =>
                      let '(width,al) := access_size_align x in
                      Some (SpanRule pc d home lower fa extra off width need al)
                  | _,_,_ => None
                  end
              | _ => None
              end
          | None => None
          end
      | None => None
      end
  end.

Theorem from_cursor_ok sy md f pl rc ordinal b k r :
  from_cursor sy md f pl rc ordinal b k = Some r -> rule_ok r.
Proof.
  unfold from_cursor.
  destruct (skipn _ _) as [|raw tail] eqn:Here; [discriminate|].
  destruct (Validate.raw_access raw) as [[[[q x] off] need]|] eqn:Raw; [|discriminate].
  destruct (cursor_witness _ _ _ _) as [[fa extra]|] eqn:Witness; [|discriminate].
  destruct (f_p fa) as [d| |]; try discriminate.
  cbv zeta.
  destruct (key_pm_loc _ _) as [home|]; [|discriminate].
  destruct (slot _ _) as [lower|]; [|discriminate].
  destruct (located_lines _ _ _ _ _) as [[pc lines]|]; [|discriminate].
  destruct (access_size_align x) as [width al] eqn:Width.
  intro Built. injection Built as <-.
  intros m pp Fit Accepted.
  pose proof (cursor_permission_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Raw
    Witness Fit Accepted) as Grant. now rewrite Width in Grant.
Qed.

(** ## Enumerating candidates

    A paired check and its first access already have an
    ordinary transfer. We consult the validator only for
    standalone uses. An absent rule leaves the ordinary
    checker in charge of the corresponding operand. *)

Definition at_instruction sy md f pl rc ordinal b (at_ : nat * inst) :=
  let '(k,i) := at_ in
  match Validate.raw_access i with
  | None => []
  | Some _ =>
      match Amd64ReusePosition.pending_check (b_insts b) k with
      | Some _ => []
      | None =>
          match from_cursor sy md f pl rc ordinal b k with
          | Some r => [r]
          | None => []
          end
      end
  end.

Definition numbered {A : Type} (xs : list A) := combine (seq 0 (List.length xs)) xs.

Definition cursor_rules sy md f pl rc :=
  flat_map (fun '(ordinal,b) =>
    flat_map (at_instruction sy md f pl rc ordinal b) (numbered (b_insts b)))
    (numbered (fn_blocks f)).

Theorem cursor_rules_ok sy md f pl rc :
  Forall rule_ok (cursor_rules sy md f pl rc).
Proof.
  rewrite Forall_forall. intros r Member.
  unfold cursor_rules in Member.
  apply in_flat_map in Member as ([ordinal b] & _ & Found).
  apply in_flat_map in Found as ([k raw] & _ & Found).
  cbn [at_instruction] in Found.
  destruct (Validate.raw_access raw); [|contradiction].
  destruct (Amd64ReusePosition.pending_check _ _); [contradiction|].
  destruct (from_cursor _ _ _ _ _ _ _ _) as [c|] eqn:Here; [|contradiction].
  destruct Found as [<-|[]]. eapply from_cursor_ok. exact Here.
Qed.
