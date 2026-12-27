(** We compare a sequence of assembly lines with the code
    at a given position. Equality here includes the operands,
    register widths and branch targets. A successful comparison
    supplies the placement evidence that we need to reason
    backwards from a visit to the next instruction. *)

From Stdlib Require Import List String Ascii ZArith Bool Lia.
From Backend Require Import Asm Amd64LoopGuard.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Comparing assembly lines

    The procedure model distinguishes structured operands
    even when the printer could render them in the same way.
    We compare the syntax directly. *)

Local Definition literal_dec (x y : lit) : {x = y} + {x <> y}.
Proof. decide equality; [apply Z.eq_dec|apply string_dec]. Defined.

Local Definition expression_dec (x y : expr) : {x = y} + {x <> y}.
Proof. decide equality. apply literal_dec. Defined.

Local Definition operand_dec (x y : operand) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply literal_dec|apply expression_dec|apply string_dec|apply Z.eq_dec].
Defined.

Local Definition section_dec (x y : section) : {x = y} + {x <> y}.
Proof. decide equality; [decide equality; apply literal_dec|apply bool_dec]. Defined.

Local Definition directive_dec (x y : directive) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply section_dec|apply literal_dec|apply expression_dec|
                           apply list_eq_dec; first [apply literal_dec|apply ascii_dec]].
Defined.

Definition line_dec (x y : line) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply literal_dec|apply directive_dec|apply string_dec|
    apply list_eq_dec; apply operand_dec|decide equality; apply string_dec].
Defined.

(** ## Looking backwards from a position

    To recognize a guard, we subtract its length from
    the target index. The starting index must be in range.
    The comparison stops after the last requested line. *)

Fixpoint matches_prefix (code body : list line) {struct body} : bool :=
  match body with
  | [] => true
  | l :: rest =>
      match code with
      | [] => false
      | h :: tail => if line_dec h l then matches_prefix tail rest else false
      end
  end.

Definition instructions_at code pc body := matches_prefix (skipn pc code) body.

Definition instructions_before (code : list line) (pc : nat) (body : list line) :=
  if List.length body <=? pc then instructions_at code (pc - List.length body) body
  else false.

Lemma prefix_matches code body :
  matches_prefix code body = true <->
  forall k l, nth_error body k = Some l -> nth_error code k = Some l.
Proof.
  revert code. induction body as [|l body IH]; intro code.
  - split; [intros _ [|k] m; discriminate|reflexivity].
  - destruct code as [|h tail].
    + split; [discriminate|]. intro Found. specialize (Found 0 l eq_refl). discriminate.
    + cbn [matches_prefix]. destruct (line_dec h l) as [->|Different].
      * rewrite IH. split.
        -- intros Found [|k] m; [exact (fun H => H)|apply Found].
        -- intros Found k m. apply (Found (S k)).
      * split; [discriminate|]. intro Found. specialize (Found 0 l eq_refl).
        injection Found. contradiction.
Qed.

Lemma instructions_at_spec code pc body :
  instructions_at code pc body = true <-> placed_at code pc body.
Proof.
  unfold instructions_at, placed_at. rewrite prefix_matches. split.
  - intros Match k l Here. rewrite <- nth_error_skipn. exact (Match k l Here).
  - intros Match k l Here. rewrite nth_error_skipn. exact (Match k l Here).
Qed.

Lemma instructions_before_spec code pc body :
  instructions_before code pc body = true <->
    exists start, pc = start + List.length body /\ placed_at code start body.
Proof.
  unfold instructions_before. destruct (List.length body <=? pc) eqn:Length.
  - apply Nat.leb_le in Length. rewrite instructions_at_spec. split.
    + intro Placed. exists (pc - List.length body). split; [lia|exact Placed].
    + intros (start & End & Placed). replace (pc - List.length body) with start by lia.
      exact Placed.
  - apply Nat.leb_gt in Length. split; [discriminate|]. intros (start & End & _). lia.
Qed.
