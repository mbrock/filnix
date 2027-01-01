(** Two functions can share the same generic adapter. The caller's
    operand still fixes the [[lower]] that the service receives. *)
From Nanofil Require Import Syntax Values Semantics.
From Backend Require Import OpaqueService.

Theorem unique_lower ge ir x y : at_lower ge ir x -> at_lower ge ir y -> base x = base y.
Proof.
  intros (_ & X & A & _) (_ & Y & B & _).
  rewrite X in Y. unfold source,code in Y. injection Y as _ _ Op _ _ _.
  rewrite Op in A. rewrite A in B. now injection B.
Qed.

Corollary different_service extra svc ge ir x y e : at_lower ge ir x -> base x <> base y ->
  ~ returns extra svc ge ir y e.
Proof. intros X Ne [Y _]. exact (Ne (unique_lower _ _ _ _ X Y)). Qed.
