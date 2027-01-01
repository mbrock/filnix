(** An expression can return an operand to its caller or write it into
    a block. We check both paths. We also check the two operands saved
    in the scope, since the lowerer can read them without evaluating
    another expression. *)
From Stdlib Require Import List.
From Frontend Require Import CLowerState CLower CGlobalTerms CLowerGlobals CLowerScope CGlobalState.

Definition good s := built s /\ safe s.
Definition value v := match v with CVal x _ => clean x end.
Definition place p := match p with PLv x _ | PFn x _ | PBits x _ _ _ => clean x end.
Definition any {A : Type} (_ : A) := True.

(** Each successful call leaves a usable state. The caller chooses
    which property it needs of the returned value. *)
Definition result {A} (Q : A -> Prop) s (r : l_res A) :=
  good s -> forall x u, r = LOk x u -> Q x /\ good u.

Lemma lift {A} (Q : A -> Prop) s (r : l_res A) : keeps s r ->
  (good s -> forall x u, r = LOk x u -> Q x /\ built u) -> result Q s r.
Proof.
  intros K B G x u E. destruct (B G x u E) as [V U]. split; [exact V|].
  split; [exact U|exact (transfer _ _ _ _ K (proj2 G) E)].
Qed.

(** The recursive calls all spend one unit of fuel. An initializer
    takes a destination from its caller. The other calls construct
    their own operands or obtain them from smaller calls. *)
Record Frame (f : nat) : Prop := {
  eval : forall x c s, result value s (lower_f f x c s);
  node : forall x c s, result value s (lower_node_f f x c s);
  address : forall x c s, result place s (place_f f x c s);
  location : forall x c s, result place s (place_node_f f x c s);
  statement : forall x c s, result any s (stmt_f f x c s);
  body : forall x c s, result any s (stmt_body_f f x c s);
  item : forall x c s, result any s (item_f f x c s);
  realized : forall t c s, result any s (realized_f f t c s);
  initialize : forall a t i c s, clean a -> result any s (init_f f a t i c s);
  arguments : forall a ts c s, result (Forall CLowerGlobals.padded) s (call_args_f f a ts c s);
  cleanup : forall ks s, result any s (run_cleanups_f f ks s);
  label : forall n l s, result any s (label_cleanups_f f n l s)
}.
