(** An addition by zero or a shift by a multiple of the word width
    can disappear when the allocator reuses the input register. The
    [[gimso|GIMSO]] proof still takes the IR step, reading only the low bits
    that the input class promises. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Import Amd64Word Located LocatedAllocation SelectMoves SelectCompare SelectCopy SelectCount.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_input half o args := match o,args with
  | Copy,[Tmp n] => Some n
  | (Add | Sub),[Tmp n;Const i] | Add,[Const i;Tmp n] =>
      if wrap (width half) i =? 0 then Some n else None
  | (Shl | Shr | Sar),[Tmp n;Const i] => if count half i =? 0 then Some n else None
  | _,_ => None end.

Lemma same_spec half o args src d : same_input half o args = Some src ->
  In src (Validate.inst_uses (Let d (int_class half) o args)) /\
  forall ge fr m x, value_x ge (fr_env fr) (int_class half) (Tmp src) = Some (WInt x) ->
    wrap (width half) x = x -> inst_step ge fr m (Let d (int_class half) o args) =
      Some (IContinue (put d (WInt x) (fr_env fr)) (fr_locals fr) m).
Proof.
  unfold same_input. destruct o; try discriminate;
    destruct args as [|[n|i|] [|[p|j|] [|]]]; try discriminate;
    try match goal with |- (if ?test then _ else _) = _ -> _ =>
      destruct test eqn:Zero; [apply Z.eqb_eq in Zero|discriminate] end;
    intros E; injection E as <-.
  all: split; [now left|intros ge fr m x V X].
  all: try match goal with Zero : count ?h ?a = 0 |- _ =>
    rewrite <- (proj2 (count_mask h a)) in Zero end.
  all: destruct half; cbn -[value_x fr_env] in V |- *; rewrite V; try reflexivity.
  all: unfold count,width in *; unfold wrap,size_modulus in *;
    cbn -[Z.modulo Z.div Z.mul Z.add Z.sub] in Zero,X |- *; rewrite Zero;
    rewrite ?Z.add_0_l, ?Z.add_0_r, ?Z.sub_0_r, ?Z.pow_0_r, ?Z.mul_1_r, ?Z.div_1_r;
    repeat f_equal; try exact X.
  - exact (eq_trans (wrap_signed_at S32 x) X).
  - exact (eq_trans (wrap_signed_at S64 x) X).
Qed.

Lemma identity_step ge lo f st locals cs b rest j m fuel d half o args src x :
  let pm := lo_place lo f in let k := int_class half in
  same_input half o args = Some src -> value_x ge (view pm st) k (Tmp src) = Some (WInt x) ->
  wrap (width half) x = x -> In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  read_temp pm st d k = Some (WInt x) ->
  lstep ge lo (at_inst f st locals cs b (Let d k o args :: rest) j m fuel)
              (at_inst f st locals cs b rest j m fuel).
Proof.
  intros pm k Same Value Canon Member Unique Read.
  eapply lstep_local with (s0 := st) (s1 := st) (s2 := st)
    (c' := mkConfig (Semantics.mkFrame f (put d (WInt x) (view pm st)) locals None (Exec b rest j)) (callers_of lo cs) m fuel);
    try apply loses_same; try reflexivity.
  - apply step_next. cbn -[inst_step view].
    erewrite (proj2 (same_spec _ _ _ _ d Same) ge _ m x); [destruct half; reflexivity|exact Value|exact Canon].
  - change (writes pm [d] (view pm st) (put d (WInt x) (view pm st)) st st).
    split; [|intros; reflexivity]. intros n t InT Write. rewrite lookup_put_name in *.
    destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. now rewrite (Unique t InT).
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.
