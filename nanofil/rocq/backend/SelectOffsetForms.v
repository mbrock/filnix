(** Pointer arithmetic uses the integer emitter, but it checks the
    address separately from the [[lower]] word. We recover the address
    check from the integer forms, including the cases where an input
    register already holds the result. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine
  Amd64Asm Amd64AllocatedHome Amd64EmitEffective SelectCompare SelectALU SelectSpill SelectArith
  SelectMemoryALU SelectStaged SelectThree SelectMoves SelectShortcut SelectOffset.
From Backend Require SelectPairForms SelectPairChecks SelectBinaryForms SelectIdentity RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition distinct rc o args dst := match o,args,dst with
  | Add,[a;b],Some r => negb (val_uses_hreg rc (flight_arg_val a) r && val_uses_hreg rc (flight_arg_val b) r)
  | _,_,_ => true end.

Lemma register rc a r : locate rc (Tmp a) = Some (FromReg r) -> nm_find a (rc_reg rc) = Some r.
Proof. unfold locate. destruct (nm_find _ _); [congruence|]. destruct (slot _ _); discriminate. Qed.

Local Ltac emit := cbn [core operator arguments operation rint_op_into int_class class_half radd_into rsub_into
  target_full target_low].

(** An add that reuses its second input reads the first input as its
    source. Subtraction saves the second input in RCX instead. *)
Lemma registers rc t a b r s d : SelectPairForms.bounded rc -> (t = Plus \/ t = Calc Minus) ->
  locate rc (Tmp a) = Some (FromReg r) -> locate rc (Tmp b) = Some (FromReg s) ->
  (t = Plus -> negb (val_uses_hreg rc (Tmp a) d && val_uses_hreg rc (Tmp b) d) = true) ->
  check_rhs rc false t (Tmp a) (Tmp b) (Some d) (FromReg s) = true \/
  three rc false t (Tmp a) (Tmp b) (Some d) (FromReg r) (FromReg s) = true \/
  staged rc false t (Tmp a) (Tmp b) (Some d) (FromReg r) (FromReg s) = true.
Proof.
  intros Bound Op A B Dist. pose proof (register _ _ _ A) as R. pose proof (register _ _ _ B) as S.
  assert (Use : forall n h, nm_find n (rc_reg rc) = Some h ->
    val_uses_hreg rc (Tmp n) d = String.eqb (hreg64 h) (hreg64 d)).
  { intros n h H. unfold val_uses_hreg. rewrite H. destruct h,d; reflexivity. }
  pose proof (Use a r R) as U. pose proof (Use b s S) as V.
  destruct Op as [->| ->].
  - specialize (Dist eq_refl). rewrite U,V in Dist.
    destruct (String.eqb (hreg64 s) (hreg64 d)) eqn:Y.
    + rewrite andb_true_r in Dist. apply negb_true_iff in Dist.
      right. right. unfold staged,swapped. apply orb_true_iff. left. apply andb_true_iff. split.
      * apply andb_true_iff. split; [reflexivity|]. apply SelectBinaryForms.temporary; [exact Bound|discriminate|exact A|intros h E; injection E as <-; congruence|].
        emit. unfold SelectBinaryForms.ordinary. cbn [rload_into direct_src_operand target_full]. now rewrite S,R,Y.
      * destruct (same_lines _ _) as [|N]; [reflexivity|]. exfalso. apply N. emit. now rewrite R,S,Dist,Y.
    + destruct (String.eqb (hreg64 r) (hreg64 d)) eqn:X.
      * left. apply SelectBinaryForms.temporary; [exact Bound|discriminate|exact B|intros h E; injection E as <-; congruence|].
        emit. unfold SelectBinaryForms.ordinary. cbn [rload_into direct_src_operand target_full]. now rewrite R,S,X.
      * right. left. unfold three. cbn [triple]. destruct (same_lines _ _) as [|N]; [reflexivity|].
        exfalso. apply N. emit. now rewrite R,S,X,Y.
  - destruct (val_uses_hreg rc (Tmp b) d) eqn:Y.
    + right. right. unfold staged. apply orb_true_iff. right. destruct (same_lines _ _) as [|N]; [reflexivity|].
      exfalso. apply N. emit. rewrite Y. unfold via_count. now rewrite <- app_assoc.
    + left. apply SelectBinaryForms.temporary; [exact Bound|discriminate|exact B|intros h E; congruence|]. emit. now rewrite Y.
Qed.

Lemma immediate rc t a n r iv : (t = Plus \/ t = Calc Minus) -> locate rc (Tmp a) = Some (FromReg r) ->
  integer_immediate false n = Some iv -> (iv =? 0) = false ->
  check_rhs rc false t (Tmp a) (Const n) (Some r) (Literal n) = true.
Proof.
  intros Op A I NZ. pose proof (register _ _ _ A) as R.
  pose proof (displacement_fits false _ (selected_displacement _ _ _ I)) as Fit.
  unfold check_rhs. rewrite I. apply SelectBinaryForms.decoded.
  - destruct Op as [->| ->]; emit; cbn [rload_into]; now rewrite R,I,NZ,String.eqb_refl.
  - destruct Op as [->| ->]; reflexivity.
  - destruct Op as [->| ->]; destruct r; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite Fit.
Qed.

Lemma zero rc t a n r dst : (t = Increase \/ t = Decrease) -> locate rc (Tmp a) = Some (FromReg r) ->
  wrap S64 n = 0 ->
  offset_ok rc t (FValue (Tmp a)) (FValue (Const n)) dst (FromReg r) (Literal n) = true /\
  offset_ok rc Increase (FValue (Const n)) (FValue (Tmp a)) dst (Literal n) (FromReg r) = true.
Proof.
  intros Op A Z. pose proof (register _ _ _ A) as R.
  pose proof (SelectPairChecks.zero_immediate false n Z) as Pos.
  assert (Neg : integer_immediate false (-n) = Some 0).
  { apply SelectPairChecks.zero_immediate. change (wrap S64 (-n) = 0).
    rewrite <- wrap_opp,Z. reflexivity. }
  split.
  - destruct Op as [->| ->]; cbn [offset_ok adjust_math flight_arg_val]; rewrite !orb_true_iff;
      left; right; rewrite Z; destruct (same_lines _ _) as [|N]; try reflexivity;
      exfalso; apply N; emit; rewrite R,?Pos,?Neg; try reflexivity;
      destruct (String.eqb _ _); reflexivity.
  - cbn [offset_ok adjust_math flight_arg_val]. apply orb_true_iff. right. apply orb_true_iff. right.
    rewrite Z. destruct (same_lines _ _) as [|N]; [reflexivity|]. exfalso. apply N. emit. now rewrite R,Pos.
Qed.

Lemma literal rc x n : locate rc x = Some (Literal n) -> x = Const n.
Proof.
  destruct x; cbn [locate]; try congruence. destruct (nm_find _ _); [discriminate|]. destruct (slot _ _); discriminate.
Qed.

Lemma source rc x r : locate rc x = Some (FromReg r) -> exists a, x = Tmp a.
Proof. destruct x; try discriminate. now eexists. Qed.

(** A wide literal on the left may have to go through RCX. A short
    literal instead adds directly into the other operand's register. *)
Lemma binding_ok rc t x y dst p q : (t = Increase \/ t = Decrease) ->
  locate rc x = Some p -> locate rc y = Some q -> binding rc false (adjust_math t) x y dst p q = true ->
  offset_ok rc t (FValue x) (FValue y) dst p q = true.
Proof.
  intros Op A B H. unfold binding in H. rewrite !orb_true_iff in H. destruct H as [[Short|Place]|Rev].
  - destruct Op as [->| ->]; destruct p as [r| |n],q as [s| |m]; try discriminate;
      apply andb_true_iff in Short as [Z _]; apply Z.eqb_eq in Z.
    + destruct (source _ _ _ A) as [a ->]. rewrite (literal _ _ _ B). exact (proj1 (zero _ Increase _ m _ dst (or_introl eq_refl) A Z)).
    + destruct (source _ _ _ B) as [a ->]. rewrite (literal _ _ _ A). exact (proj2 (zero _ Increase _ n _ dst (or_introl eq_refl) B Z)).
    + destruct (source _ _ _ A) as [a ->]. rewrite (literal _ _ _ B). exact (proj1 (zero _ Decrease _ m _ dst (or_intror eq_refl) A Z)).
  - destruct Op as [->| ->]; destruct p as [u|v|n],q as [r| |],dst as [d|]; try discriminate.
    apply andb_true_iff in Place as [Eq Place]. apply RegsProof.hreg_eqb_spec in Eq. subst d.
    destruct (source _ _ _ B) as [a ->]. rewrite (literal _ _ _ A). cbn [inplace_add] in Place.
    destruct (integer_immediate false n) as [iv|] eqn:I; [|discriminate].
    clear Place. destruct (iv =? 0) eqn:NZ.
    + apply Z.eqb_eq in NZ. subst iv. exact (proj2 (zero _ Increase _ n _ _ (or_introl eq_refl) B (SelectPairForms.zero _ _ I))).
    + cbn [offset_ok adjust_math flight_arg_val]. rewrite !orb_true_iff. left. left. right.
      unfold staged,swapped. apply orb_true_iff. left. rewrite (immediate _ _ _ _ _ _ (or_introl eq_refl) B I NZ).
      destruct (same_lines _ _) as [|N]; [reflexivity|]. exfalso. apply N. emit. now rewrite (register _ _ _ B),I.
  - destruct Op as [->| ->]; destruct p as [| |n]; try discriminate.
    cbn [reverse_count adjust_math] in Rev. apply andb_true_iff in Rev as [Same Lines].
    cbn [offset_ok adjust_math flight_arg_val]. apply orb_true_iff. right. apply orb_true_iff. left.
    destruct (same_lines (core rc false Plus x y dst) (core rc false Plus y x dst)); [|discriminate].
    unfold staged. apply orb_true_iff. right.
    destruct (same_lines _ (via_count _ _ _ _ _ _ true)); [reflexivity|exact Lines].
Qed.

Lemma forms rc t x y dst p q : SelectPairForms.bounded rc -> (t = Increase \/ t = Decrease) ->
  locate rc x = Some p -> locate rc y = Some q ->
  distinct rc (adjust_op t) [FValue x;FValue y] dst = true ->
  offset_ok rc t (FValue x) (FValue y) dst p q = true.
Proof.
  intros Bound Op A B Dist.
  assert (Math : adjust_math t = Plus \/ adjust_math t = Calc Minus) by (destruct Op as [->| ->]; auto).
  destruct (SelectBinaryForms.binary rc false (adjust_math t) x y dst p q Bound
    ltac:(destruct Math; congruence) ltac:(intros; destruct Math; congruence) A B)
    as [H|[H|[H|[Bind|[Regs|[Imm|Silent]]]]]].
  all: try solve [destruct Op as [->| ->]; cbn [offset_ok flight_arg_val]; rewrite H; repeat rewrite orb_true_r; reflexivity].
  - now apply binding_ok.
  - destruct Regs as (a & b & r & s & d & -> & -> & -> & -> & ->).
    destruct (registers _ _ _ _ _ _ d Bound Math A B ltac:(destruct Op as [->| ->]; [exact (fun _ => Dist)|discriminate]))
      as [H|[H|H]]; destruct Op as [->| ->]; cbn [offset_ok flight_arg_val]; rewrite H; repeat rewrite orb_true_r; reflexivity.
  - destruct Imm as (a & n & r & iv & -> & -> & -> & -> & I & NZ & _). injection B as <-.
    pose proof (immediate _ _ _ _ _ _ Math A I NZ) as H.
    destruct Op as [->| ->]; cbn [offset_ok flight_arg_val]; now rewrite H.
  - destruct Silent as (a & Same & _ & Empty & Load).
    destruct Op as [->| ->]; destruct x as [u|n|],y as [v|m|]; try discriminate;
      cbn [SelectIdentity.same_input operator adjust_math operation] in Same;
      match type of Same with (if ?c then _ else _) = _ => destruct c eqn:Z end; try discriminate;
      injection Same as <-; cbn [flight_arg_val offset_ok adjust_math];
      cbn [adjust_math] in Empty; cbn [width] in Z;
      first [injection B as <-; apply orb_true_iff; left; apply orb_true_iff; right
            |injection A as <-; apply orb_true_iff; right; apply orb_true_iff; right];
      rewrite Z,Empty,Load; destruct (same_lines _ _); easy.
Qed.

Theorem checked rc t a b dst p q : SelectPairForms.bounded rc -> (t = Increase \/ t = Decrease) ->
  locate rc (flight_arg_val a) = Some p -> locate rc (flight_arg_val b) = Some q ->
  distinct rc (adjust_op t) [a;b] dst = true -> offset_ok rc t a b dst p q = true.
Proof.
  intros Bound Op A B Dist.
  assert (D : distinct rc (adjust_op t) [FValue (flight_arg_val a);FValue (flight_arg_val b)] dst = true).
  { destruct Op as [->| ->]; destruct dst; exact Dist. }
  pose proof (forms _ _ _ _ _ _ _ Bound Op A B D) as H. destruct Op as [->| ->]; exact H.
Qed.
