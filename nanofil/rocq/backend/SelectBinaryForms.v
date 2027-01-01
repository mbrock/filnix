(** An ordinary integer binding can write a register or a spill. If
    the allocator reuses an input register, the emitter may change the
    operand order or save an input in RCX before overwriting it. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Asm
  Amd64AuditDecode Amd64AuditEffect Amd64File Amd64AllocatedHome Amd64EmitEffective SelectCompare SelectALU
  SelectSpill SelectArith SelectMemoryALU SelectStaged SelectThree SelectMoves SelectShortcut.
From Backend Require SelectPairForms SelectIdentity RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition covered rc h t x y dst p q :=
  check_rhs rc h t x y dst q = true \/ three rc h t x y dst p q = true \/
  staged rc h t x y dst p q = true \/ binding rc h t x y dst p q = true \/
  (exists a b r s d, x = Tmp a /\ y = Tmp b /\ p = FromReg r /\ q = FromReg s /\ dst = Some d) \/
  (exists a n r iv, x = Tmp a /\ y = Const n /\ p = FromReg r /\ dst = Some r /\
     integer_immediate h n = Some iv /\ (iv =? 0) = false /\ (t = Plus \/ t = Calc Minus)) \/
  (exists a, SelectIdentity.same_input h (operator t) [x;y] = Some a /\
    In (Tmp a) [x;y] /\ core rc h t x y dst = [] /\
    rload_into rc (Tmp a) h (target_full dst) (target_low dst) = []).

Definition ordinary rc h t x y dst :=
  let d := reg (destination dst h) in
  rload_into rc x h (target_full dst) (target_low dst) ++
  match direct_src_operand rc h y with
  | Some arg => [ending t h dst [arg;d]]
  | None => rload rc y (int_class h) "c" ++ [ending t h dst [reg (reg_name "c" h);d]]
  end.

Lemma decoded rc h t x y dst args i :
  core rc h t x y dst = rload_into rc x h (target_full dst) (target_low dst) ++ [ending t h dst args] ->
  extra_decode (ending t h dst args) = None -> audit_decode (ending t h dst args) = Some (Ordinary i) ->
  check_line rc h t x y dst args i = true.
Proof.
  intros Eq Extra Decode. unfold check_line. destruct (same_lines _ _); [|contradiction].
  rewrite Extra,Decode. destruct (same_instr _ _); easy.
Qed.

Lemma temporary rc h t x n dst q : SelectPairForms.bounded rc -> t <> Calc Opposite ->
  locate rc (Tmp n) = Some q -> (forall r, dst = Some r -> val_uses_hreg rc (Tmp n) r = false) ->
  core rc h t x (Tmp n) dst = ordinary rc h t x (Tmp n) dst -> check_rhs rc h t x (Tmp n) dst q = true.
Proof.
  intros Bounds Bin A Other Lines. destruct dst as [d|].
  2: { exact (SelectPairForms.temp _ _ _ _ _ _ Bounds Bin A Lines). }
  specialize (Other d eq_refl). unfold ordinary in Lines. cbn [locate direct_src_operand val_uses_hreg] in A,Other,Lines.
  destruct (nm_find _ _) as [r|] eqn:R.
  - injection A as <-. unfold check_rhs. apply andb_true_iff. split; [destruct d,r; discriminate || reflexivity|].
    pose proof (allocated_spelling r h) as X. pose proof (allocated_spelling d h) as Y.
    apply decoded; destruct t as [|[]]; try contradiction; try exact Lines; destruct h;
      unfold hreg_at,alu_size in X,Y; lazy -[register hreg32 hreg64 home_register]; now rewrite ?X,?Y.
  - destruct (slot _ _) as [off|] eqn:S; [|discriminate]. injection A as <-.
    pose proof (Bounds n off S) as Fit. apply decoded; [exact Lines| |];
      destruct t as [|[]]; try contradiction; destruct h,d; lazy -[fits_signed Z.opp]; now rewrite ?Fit.
Qed.

Lemma literal rc h t x n dst : t <> Calc Opposite ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) dst = ordinary rc h t x (Const n) dst ->
  check_rhs rc h t x (Const n) dst (Literal n) = true \/
  core rc h t x (Const n) dst = via_count rc h t x (Const n) dst false.
Proof.
  intros Bin Mul Lines. unfold ordinary in Lines. cbn [direct_src_operand] in Lines.
  destruct (integer_immediate h n) as [iv|] eqn:I.
  - left. assert (NotMul : t <> Calc Product) by (intro E; discriminate (Mul E)).
    pose proof (displacement_fits h _ (selected_displacement _ _ _ I)) as Fit.
    unfold check_rhs. rewrite I. apply decoded; destruct t as [|[]]; try contradiction; try exact Lines;
      destruct h,dst as [[]|]; unfold alu_size in Fit; lazy -[immediate_fits]; now rewrite ?Fit.
  - right. rewrite Lines. unfold via_count. now rewrite <- app_assoc.
Qed.

Lemma right_literal rc h t x n dst p : t <> Calc Opposite ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) dst = ordinary rc h t x (Const n) dst ->
  covered rc h t x (Const n) dst p (Literal n).
Proof.
  intros Bin Mul Lines. destruct (literal _ _ _ _ _ _ Bin Mul Lines) as [D|E]; [now left|].
  right. right. left. unfold staged. apply orb_true_iff. right.
  destruct t as [|[]]; try contradiction; destruct (same_lines _ _); try reflexivity;
    destruct (same_lines _ _); easy.
Qed.

Lemma left_literal rc h t x n dst p : commutative t = true ->
  (t = Calc Product -> integer_immediate h n = None) ->
  core rc h t x (Const n) dst = ordinary rc h t x (Const n) dst ->
  core rc h t (Const n) x dst = ordinary rc h t x (Const n) dst ->
  covered rc h t (Const n) x dst (Literal n) p.
Proof.
  intros Comm Mul Lines Rev. rewrite <- Lines in Rev. right. right.
  destruct (literal rc h t x n dst ltac:(intros ->; discriminate) Mul Lines) as [D|E].
  - left. unfold staged,swapped. rewrite Comm,D. destruct (same_lines _ _); easy.
  - right. left. unfold binding. apply orb_true_iff. right. unfold reverse_count.
    rewrite Comm. destruct (same_lines _ _) as [|N]; [|contradiction]. destruct (same_lines _ _); easy.
Qed.

Lemma early rc h t x y dst p q : t <> Calc Opposite ->
  core rc h t x y dst = via_count rc h t x y dst true -> covered rc h t x y dst p q.
Proof.
  intros Bin Lines. right. right. left. unfold staged. apply orb_true_iff. right.
  destruct t as [|[]]; try contradiction; destruct (same_lines _ _); easy.
Qed.

Lemma single rc h t x y dst p q l : triple h t dst p q = Some l -> core rc h t x y dst = [l] ->
  covered rc h t x y dst p q.
Proof.
  intros Form Lines. right. left. unfold three. rewrite Form. destruct (same_lines _ _); easy.
Qed.

(** Two register sources and a register destination have their own
    arithmetic rules. A spill instead uses the ordinary memory operand,
    unless subtraction has to protect its right input first. *)
Local Ltac emit := match goal with h : bool |- _ => destruct h end;
  cbn [core operator arguments operation rint_op_into int_class class_half radd_into rsub_into
    rmul_into ralu_comm_into andb target_full target_low].

Lemma temporaries rc h t a b dst p q : SelectPairForms.bounded rc -> t <> Calc Opposite ->
  locate rc (Tmp a) = Some p -> locate rc (Tmp b) = Some q -> covered rc h t (Tmp a) (Tmp b) dst p q.
Proof.
  intros Bounds Bin A B. destruct dst as [d|].
  2: { destruct (nm_find a (rc_reg rc)) as [r|] eqn:R, (nm_find b (rc_reg rc)) as [s|] eqn:S;
       try solve [left; apply temporary; [exact Bounds|exact Bin|exact B|discriminate|];
         destruct t as [|[]]; try contradiction; emit; now rewrite ?R,?S].
       destruct t as [|[]]; try contradiction;
         try solve [left; apply temporary; [exact Bounds|discriminate|exact B|discriminate|emit; reflexivity]].
       cbn [locate] in A,B. rewrite R in A. rewrite S in B. injection A as <-. injection B as <-.
       eapply single; [reflexivity|]. assert (U : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
       assert (V : String.eqb (hreg64 s) "rax" = false) by (destruct s; reflexivity). emit; now rewrite R,S,U,V. }
  assert (Direct : val_uses_hreg rc (Tmp b) d = false ->
    (nm_find a (rc_reg rc) = None \/ nm_find b (rc_reg rc) = None) -> covered rc h t (Tmp a) (Tmp b) (Some d) p q).
  { intros N Case. left. apply temporary; [exact Bounds|exact Bin|exact B|intros r E; congruence|].
    destruct t as [|[]]; try contradiction; emit; try unfold ralu_comm_into; rewrite ?N;
      cbn [andb]; rewrite ?N; try reflexivity;
      (destruct Case as [E|E]; rewrite E; [|destruct (nm_find a _)]; reflexivity). }
  destruct (nm_find b (rc_reg rc)) as [s|] eqn:S.
  2: { apply Direct; [unfold val_uses_hreg; now rewrite S|now right]. }
  destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  { cbn [locate] in A,B. rewrite R in A. rewrite S in B. injection A as <-. injection B as <-.
    do 4 right. left. exists a,b,r,s,d. repeat split. }
  destruct (val_uses_hreg rc (Tmp b) d) eqn:Uses; [|apply Direct; auto].
  assert (Free : val_uses_hreg rc (Tmp a) d = false) by (unfold val_uses_hreg; now rewrite R).
  destruct (commutative t) eqn:Comm.
  - assert (L : core rc h t (Tmp a) (Tmp b) (Some d) = ordinary rc h t (Tmp b) (Tmp a) (Some d)).
    { destruct t as [|[]]; try discriminate; emit; unfold ralu_comm_into; rewrite ?R,?Uses,?Free;
        cbn [negb andb]; now rewrite ?Free. }
    assert (U : core rc h t (Tmp b) (Tmp a) (Some d) = ordinary rc h t (Tmp b) (Tmp a) (Some d)).
    { destruct t as [|[]]; try discriminate; emit; unfold ralu_comm_into; rewrite ?R,?S,?Free;
        cbn [andb]; now rewrite ?Free. }
    right. right. left. unfold staged,swapped. apply orb_true_iff. left. rewrite Comm.
    rewrite (temporary rc h t (Tmp b) a (Some d) p Bounds Bin A ltac:(intros r E; now injection E as <-) U).
    destruct (same_lines _ _); [reflexivity|congruence].
  - apply early; [exact Bin|]. destruct t as [|[]]; try discriminate; try contradiction.
    emit; rewrite Uses; unfold via_count; now rewrite <- app_assoc.
Qed.

Definition comm_lines rc h t x y dst := ralu_comm_into rc (opcode_name t) h x y dst (target_full dst) (target_low dst).

Lemma mixed rc h t a n dst p : SelectPairForms.bounded rc -> commutative t = true ->
  (t = Calc Product -> integer_immediate h n = None) -> locate rc (Tmp a) = Some p ->
  core rc h t (Tmp a) (Const n) dst = comm_lines rc h t (Tmp a) (Const n) dst ->
  core rc h t (Const n) (Tmp a) dst = comm_lines rc h t (Const n) (Tmp a) dst ->
  covered rc h t (Tmp a) (Const n) dst p (Literal n) /\ covered rc h t (Const n) (Tmp a) dst (Literal n) p.
Proof.
  intros Bounds Comm Mul A X Y. assert (Bin : t <> Calc Opposite) by (intros ->; discriminate).
  assert (D : core rc h t (Tmp a) (Const n) dst = ordinary rc h t (Tmp a) (Const n) dst).
  { rewrite X. destruct dst; reflexivity. }
  split; [now apply right_literal|]. destruct dst as [d|].
  - destruct (val_uses_hreg rc (Tmp a) d) eqn:R.
    + apply left_literal; try assumption. rewrite Y. unfold comm_lines,ralu_comm_into. rewrite R. reflexivity.
    + left. apply temporary; [exact Bounds|exact Bin|exact A|intros r E; congruence|].
      rewrite Y. unfold comm_lines,ralu_comm_into. rewrite R. cbn [andb]. now rewrite R.
  - apply left_literal; assumption.
Qed.

Lemma reused r dst : String.eqb (hreg64 r) (target_full dst) = true -> dst = Some r.
Proof. destruct dst as [[]|],r; discriminate || reflexivity. Qed.

Lemma zero rc h a n r dst : nm_find a (rc_reg rc) = Some r -> wrap (width h) n = 0 ->
  forall t x y p q, ((t = Plus \/ t = Calc Minus) /\ x = Tmp a /\ y = Const n /\ p = FromReg r /\ q = Literal n \/
    t = Plus /\ x = Const n /\ y = Tmp a /\ p = Literal n /\ q = FromReg r) ->
  core rc h t x y dst = rload_into rc (Tmp a) h (target_full dst) (target_low dst) ->
  covered rc h t x y dst p q.
Proof.
  intros R Z t x y p q Shape Lines.
  destruct (rload_into rc (Tmp a) h (target_full dst) (target_low dst)) as [|l ls] eqn:L.
  - do 6 right. exists a. split; [|split; [|auto]].
    + destruct Shape as [[[->| ->] [-> [-> _]]]|[-> [-> [-> _]]]];
        cbn [SelectIdentity.same_input operator operation]; now rewrite Z.
    + destruct Shape as [[_ [-> _]]|[_ [_ [-> _]]]]; simpl; auto.
  - assert (Move : l :: ls = [copy_line h dst r]).
    { unfold rload_into in L. rewrite R in L. destruct (_ && _) in L; [discriminate|now symmetry]. }
    rewrite Move in Lines. do 3 right. left. unfold binding. apply orb_true_iff. left. apply orb_true_iff. left.
    destruct Shape as [[[->| ->] [-> [-> [-> ->]]]]|[-> [-> [-> [-> ->]]]]];
      unfold shortcut; rewrite Z; destruct (same_lines _ _); easy.
Qed.

Lemma addition rc h a n dst p : SelectPairForms.bounded rc -> locate rc (Tmp a) = Some p ->
  covered rc h Plus (Tmp a) (Const n) dst p (Literal n) /\ covered rc h Plus (Const n) (Tmp a) dst (Literal n) p.
Proof.
  intros Bounds A. destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  2: { apply mixed; try assumption; try reflexivity; try discriminate; emit; now rewrite R. }
  destruct (integer_immediate h n) as [iv|] eqn:I.
  2: { apply mixed; try assumption; try reflexivity; try discriminate; emit; now rewrite R,I. }
  cbn [locate] in A. rewrite R in A. injection A as <-. destruct (iv =? 0) eqn:Z.
  - apply Z.eqb_eq in Z. subst iv. split; (apply (zero rc h a n r dst R (SelectPairForms.zero _ _ I));
      [intuition|emit; now rewrite R,I]).
  - destruct (String.eqb (hreg64 r) (target_full dst)) eqn:S.
    + apply reused in S. subst dst. split.
      * do 5 right. left. exists a,n,r,iv. auto 8.
      * do 3 right. left. unfold binding. apply orb_true_iff. left. apply orb_true_iff. right.
        unfold inplace_add. rewrite I. apply andb_true_iff. split; [destruct r; reflexivity|].
        destruct (same_lines _ _) as [|N]; [reflexivity|]. exfalso. apply N. emit; now rewrite R,I,Z,String.eqb_refl.
    + split; (eapply single; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite R,I,Z,S]).
Qed.

Lemma subtraction rc h a n dst p : locate rc (Tmp a) = Some p ->
  covered rc h (Calc Minus) (Tmp a) (Const n) dst p (Literal n).
Proof.
  intro A. destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  2: { apply right_literal; [discriminate|discriminate|emit; now rewrite R]. }
  cbn [locate] in A. rewrite R in A. injection A as <-.
  destruct (String.eqb (hreg64 r) (target_full dst)) eqn:S.
  - destruct (integer_immediate h n) as [iv|] eqn:I.
    2: { apply right_literal; [discriminate|discriminate|]. destruct h; [discriminate|].
         cbn [core operator arguments operation rint_op_into int_class class_half rsub_into].
         unfold ordinary. cbn [direct_src_operand rload_into]. now rewrite R,S,I. }
    destruct (iv =? 0) eqn:Z.
    + apply Z.eqb_eq in Z. subst iv. apply (zero rc h a n r dst R (SelectPairForms.zero _ _ I));
        [intuition|emit; now rewrite R,S,I].
    + do 5 right. left. exists a,n,r,iv. apply reused in S. auto 8.
  - destruct (integer_immediate h (-n)) as [iv|] eqn:I.
    2: { apply right_literal; [discriminate|discriminate|]. emit; rewrite R,S,I; unfold ordinary;
         cbn [direct_src_operand int_class]; destruct (integer_immediate _ n); reflexivity. }
    destruct (iv =? 0) eqn:Z.
    + apply Z.eqb_eq in Z. subst iv. assert (Zero : wrap (width h) n = 0).
      { replace n with (- -n) by ring. rewrite <- wrap_opp,(SelectPairForms.zero _ _ I). destruct h; reflexivity. }
      apply (zero rc h a n r dst R Zero); [intuition|emit; now rewrite R,S,I].
    + eapply single; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite R,S,I,Z].
Qed.

Lemma product rc h a n dst p : SelectPairForms.bounded rc -> locate rc (Tmp a) = Some p ->
  covered rc h (Calc Product) (Tmp a) (Const n) dst p (Literal n) /\
  covered rc h (Calc Product) (Const n) (Tmp a) dst (Literal n) p.
Proof.
  intros Bounds A. destruct (integer_immediate h n) as [iv|] eqn:I.
  2: { apply mixed; try assumption; try reflexivity; try solve [intros; exact I]; emit; now rewrite I. }
  cbn [locate] in A. destruct (nm_find a (rc_reg rc)) as [r|] eqn:R.
  - injection A as <-. split; (eapply single; [cbn [triple]; rewrite I; reflexivity|emit; now rewrite I,R]).
  - destruct (slot _ _) as [d|] eqn:S; [|discriminate]. injection A as <-.
    pose proof (Bounds a d S) as Fit. split; (eapply single;
      [cbn [triple]; rewrite Fit,I; reflexivity|emit; rewrite I,R; unfold with_slot; now rewrite S]).
Qed.

(** A product of two literals can leave an immediate in a two-operand
    multiply. The object encoder rejects that particular instruction. *)
Lemma binary rc h t x y dst p q : SelectPairForms.bounded rc -> t <> Calc Opposite ->
  (forall n m, t = Calc Product -> x = Const n -> y = Const m ->
    integer_immediate h n = None -> integer_immediate h m = None) ->
  locate rc x = Some p -> locate rc y = Some q -> covered rc h t x y dst p q.
Proof.
  intros Bounds Bin Both A B. destruct x as [a|n|],y as [b|m|]; try discriminate.
  - now apply temporaries.
  - injection B as <-. destruct t as [|[]]; try contradiction;
      try solve [apply right_literal; [discriminate|discriminate|destruct dst; emit; reflexivity]].
    + exact (proj1 (addition _ h _ m dst _ Bounds A)).
    + now apply subtraction.
    + exact (proj1 (product _ h _ m dst _ Bounds A)).
  - injection A as <-. destruct t as [|[]]; try contradiction;
      try solve [eapply proj2; apply mixed; [exact Bounds|reflexivity|discriminate|exact B|emit; reflexivity|emit; reflexivity]].
    + exact (proj2 (addition _ h _ n dst _ Bounds B)).
    + destruct dst as [d|].
      * destruct (val_uses_hreg rc (Tmp b) d) eqn:U.
        -- apply early; [discriminate|emit; rewrite U; unfold via_count; now rewrite <- app_assoc].
        -- left. apply temporary; [exact Bounds|discriminate|exact B|intros r E; congruence|emit; now rewrite U].
      * left. apply temporary; [exact Bounds|discriminate|exact B|discriminate|emit; reflexivity].
    + exact (proj2 (product _ h _ n dst _ Bounds B)).
  - injection A as <-. injection B as <-. destruct t as [|[]]; try contradiction;
      try solve [apply right_literal; [discriminate|discriminate|destruct dst; emit; reflexivity]].
    destruct (integer_immediate h n) as [iv|] eqn:I.
    + do 3 right. left. unfold binding. apply orb_true_iff. left. apply orb_true_iff. left.
      unfold shortcut. rewrite I. destruct (same_lines _ _) as [|N]; [reflexivity|]. exfalso. apply N. emit; now rewrite I.
    + apply right_literal; [discriminate|intros; now apply (Both n m)|destruct dst; emit; now rewrite I].
Qed.
