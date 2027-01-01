(** A conversion can keep its operand, emit an instruction or build an
    object in a local slot. In each case every global reference must
    still name a symbol, both in the result and in the emitted code. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CGlobalTerms CLowerGlobals
  CLowerScope CGlobalState CGlobalFrame.
From Frontend Require CGlobalEmit CGlobalParams CScopeMemory CGlobalMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Some helpers return a pair directly. Others can report an error,
    in which case the caller has no result or state to inspect. *)
Definition pair (p : term * c_func_st) := clean (fst p) /\ good (snd p).
Definition post {A} (Q : A -> Prop) (r : l_res A) := forall x u, r = LOk x u -> Q x /\ good u.
Lemma ok {A} (Q : A -> Prop) x s : Q x -> good s -> post Q (LOk x s).
Proof. intros V G y u [= <- <-]. now split. Qed.
Lemma error {A} (Q : A -> Prop) m : post Q (LErr m).
Proof. intros x u E. discriminate. Qed.
Lemma use_result {A} (Q : A -> Prop) s r : result Q s r -> good s -> post Q r.
Proof. exact (fun R G => R G). Qed.

Lemma put k op args s : good s -> clean op -> Forall clean args -> pair (l_let k op args s).
Proof.
  intros [B S] O A. destruct (CGlobalEmit.let_value k _ _ _ B O A) as [X U].
  split; [exact X|split; [exact U|]]. unfold safe,operands. now rewrite let_scope.
Qed.
Lemma offset a i s : good s -> clean a -> pair (l_offset a i s).
Proof.
  intros [B S] V. destruct (CGlobalEmit.offset _ i _ B V) as [X U].
  split; [exact X|split; [exact U|]]. unfold safe,operands. now rewrite CLowerScope.offset.
Qed.
Lemma slot t s : result clean s (l_local_slot t s).
Proof.
  apply lift; [apply CScopeMemory.temporary|]. intros [B _]. exact (CGlobalParams.slot t 1 s B).
Qed.

(** Reading a vector gives one clean operand per lane. Storing it
    consumes that same list and leaves only the new state to check. *)
Lemma typed t a c s : clean a -> result clean s (load_typed t a c s).
Proof. intro A. apply lift; [apply CScopeMemory.typed|]. intros [B _]. exact (CGlobalMemory.typed t a c s B A). Qed.
Lemma store t v a s : clean v -> clean a -> result any s (store_typed t v a s).
Proof.
  intros V A. apply lift; [apply CScopeMemory.store|]. intros [B _] x u E.
  exact (conj I (CGlobalMemory.store t v a s B V A x u E)).
Qed.
Lemma lanes_read t a c s : clean a -> result (Forall clean) s (lanes_loaded t a c s).
Proof.
  intro A. apply lift; [apply CScopeMemory.lanes_read|]. intros [B _]. exact (CGlobalMemory.lanes_read t a c s B A).
Qed.
Lemma lanes_write t a i xs s : clean a -> Forall clean xs -> result any s (lanes_stored t a i xs s).
Proof.
  intros A X. apply lift; [apply CScopeMemory.lanes_write|]. intros [B _] x u E.
  exact (conj I (CGlobalMemory.lanes_write t a i xs s B A X x u E)).
Qed.

Lemma dynamic name : clean (dyn_str_to_term name).
Proof.
  unfold dyn_str_to_term. destruct (strip_prefix _ _); [destruct (parse_dec_Z _)|];
    unfold ir_const,ir_tmp; assemble.
Qed.
Lemma repeated n x : clean x -> Forall clean (z_repeat n x).
Proof. intro X. apply Forall_forall. intros y H. now rewrite (repeat_spec _ _ _ H). Qed.

(** At a successful call we retain the property of the returned operand
    and the invariant of the new state. When we split a complex number,
    we retain a separate fact for each component. *)
Definition components (p : c_val * c_val) := value (fst p) /\ value (snd p).
Definition separated (p : c_val * option c_val) :=
  value (fst p) /\ match snd p with Some v => value v | None => True end.

Ltac inputs :=
  cbn [fst snd value components separated] in *;
  repeat first [assumption | apply dynamic | apply repeated | solve [intros; discriminate] |
    match goal with |- clean (match ?r with _ => _ end) => destruct r end | constructor].

Ltac begin_result := lazymatch goal with |- result ?Q _ ?r =>
  let G := fresh "G" in intro G; change (post Q r) end.

Ltac step_case r :=
  let T := type of r in let K := fresh "K" in let H := fresh "H" in
  let v := fresh "v" in let u := fresh "u" in let G := fresh "G" in
  lazymatch T with
  | l_res ?A =>
    let Q := lazymatch A with
      | term => constr:(clean) | c_val => constr:(value) | unit => constr:(@any unit)
      | (c_val * c_val)%type => constr:(components) | list term => constr:(Forall clean)
      | (c_val * option c_val)%type => constr:(separated) end in
    assert (K : post Q r); [|revert K; case r;
      [intros v u H; destruct (H v u eq_refl) as [K G]; clear H;
        lazymatch A with
        | (c_val * _)%type => destruct v; destruct K; cbn [fst snd] in *
        | _ => idtac end|intros]]
  | (term * c_func_st)%type => assert (K : pair r); [|revert K; case r;
      intros v u [K G]; cbn [fst] in K; cbn [snd] in G]
  | _ => destruct r
  end.

Create HintDb math_steps discriminated.
#[local] Hint Resolve slot typed store lanes_read lanes_write : math_steps.
#[local] Hint Extern 1 (clean _) => solve [inputs] : math_steps.
#[local] Hint Extern 1 (value _) => solve [inputs] : math_steps.
#[local] Hint Extern 1 (Forall clean _) => solve [inputs] : math_steps.
Ltac walk :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- post _ (LOk _ _) => apply ok; [inputs|assumption]
  | |- post _ (LErr _) => apply error
  | |- post _ (l_err _ _ _) => apply error
  | |- pair (_,_) => split; [inputs|cbn [snd]; assumption]
  | |- pair (l_let _ _ _ _) => apply put; [assumption|inputs|inputs]
  | |- pair (l_offset _ _ _) => apply offset; [assumption|inputs]
  | |- ?P (match ?r with _ => _ end) => step_case r; walk
  | |- post ?Q (?fn ?s) => apply (use_result Q s); [eauto 3 with math_steps|assumption]
  | |- pair _ => eauto 3 with math_steps
  end.

Lemma product x y s : clean x -> clean y -> good s -> pair (l_product x y s).
Proof. intros. unfold l_product. walk. Qed.
Lemma integer a b v s : clean v -> good s -> pair (int_convert a b v s).
Proof. intros. unfold int_convert. walk. Qed.
Lemma truth v c s : value v -> result clean s (truth_val v c s).
Proof. intro V. begin_result. unfold truth_val. walk. Qed.
#[local] Hint Resolve product integer truth : math_steps.

Lemma dimensions n : forall t c s, result clean s (extent_aux n t c s).
Proof.
  induction n; intros t c s; begin_result; cbn [extent_aux]; walk.
Qed.
Lemma size t c s : result clean s (extent t c s).
Proof. apply dimensions. Qed.
Lemma parts v c s : value v -> result components s (cx_parts v c s).
Proof. intro V. begin_result. unfold cx_parts. walk. Qed.
#[local] Hint Resolve size parts : math_steps.

(** Pointer arithmetic scales the index by the size of an element.
    A variable length array can supply that size at run time. *)
Lemma difference a b t c s : value a -> value b -> result value s (ptr_diff a b t c s).
Proof. intros A B. begin_result. unfold ptr_diff. walk. Qed.
Lemma addition o a t i conv c s : (forall v ty u, value v -> result value u (conv v ty u)) ->
  value a -> value i -> result value s (ptr_offset o a t i conv c s).
Proof. intros C A I. begin_result. unfold ptr_offset. walk. Qed.
#[local] Hint Resolve difference addition : math_steps.

(** Each lane contributes a clean operand to the accumulator. The
    binary loop can stop as soon as either input runs out of lanes. *)
#[local] Hint Resolve Forall_rev Forall_cons Forall_nil : math_steps.
#[local] Hint Extern 1 (result (Forall clean) ?s (?loop ?xs ?ys (@nil term) ?s)) =>
  let L := fresh "L" in let us := fresh "us" in
  assert (L : forall us vs acc t, Forall clean us -> Forall clean vs -> Forall clean acc ->
    result (Forall clean) t (loop us vs acc t));
  [intros us vs acc t First; revert vs acc t; induction First; intros vs acc t Second Acc; destruct Second;
    begin_result; walk; try (now apply Forall_rev) | apply L; inputs] : math_steps.
#[local] Hint Extern 1 (result (Forall clean) ?s (?loop ?xs (@nil term) ?s)) =>
  let L := fresh "L" in let us := fresh "us" in
  assert (L : forall us acc t, Forall clean us -> Forall clean acc -> result (Forall clean) t (loop us acc t));
  [intros us acc t First; revert acc t; induction First; intros acc t Acc;
    begin_result; walk; try (now apply Forall_rev) | apply L; inputs] : math_steps.

Definition conversions n := forall v t s, value v -> result value s (convert_f n v t s).
Definition complex_ops n := forall t x y s, value x -> value y -> result value s (cx_made_f n t x y s).
Definition unary_ops n := forall o v c s, value v -> result value s (unary_f n o v c s).
Definition binary_ops n := forall o x y c s, value x -> value y -> result value s (binary_f n o x y c s).

(** The scalar fallback occurs under several destination types. We
    check it once, including the case where constant folding returns
    a literal without emitting an instruction. *)
Lemma next_conversion n : conversions n -> complex_ops n -> binary_ops n -> conversions (S n).
Proof.
  unfold conversions,complex_ops,binary_ops. intros C X B [v t] ty s V. begin_result.
  cbn [convert_f]. cbv beta iota zeta.
  match goal with |- context [match ?e with Some x => LOk x s | None => ?body end] =>
    assert (K : post value body); [walk|];
    assert (D : match e with Some x => value x | None => True end);
    [repeat match goal with |- match (match ?r with _ => _ end) with _ => _ end => destruct r end; inputs|
     revert K D; case body; [intros a u H; destruct (H a u eq_refl); clear H|intros m H];
     case e; intros]
  end.
  all: walk.
Qed.
Lemma next_complex n : conversions n -> complex_ops (S n).
Proof.
  unfold conversions,complex_ops. intros C t x y s A B. begin_result. cbn [cx_made_f]. walk.
Qed.
Lemma next_unary n : conversions n -> complex_ops n -> unary_ops n -> unary_ops (S n).
Proof.
  unfold conversions,complex_ops,unary_ops. intros C X U o v c s V. begin_result. cbn [unary_f]. walk.
Qed.
Lemma next_binary n : conversions n -> complex_ops n -> unary_ops n -> binary_ops n -> binary_ops (S n).
Proof.
  unfold conversions,complex_ops,unary_ops,binary_ops. intros C X U B o x y c s A D.
  begin_result. cbn [binary_f]. walk.
Qed.

(** Conversions call arithmetic on complex components, and arithmetic
    converts its operands. Each call spends one unit of fuel, so the
    four claims at the preceding depth suffice for the next step. *)
Theorem arithmetic n : conversions n /\ complex_ops n /\ unary_ops n /\ binary_ops n.
Proof.
  induction n as [|n [C [X [U B]]]].
  - unfold conversions,complex_ops,unary_ops,binary_ops,result.
    refine (conj _ (conj _ (conj _ _))); intros; discriminate.
  - exact (conj (next_conversion n C X B) (conj (next_complex n C)
      (conj (next_unary n C X U) (next_binary n C X U B)))).
Qed.
Lemma conversion n : conversions n.
Proof. exact (proj1 (arithmetic n)). Qed.
Lemma complex_f n : complex_ops n.
Proof. exact (proj1 (proj2 (arithmetic n))). Qed.
Lemma unary_f_clean n : unary_ops n.
Proof. exact (proj1 (proj2 (proj2 (arithmetic n)))). Qed.
Lemma binary_f_clean n : binary_ops n.
Proof. exact (proj2 (proj2 (proj2 (arithmetic n)))). Qed.

(** The expression lowerer starts each operation with [op_fuel].
    An assignment first checks the destination type and can then
    reuse the operand of a structure or union without a conversion. *)
Lemma convert v t s : value v -> result value s (convert_val v t s).
Proof. exact (conversion op_fuel v t s). Qed.
Lemma complex t x y s : value x -> value y -> result value s (cx_made t x y s).
Proof. exact (complex_f op_fuel t x y s). Qed.
Lemma unary o v c s : value v -> result value s (unary_op o v c s).
Proof. exact (unary_f_clean op_fuel o v c s). Qed.
Lemma binary o x y c s : value x -> value y -> result value s (binary_op o x y c s).
Proof. exact (binary_f_clean op_fuel o x y c s). Qed.
Lemma pointer v t i c s : value v -> value i -> result value s (ptr_offset BAdd v t i convert_val c s).
Proof. apply addition. exact convert. Qed.
#[local] Hint Resolve convert : math_steps.
Lemma converted v t s : value v -> result value s (converted_val v t s).
Proof. intro V. begin_result. unfold converted_val. walk. Qed.
Lemma assign e v t l s : value v -> result value s (assign_convert e v t l s).
Proof.
  intro V. unfold assign_convert. destruct (assigned _ _ _ _); [now apply converted|begin_result; apply error].
Qed.
