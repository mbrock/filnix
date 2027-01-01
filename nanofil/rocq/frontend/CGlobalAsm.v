(** An inline assembly statement takes C expressions as inputs and
    writes its results to C objects. Even an empty template can tie
    an input to an output. We follow both the value and its destination
    until the lowerer emits the store. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerAsm CGlobalTerms
  CLowerGlobals CLowerScope CGlobalState CGlobalFrame CGlobalControl.
From Frontend Require CGlobalEmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Ltac use_call law :=
  lazymatch goal with |- post _ (match ?r with _ => _ end) =>
    let E := fresh "E" in let x := fresh "x" in let u := fresh "u" in
    let C := fresh "C" in let G := fresh "G" in
    destruct r as [x u|] eqn:E; [destruct (law x u E) as [C G]; clear E|apply error]
  end.

Section Assembly.
Variable cb : asm_eval_cb.
Hypothesis callbacks : (forall e c s, result value s (ae_judged_rval cb e c s)) /\
  (forall x c s, result place s (ae_place cb x c s)).
Hypothesis store : forall t v a s, clean v -> clean a -> result any s (store_typed t v a s).

Local Definition tied (p : c_type * term * term) := clean (snd (fst p)) /\ clean (snd p).

Theorem empty_asm o i k g c s : result any s (asm_empty_lowered cb o i k g c s).
Proof.
  destruct callbacks as [Eval Place]. intro G. change (post any (asm_empty_lowered cb o i k g c s)).
  unfold asm_empty_lowered. cbv beta iota zeta.
  destruct g; [apply error|]. destruct (find _ _) as [[]|]; [apply error|apply error|].
  lazymatch goal with |- post _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Out : forall os acc u, Forall place acc -> good u -> post (Forall place) (loop os acc u)) end.
  { induction os as [|[a e] os IH]; intros acc u A U; cbv beta iota zeta.
    - apply ok; [now apply Forall_rev|exact U].
    - lazymatch goal with |- post _ (match ?r with _ => _ end) => destruct r end; [|apply error].
      destruct (elaborate_loc _ _ _) as [[x|]|]; [|apply error|apply error].
      use_call (Place x c u U). destruct x0; repeat match goal with
        | |- post _ (if ?b then _ else _) => destruct b
        | |- post _ (l_err _ _ _) => apply error
        | |- post _ (_ _ _ _) => apply IH; [now constructor|assumption] end. }
  use_call (Out o [] s (Forall_nil _) G).
  rename x into ps, C into Places, u into st, G0 into First.
  lazymatch goal with |- post _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Inputs : forall xs acc v, Forall tied acc -> good v -> post (Forall tied) (loop xs acc v)) end.
  { induction xs as [|[a e] xs IH]; intros acc v A V; cbv beta iota zeta.
    - apply ok; [now apply Forall_rev|exact V].
    - destruct (str_mem _ _).
      + destruct (_ || _).
        * lazymatch goal with |- post _ (match ?r with _ => _ end) => assert (Ty : post any r) end.
          { destruct (String.eqb _ _).
            - destruct (elaborate_loc _ _ _) as [[x|]|]; [|apply error|apply error].
              use_call (Place x c v V). destruct x0; [apply ok; [exact I|assumption]|apply error|apply error].
            - use_call (Eval e c v V). destruct x. apply ok; [exact I|assumption]. }
          lazymatch goal with |- post _ (match ?r with _ => _ end) =>
            destruct r as [ty t|]; [destruct (Ty ty t eq_refl) as [_ Good]|apply error] end.
          destruct (_ && _); [now apply IH|apply error].
        * destruct (negb _); [apply error|]. use_call (Eval e c v V). destruct x.
          destruct (_ || _); [destruct (float_type _)|destruct (_ || _)]; try apply error; now apply IH.
      + destruct (parse_dec_Z _) as [n|]; [|apply error].
        destruct (nth_error o _) as [[oc expr]|]; [|apply error].
        destruct (nth_error ps _) as [[addr t| |]|] eqn:N; try apply error.
        destruct (str_mem _ _); [|apply error]. use_call (Eval e c v V). destruct x.
        destruct (_ && _); [|apply error]. apply IH; [|assumption]. constructor; [|exact A].
        split; [exact C|]. exact (proj1 (Forall_forall _ _) Places _ (nth_error_In _ _ N)). }
  use_call (Inputs i [] st (Forall_nil _) First).
  clear Inputs. revert u G0. induction C as [|[[t a] d] ts [A D] T IH]; intros u U; cbv beta iota zeta.
  - apply ok; [exact I|exact U].
  - use_call (store t a d u A D U). now apply IH.
Qed.

Hypothesis read_place : forall p c s, place p -> result value s (place_read p c s).
Hypothesis convert : forall v t s, value v -> result value s (convert_val v t s).
Hypothesis binary : forall o x y c s, value x -> value y -> result value s (binary_op o x y c s).
Hypothesis write_place : forall p v c s, place p -> value v -> result value s (place_write p v c s).

Local Definition values {A} (xs : list (A * c_val)) := Forall (fun p => value (snd p)) xs.
Local Lemma found {A B} (P : B -> Prop) (xs : list (A * B)) test a b :
  Forall (fun p => P (snd p)) xs -> find test xs = Some (a,b) -> P b.
Proof. intros F E. exact (proj1 (Forall_forall _ _) F _ (proj1 (find_some _ _ E))). Qed.

(** A register may supply an input and receive an output. We retain
    the old values as well as the fresh [[temporary|temporaries]], since
    the instruction need not write every output that the C code names. *)
Lemma fixed m o rs i regs c s : result any s (asm_fixed_lowered cb m o rs i regs c s).
Proof.
  destruct callbacks as [Eval Place]. intro G. change (post any (asm_fixed_lowered cb m o rs i regs c s)).
  unfold asm_fixed_lowered. cbv beta iota zeta.
  lazymatch goal with |- post _ (match ?loop _ _ _ _ _ with _ => _ end) =>
    assert (Out : forall os names ps vs u, Forall place ps -> values vs -> good u ->
      post (fun p => Forall place (fst p) /\ values (snd p)) (loop os names ps vs u)) end.
  { induction os as [|[a e] os IH]; intros names ps vs u A B U; cbv beta iota zeta.
    - apply ok; [split; now apply Forall_rev|exact U].
    - destruct names as [|r rr]; [apply ok; [split; now apply Forall_rev|exact U]|].
      destruct (elaborate_loc _ _ _) as [[y|]|]; [|apply error|apply error].
      use_call (Place y c u U). destruct (str_starts_with _ _).
      + use_call (read_place x c u0 C G0). apply IH; [now constructor|now constructor|assumption].
      + apply IH; [now constructor|exact B|assumption]. }
  use_call (Out o rs [] [] s (Forall_nil _) (Forall_nil _) G).
  destruct x as [ps vs]. destruct C as [Places Plus]. cbn [fst snd] in Places,Plus.
  rename u into st, G0 into First. cbv beta iota zeta.
  lazymatch goal with |- post _ (match ?loop _ _ _ _ _ with _ => _ end) =>
    assert (Inputs : forall xs names ins ties v, values ins -> values ties -> good v ->
      post (fun p => values (fst p) /\ values (snd p)) (loop xs names ins ties v)) end.
  { induction xs as [|[a e] xs IH]; intros names ins ties v A B V; cbv beta iota zeta.
    - apply ok; [split; now apply Forall_rev|exact V].
    - destruct names as [|r rr]; [apply ok; [split; now apply Forall_rev|exact V]|].
      use_call (Eval e c v V). destruct r; [apply IH; [now constructor|exact B|assumption]|].
      lazymatch goal with |- post _ (match ?r with _ => _ end) => assert (Tie : post value r) end.
      { destruct (nth_error _ _), x; repeat match goal with
        | |- post _ (LOk _ _) => apply ok; assumption
        | |- post _ (convert_val _ _ _) => exact (convert _ _ _ C G0)
        | |- post _ (match ?r with _ => _ end) => destruct r end. }
      lazymatch goal with |- post _ (match ?r with _ => _ end) =>
        destruct r as [y t|]; [destruct (Tie y t eq_refl) as [Y T]|apply error] end.
      apply IH; [now constructor|now constructor|assumption]. }
  use_call (Inputs i regs [] [] st (Forall_nil _) (Forall_nil _) First).
  destruct x as [ins ties]. destruct C as [Ins Ties]. cbn [fst snd] in Ins,Ties.
  rename u into st2, G0 into Second. cbv beta iota zeta.
  lazymatch goal with |- post _ (match ?r with _ => _ end) => destruct r as [reads writes] end.
  cbv beta iota zeta.
  assert (All : values (vs ++ ins)) by (apply Forall_app; now split).
  lazymatch goal with |- post _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Reads : forall xs acc w, Forall clean acc -> good w -> post (Forall clean) (loop xs acc w)) end.
  { induction xs as [|r xs IH]; intros acc w A W; cbv beta iota zeta.
    - apply ok; [now apply Forall_rev|exact W].
    - destruct (find _ _) as [[key v]|] eqn:F; [|apply IH; [unfold ir_edge,ir_const; assemble|exact W]].
      pose proof (found value _ _ _ _ All F) as V. use_call (convert v TUInt w V W).
      destruct x as [t ty]. cbn [value] in C.
      assert (Copy : clean (fst (l_let "w" (TAtom "copy") [t] u)) /\ good (snd (l_let "w" (TAtom "copy") [t] u))).
      { destruct (CGlobalEmit.let_value "w" (TAtom "copy") [t] u (proj1 G0) (symbol _) (Forall_cons _ C (Forall_nil _))) as [D B].
        split; [exact D|split; [exact B|]]. unfold safe,operands. rewrite let_scope. exact (proj2 G0). }
      lazymatch goal with |- post _ (match ?r with _ => _ end) =>
        assert (Read : clean (fst r) /\ good (snd r)) end.
      { destruct t as [| |fn [|z [|z' zs]]|], v; repeat match goal with
        | |- clean (fst (match ?b with _ => _ end)) /\ _ => destruct b
        | |- _ => solve [exact Copy|now split] end. }
      lazymatch goal with |- post _ (match ?r with _ => _ end) => destruct r as [d next] end.
      destruct Read as [D N]. cbn [fst] in D. apply IH; [unfold ir_edge; assemble|exact N]. }
  use_call (Reads reads [] st2 (Forall_nil _) Second).
  rename x into args, C into Args, u into st3, G0 into Third. cbv beta iota zeta.
  lazymatch goal with |- post _ (match fold_left ?step _ _ with _ => _ end) =>
    assert (Names : forall xs acc st, Forall (fun p => clean (snd p)) acc -> good st ->
      Forall (fun p => clean (snd p)) (fst (fold_left step xs (acc,st))) /\ good (snd (fold_left step xs (acc,st)))) end.
  { induction xs as [|r xs IH]; intros acc u A U; [now split|].
    cbn [fold_left l_fresh]. apply IH; [constructor; [apply temporary|exact A]|exact U]. }
  specialize (Names (filter (fun r => str_mem r rs) writes) [] st3 (Forall_nil _) Third).
  destruct (fold_left _ _ _) as [outs st4] eqn:Fresh in Names. rewrite Fresh. cbv beta iota zeta.
  destruct Names as [Names Fourth]. cbn [fst] in Names. cbn [snd] in Fourth.
  apply Forall_rev in Names.
  lazymatch goal with |- post _ (?loop _ _ _ _) =>
    assert (Stores : forall names n places st, Forall place places -> good st -> post any (loop n names places st)) end.
  { induction names as [|r names IH]; intros n places u P U; cbv beta iota zeta.
    - apply ok; [exact I|exact U].
    - destruct places as [|p rest]; [apply ok; [exact I|exact U]|]. inversion P as [|? ? A Tail]; subst.
      lazymatch goal with |- post _ (match ?r with _ => _ end) => assert (Write : post value r) end.
      { lazymatch goal with |- post _ (if _ then _ else convert_val ?v _ _) =>
          remember v as old eqn:E; assert (Old : value old) end.
        { subst old. destruct (find _ (rev outs)) as [[k t]|] eqn:H; [exact (found clean _ _ _ _ Names H)|].
          destruct (find _ vs) as [[k v]|] eqn:J; [exact (found value _ _ _ _ Plus J)|].
          destruct (find _ ties) as [[k v]|] eqn:K; [exact (found value _ _ _ _ Ties K)|].
          cbn [value]. unfold ir_const. assemble. }
        destruct (c_type_eqb _ _); [|exact (convert _ _ _ Old U)].
        assert (One : value (CVal (ir_const 1) TInt)) by (cbn [value]; unfold ir_const; assemble).
        use_call (binary BAnd _ _ c u Old One U). exact (convert _ _ _ C G0). }
      lazymatch goal with |- post _ (match ?r with _ => _ end) =>
        destruct r as [y t|]; [destruct (Write y t eq_refl) as [Y T]|apply error] end.
      use_call (write_place p y c t A Y T). now apply IH. }
  apply Stores; [exact Places|]. destruct (String.eqb m "mfence"); split;
    try (unfold safe,operands; rewrite CLowerScope.emit; exact (proj2 Fourth)).
  - apply CGlobalEmit.emit; [exact (proj1 Fourth)|constructor].
  - apply CGlobalEmit.emit; [exact (proj1 Fourth)|]. unfold ir_asm_fixed.
    assert (Edges : Forall clean (map (fun p => ir_edge (TAtom (fst p)) (snd p)) (rev outs))).
    { apply Forall_map. eapply Forall_impl; [|exact Names]. intros p H. unfold ir_edge. assemble. }
    assemble.
Qed.

(** When the runtime must report an unsupported instruction, the
    lowerer evaluates the operands for their side effects. It then
    refers to the diagnostic string and the error handler by name. *)
Theorem asm t o i k g c s : result any s (asm_stmt_lowered cb t o i k g c s).
Proof.
  pose proof fixed as Fixed. destruct callbacks as [Eval Place]. intro G.
  change (post any (asm_stmt_lowered cb t o i k g c s)). unfold asm_stmt_lowered. cbv beta iota zeta.
  lazymatch goal with |- post _ (match ?r with _ => _ end) => destruct r as [outs|] end; [|apply error].
  lazymatch goal with |- post _ (match ?r with _ => _ end) => destruct r as [ins|] end; [|apply error].
  destruct (asm_runtime_reason _ _ _ _ _).
  - unfold l_new_literal. destruct (new_literal_g _ _ _) as [[sym env] lg]. cbv beta iota zeta.
    lazymatch goal with |- post _ (match ?loop _ _ _ with _ => _ end) =>
      assert (Effects : forall os ks st, good st -> post any (loop os ks st)) end.
    { induction os as [|[a e] os IH]; intros ks st S; cbv beta iota zeta.
      - apply ok; [exact I|exact S].
      - destruct ks as [|[kind nm] ks]; [apply ok; [exact I|exact S]|].
        destruct (_ || _).
        + destruct (elaborate_loc _ _ _) as [[y|]|]; [|apply error|apply error].
          use_call (Place y c st S). now apply IH.
        + use_call (Eval e c st S). now apply IH. }
    use_call (Effects o outs (set_fs_globals lg (set_fs_env env s)) G).
    use_call (Effects i ins u G0).
    pose proof (CGlobalEmit.let_value "p" (TAtom "copy") [ir_global sym] u0
      (proj1 G1) (symbol _) (Forall_cons _ (global_name _) (Forall_nil _))) as D.
    pose proof (let_scope "p" (TAtom "copy") [ir_global sym] u0) as Scope.
    destruct (l_let _ _ _ _) as [addr next]. destruct D as [A B]. cbn [fst] in A. cbn [snd] in Scope.
    apply ok; [exact I|]. split.
    + apply CGlobalEmit.emit; [exact B|]. unfold ir_call. pose proof (global_name "zsafety_error").
      pose proof (argument "p" addr A). assemble.
    + unfold safe,operands. rewrite CLowerScope.emit,Scope. exact (proj2 G1).
  - destruct (negb g); [|apply error]. destruct (asm_fixed_form _ _ _ _ _ _ _) as [[[m rs] regs]|];
      [exact (Fixed m o rs i regs c s G)|apply error].
Qed.
End Assembly.
