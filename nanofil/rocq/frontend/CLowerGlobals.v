(** C gives every global object and function a string name. A call
    can pass an operand straight to the callee without first copying
    or storing it. We follow the operand through argument conversion,
    register-sized pieces and padding. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require IrTerm.
From Opt Require Inline.
From Frontend Require Import CAst CTypeAst CTypes CLowerState CLowerBuiltins CLower CKeys CGlobalTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma global_name s : clean (ir_global s).
Proof. constructor; [intros _ n [= <-]; reflexivity|reflexivity|assemble]. Qed.

Lemma temporary s : clean (ir_tmp s).
Proof. unfold ir_tmp. assemble. Qed.

Lemma binding b st p next : binding_obj b st = Some (p,next) ->
  match p with PLv v _ | PFn v _ | PBits v _ _ _ => clean v end.
Proof.
  destruct b as [| |[]| |]; try discriminate; intros [= <- _];
    first [apply global_name|apply temporary].
Qed.

Lemma argument k v : clean v -> clean (ir_arg k v).
Proof. intro C. unfold ir_arg. assemble. Qed.

Lemma direct s k : clean (ir_arg k (ir_global s)).
Proof. apply argument,global_name. Qed.

Definition padded i := match i with PITerm v => clean v | PIPad16 => True end.

Lemma padding xs n acc : Forall padded xs -> Forall clean acc -> Forall clean (pad_args_aux xs n acc).
Proof.
  revert n acc. induction xs as [|[] xs IH]; intros n acc H A; cbn [pad_args_aux].
  - now apply Forall_rev.
  - inversion H; subst. destruct (Z.eqb _ _); apply IH; try assumption.
    constructor; [apply argument; unfold ir_const; assemble|assumption].
  - inversion H; subst. apply IH; [assumption|now constructor].
Qed.

(** Each aggregate word comes from a load, a shift or an inclusive
    or. These operations return fresh temporaries, even if the
    source address itself refers to a global. *)
Lemma words ebs addr st ws next : load_words ebs addr st = (ws,next) -> Forall clean ws.
Proof.
  unfold load_words. match goal with |- (let (_,_) := fold_left ?step _ _ in _) = _ -> _ =>
    assert (Step : forall eb acc s, Forall clean acc -> Forall clean (fst (step (acc,s) eb))) end.
  { intros eb acc s A. cbn beta iota zeta. destruct (l_offset _ _ _) as [p s1].
    destruct (_ || _); [constructor; [apply temporary|exact A]|].
    match goal with |- context [fold_left ?piece ?parts (None,?start)] =>
      assert (Pieces : forall cs cur u, (forall t, cur = Some t -> clean t) ->
        forall t, fst (fold_left piece cs (cur,u)) = Some t -> clean t) end.
    { induction cs as [|c cs IH]; intros cur u C; [exact C|]. cbn [fold_left].
      destruct (l_offset _ _ _) as [q s2]. destruct (Z.eqb _ _),cur;
        apply IH; intros result [= <-]; apply temporary. }
    specialize (Pieces (split_pieces (eb_bytes eb)) None s1 ltac:(discriminate)).
    destruct (fold_left _ _ _) as [[w|] s2]; constructor; try assumption.
    - exact (Pieces w eq_refl).
    - unfold ir_const. assemble. }
  match goal with |- (let (_,_) := fold_left ?step _ _ in _) = _ -> _ =>
    assert (All : forall es acc s, Forall clean acc -> Forall clean (fst (fold_left step es (acc,s)))) end.
  { induction es as [|eb es IH]; intros acc s A; [exact A|]. cbn [fold_left].
    specialize (Step eb acc s A). match type of Step with Forall _ (fst ?out) => destruct out end; now apply IH. }
  specialize (All ebs [] st (Forall_nil _)). destruct (fold_left _ _ _) as [out u].
  intros [= <- _]. now apply Forall_rev.
Qed.

Lemma aggregate ty env ebs addr st ws next : load_words ebs addr st = (ws,next) ->
  Forall padded (pad16_mark ty env (map (fun p => ir_arg (eb_class (fst p)) (snd p)) (combine ebs ws))).
Proof.
  intro E. pose proof (words _ _ _ _ _ E) as W. clear E.
  unfold pad16_mark. destruct (x87_type _ _); [constructor; [exact I|]|];
    rewrite !Forall_map; apply Forall_forall; intros [eb v] H; apply argument.
  all: eapply Forall_forall; [exact W|eapply in_combine_r; exact H].
Qed.

(** A scalar can pass through unchanged, including a pointer passed
    in the variadic part of a call. Only the expression evaluator and
    the two scalar conversions supply values in these cases. *)
Definition returns_clean (r : l_res c_val) := forall v ty s, r = LOk (CVal v ty) s -> clean v.

Lemma arguments fuel xs ps ctx st args next :
  (forall x s, In x xs -> returns_clean (lower_f fuel x ctx s)) ->
  (forall v ty t s, clean v -> returns_clean (converted_val (CVal v ty) t s)) ->
  (forall v ty s, clean v -> returns_clean (convert_val (CVal v ty) (default_promotion ty) s)) ->
  call_args_f (S fuel) xs ps ctx st = LOk args next -> Forall padded args.
Proof.
  revert ps st args next. induction xs as [|x xs IH]; intros ps st args next Eval Fixed Promote E.
  - injection E as <- _. constructor.
  - assert (Tail : forall ps st args next,
      call_args_f (S fuel) xs ps ctx st = LOk args next -> Forall padded args).
    { intros. eapply IH; [intros; apply Eval; now right|exact Fixed|exact Promote|eassumption]. }
    clear IH. specialize (Eval x st (or_introl eq_refl)).
    cbn [call_args_f] in E.
    match type of E with context [?loop xs] =>
      change (forall ps st args next, loop xs ps st = LOk args next -> Forall padded args) in Tail;
      set (go := loop xs) in E,Tail; clearbody go end.
    destruct ps as [|ty ps].
    + destruct (lower_f _ _ _ _) as [[v t] s|] eqn:Lower in E; [|discriminate].
      pose proof (Eval _ _ _ Lower) as C.
      destruct (is_abi_memory _) in E.
      * destruct (abi_source _ _ _) in E; [|discriminate]. destruct (holds_vec _ _) in E; [discriminate|].
        destruct (variadic_words _ _ _) in E; [|discriminate]. destruct (load_words _ _ _) eqn:W in E.
        match type of E with (match ?run with _ => _ end) = _ => destruct run eqn:Rest in E; [|discriminate] end.
        injection E as <- _. apply Forall_app. split; [eapply aggregate; exact W|eapply Tail; exact Rest].
      * match type of E with (match ?run with _ => _ end) = _ => destruct run as [[w u] s2|] eqn:Arg in E; [|discriminate] end.
        assert (Value : clean w).
        { destruct (arithmetic_type _) in Arg.
          - destruct (convert_val _ _ _) as [[a b] sc|] eqn:Conv in Arg; [|discriminate].
            injection Arg as <- _ _. exact (Promote _ _ _ C _ _ _ Conv).
          - destruct t; try discriminate. injection Arg as <- _ _. exact C. }
        destruct (type_class _) in E; [|discriminate].
        match type of E with (match ?run with _ => _ end) = _ => destruct run eqn:Rest in E; [|discriminate] end.
        injection E as <- _. constructor; [now apply argument|eapply Tail; exact Rest].
    + destruct ty; try discriminate.
      all: destruct (is_abi_memory _) in E.
      all: destruct (lower_f _ _ _ _) as [[v0 ty0] s1|] eqn:L in E; try discriminate.
      all: try solve [destruct (converted_val _ _ _) as [[val resultty] s2|] eqn:R in E; [|discriminate];
        destruct (type_class _) in E; [|discriminate];
        match type of E with (match ?run with _ => _ end) = _ => destruct run eqn:Rest in E; [|discriminate] end;
        injection E as <- _; constructor; [apply argument; exact (Fixed _ _ _ _ (Eval _ _ _ L) _ _ _ R)|eapply Tail; exact Rest]].
      all: match type of E with (match ?run with _ => _ end) = _ => destruct run in E; [|discriminate] end;
        destruct (abi_source _ _ _) in E; try discriminate.
      all: destruct (arg_words _ _ _) in E; try discriminate.
      all: destruct (load_words _ _ _) eqn:W in E;
        match type of E with (match ?run with _ => _ end) = _ => destruct run eqn:Rest in E; [|discriminate] end;
        injection E as <- _; apply Forall_app; split; [eapply aggregate; exact W|eapply Tail; exact Rest].
Qed.

(** Recording the source name for a store or load changes the
    debugging information. The instruction list gains just the new
    instruction, including when the emitter opens a fresh block. *)
Definition pending st := Forall clean (map snd (fs_insts st)).

Lemma emit i st : pending (l_emit i st) <-> clean i /\ pending st.
Proof.
  assert (Names : forall s, fs_insts (l_stored_name i s) = fs_insts s).
  { intro s. unfold l_stored_name.
    repeat match goal with |- fs_insts (match ?v with _ => _ end) = _ => destruct v; try reflexivity end.
    all: unfold l_name_value;
      repeat match goal with |- fs_insts (match ?v with _ => _ end) = _ => destruct v; try reflexivity end. }
  unfold pending,l_emit. cbn [fs_insts map]. rewrite Names,Forall_cons_iff.
  unfold l_ensure_live. destruct (fs_cur st); reflexivity.
Qed.

Lemma copied_global st sym : pending st -> pending (snd (l_let "p" (TAtom "copy") [ir_global sym] st)).
Proof.
  intro P. unfold l_let,l_fresh. cbn [snd]. apply emit. split; [|exact P].
  unfold ir_let. pose proof (global_name sym). unfold ir_tmp. assemble.
Qed.

(** The inliner copies a direct argument into a parameter. Its name
    guarantee follows from the same argument list that lowering emits. *)
Theorem call_and_copies fuel xs ps ctx st args next n res callee params :
  (forall x s, In x xs -> returns_clean (lower_f fuel x ctx s)) ->
  (forall v ty t s, clean v -> returns_clean (converted_val (CVal v ty) t s)) ->
  (forall v ty s, clean v -> returns_clean (convert_val (CVal v ty) (default_promotion ty) s)) ->
  call_args_f (S fuel) xs ps ctx st = LOk args next ->
  clean res -> clean callee -> Forall clean params ->
  let actual := pad_args_aux args n [] in
  clean (ir_call res callee actual) /\
  forall copies, Inline.make_param_copies params actual = Some copies -> Forall clean copies.
Proof.
  intros Eval Fixed Promote E R C P actual.
  assert (A : Forall clean actual) by (apply padding; [eapply arguments; eassumption|constructor]).
  split.
  - unfold ir_call. apply compound; [discriminate|reflexivity|]. constructor; [exact R|]. constructor; [exact C|]. constructor; [now apply sequence|constructor].
  - intros copies Map. exact (CGlobalTerms.param_copies _ _ _ P A Map).
Qed.

(** The variadic cursor is already an IR operand when the builtin
    reads it. An invariant on the evaluator alone cannot protect this
    store. Function entry supplies the cursor as a temporary. *)
Lemma cursor_entry ret_ty tys hidden params st :
  ls_va_args (fs_lscope (variadic_entry true ret_ty tys hidden params st)) = Some (ir_tmp "va_args").
Proof.
  unfold variadic_entry,l_emit,l_ensure_live. cbn [set_fs_lscope fs_cur]. destruct (fs_cur st); reflexivity.
Qed.

Lemma cursor_store cb a b ctx st cursor p ty s :
  ls_va_args (fs_lscope st) = Some cursor -> be_rval cb a ctx st = LOk (CVal p ty) s ->
  exists result next i rest, lower_builtin cb "__builtin_va_start" [a;b] ctx st = LOk result next /\
    map snd (fs_insts next) = i :: rest /\ (clean i <-> clean cursor /\ clean p).
Proof.
  intros Cursor Arg. unfold lower_builtin. cbn [String.eqb Ascii.eqb Bool.eqb andb].
  rewrite Cursor,Arg. do 2 eexists.
  exists (ir_store "p" cursor p). eexists. split; [reflexivity|]. split; [reflexivity|].
  unfold ir_store. split; [intro H; unpack; auto|intros []; assemble].
Qed.

Example arbitrary_scope st a b ctx :
  let cursor := IrTerm.enc_value (Global (Term.TInt 7)) in
  let s := set_fs_lscope (mkCLowerScope [] [] (ls_cleanup_at empty_lower_scope) [] (Some cursor) None) st in
  let cb := mkBuiltinEvalCb (fun _ _ u => LOk (CVal (ir_tmp "dest") (TPtr TVoid)) u) in
  exists result next i rest, lower_builtin cb "__builtin_va_start" [a;b] ctx s = LOk result next /\
    map snd (fs_insts next) = i :: rest /\ ~ clean i.
Proof.
  intros cursor s cb. destruct (cursor_store cb a b ctx s cursor (ir_tmp "dest") (TPtr TVoid) s eq_refl eq_refl)
    as (r & next & i & rest & E & Head & Law).
  exists r,next,i,rest. split; [exact E|]. split; [exact Head|]. intro H.
  pose proof (proj1 (proj1 Law H)) as Bad. change (clean (TApp "global" [Term.TInt 7])) in Bad.
  inversion Bad as [| |? ? G _|]. specialize (G eq_refl _ eq_refl). discriminate.
Qed.
