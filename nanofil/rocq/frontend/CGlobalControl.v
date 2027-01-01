(** A branch can move the current instructions into a finished block.
    A computed goto can also save an address for a later branch. We
    follow both paths and check each operand that crosses a call to
    another part of the lowerer. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerInit CLowerAsm CLowerBuiltins
  CLower CGlobalTerms CLowerGlobals CLowerScope CGlobalState CGlobalEmit CGlobalFrame.
From Frontend Require CScopeRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma finish i s : good s -> clean i -> good (l_term i s).
Proof.
  intros [B S] C. split; [now apply CGlobalEmit.finish|].
  unfold safe,operands. now rewrite CLowerScope.finish.
Qed.
Lemma start l s : good s -> good (l_start l s).
Proof.
  intros [B S]. split; [now apply CGlobalEmit.start|].
  unfold safe,operands. now rewrite CLowerScope.start.
Qed.
Lemma origin l d s : good s -> good (snd (l_enter_origin l d s)).
Proof.
  intros [B S]. split; [apply CGlobalEmit.record; exact B|].
  unfold safe. now rewrite (CScopeRun.enter_origin l d s).
Qed.
Lemma typed x c s : good s -> good (snd (l_typed_origin x c s)).
Proof. destruct x. apply origin. Qed.
Lemma result_name x v s : good s -> good (l_result_name x v s).
Proof.
  intros [B S]. split.
  - unfold l_result_name. repeat match goal with |- built (match ?p with _ => _ end) => destruct p; try exact B end.
    now apply CGlobalEmit.named.
  - unfold safe,operands. now rewrite CScopeRun.result_name.
Qed.
Lemma safety msg s : good s -> good (safety_error msg s).
Proof.
  intros [B S]. split; [|unfold safe,operands; now rewrite CScopeRun.error_scope].
  unfold safety_error,l_new_literal. destruct (new_literal_g _ _ _) as [[sym e] g].
  pose proof (let_value "p" (TAtom "copy") [ir_global sym] (set_fs_globals g (set_fs_env e s))
    B (symbol _) (Forall_cons _ (global_name _) (Forall_nil _))) as H.
  destruct (l_let _ _ _ _) as [a u]. destruct H as [A U]. cbn [fst] in A.
  apply emit; [exact U|]. unfold ir_call. pose proof (global_name "zsafety_error").
  pose proof (argument "p" a A). assemble.
Qed.

(** A switch compares its input with one case at a time or splits
    the case list around a pivot. Both strategies branch on fresh
    comparison results. *)
Ltac compare_case :=
  lazymatch goal with
  | |- built (match l_let ?k ?op ?args ?s with _ => _ end) =>
    let D := fresh "D" in let U := fresh "U" in
    pose proof (let_value k op args s ltac:(assumption) ltac:(assemble)
      ltac:(unfold ir_const; assemble)) as D;
    destruct (l_let k op args s); destruct D as [D U]; cbn [fst] in D; cbn [snd] in U
  end.
Lemma cases ps v k l s : clean v -> built s -> built (dispatch_cases ps v k l s).
Proof.
  revert s. induction ps as [|[lo []] ps IH]; intros s V B; cbn [dispatch_cases].
  - apply CGlobalEmit.finish; [exact B|unfold ir_goto; assemble].
  - compare_case. cbn [l_label]. apply IH; [exact V|]. apply CGlobalEmit.start,CGlobalEmit.finish;
      [assumption|unfold ir_branch; assemble].
  - compare_case. compare_case. cbn [l_label]. apply IH; [exact V|]. apply CGlobalEmit.start,CGlobalEmit.finish;
      [assumption|unfold ir_branch; assemble].
Qed.
Lemma search f ps v sg k l s : clean v -> built s -> built (dispatch_search_f f ps v sg k l s).
Proof.
  revert ps s. induction f as [|f IH]; intros ps s V B; [now apply cases|].
  cbn [dispatch_search_f]. destruct (Nat.ltb _ _); [|now apply cases].
  destruct (list_split_at _ _). compare_case. cbn [l_label].
  apply IH; [exact V|]. apply CGlobalEmit.start,IH; [exact V|].
  apply CGlobalEmit.start,CGlobalEmit.finish; [assumption|unfold ir_branch; assemble].
Qed.
Lemma dispatch cs v t l s : clean v -> good s -> good (dispatch_switch cs v t l s).
Proof.
  intros V [B S]. split; [|unfold safe,operands; now rewrite CLowerScope.dispatch].
  unfold dispatch_switch. destruct cs; [apply CGlobalEmit.finish; [exact B|unfold ir_goto; assemble]|].
  destruct (Nat.leb _ _); [now apply cases|now apply search].
Qed.

(** A computed goto reuses the dispatch slot after the first jump.
    We check the address when we install it and retrieve that same
    guarantee from the builder when we find it again. *)
Lemma marks ns l s : good s -> good (fold_left (fun st n => vm_goto_mark n l st) ns s).
Proof. revert s. induction ns; intros s G; [exact G|exact (IHns (vm_goto_mark a l s) G)]. Qed.
Lemma saved s l a loc : good s -> fs_computed_goto s = Some (l,a,loc) -> clean a.
Proof. intros [[_ [_ [_ [_ H]]]] _] E. now rewrite E in H. Qed.
Lemma install s l a loc : good s -> clean a ->
  good (mkCFuncSt (fs_env s) (fs_lscope s) (fs_globals s) (fs_cur s) (fs_insts s) (fs_blocks s)
    (fs_n s) (fs_labels s) (fs_vm_labels s) (fs_vm_gotos s) (fs_cleanups s) (fs_cleanup_gotos s)
    (Some (l,a,loc)) (fs_cases s) (fs_build s) (fs_opts s)).
Proof.
  intros [[B [P [C [A _]]]] S] V. split; [|exact S]. split; [exact B|].
  split; [exact P|]. split; [exact C|]. now split.
Qed.
Lemma jump n s : good s -> good (snd (l_goto_label n s)).
Proof. unfold l_goto_label. destruct (smap_find _ _); intro G; exact G. Qed.

(** These operations are independent of the recursion on statements.
    An assembly statement can call back into the lowerer for both
    values and places. *)
Definition callbacks cb :=
  (forall e c s, result value s (ae_judged_rval cb e c s)) /\
  (forall x c s, result place s (ae_place cb x c s)).
Record Rules : Prop := {
  slot : forall t s, result clean s (l_local_slot t s);
  truth : forall v c s, value v -> result clean s (truth_val v c s);
  convert : forall v t s, value v -> result value s (convert_val v t s);
  assign : forall e v t l s, value v -> result value s (assign_convert e v t l s);
  source : forall t v s, clean v -> result clean s (abi_source t v s);
  copy : forall t a b s, clean a -> clean b -> result any s (copy_object t a b s);
  store : forall t v a s, clean v -> clean a -> result any s (store_typed t v a s);
  zero_return : forall t s, result any s (zero_ret t s);
  aggregate_return : forall t a l s, clean a -> result any s (return_struct t a l s);
  asm : forall cb, callbacks cb -> forall t o i k g c s, result any s (asm_stmt_lowered cb t o i k g c s);
  empty_asm : forall cb, callbacks cb -> forall o i k g c s, result any s (asm_empty_lowered cb o i k g c s)
}.

Definition post {A} (Q : A -> Prop) (r : l_res A) := forall x u, r = LOk x u -> Q x /\ good u.
Lemma ok {A} (Q : A -> Prop) x s : Q x -> good s -> post Q (LOk x s).
Proof. intros V G y t [= <- <-]. now split. Qed.
Lemma error {A} (Q : A -> Prop) m : post Q (LErr m).
Proof. intros x u E. discriminate. Qed.
Lemma use_result {A} (Q : A -> Prop) s r : result Q s r -> good s -> post Q r.
Proof. exact (fun R G => R G). Qed.

Local Opaque type_size_align elaborate elaborate_loc lookup_ordinary expression_tags convert_val assign_convert
  truth_val zero_ret return_struct copy_object store_typed abi_source asm_empty_lowered asm_stmt_lowered
  l_local_slot const_value int_type vm_type dispatch_switch.

Lemma restored s e u : good s -> good u -> good (set_fs_lscope (fs_lscope s) (set_fs_env e u)).
Proof. intros [_ S] [B _]. split; [exact B|exact S]. Qed.

Ltac state :=
  lazymatch goal with
  | H : good ?s |- good ?s => exact H
  | |- good (l_term _ _) => apply finish; [state|unfold ir_goto,ir_branch,ir_ret,ir_ret_void; assemble]
  | |- good (l_start _ _) => apply start; state
  | |- good (l_result_name _ _ _) => apply result_name; state
  | |- good (safety_error _ _) => apply safety; state
  | |- good (snd (l_enter_origin _ _ _)) => apply origin; state
  | |- good (fold_left (fun acc n => vm_goto_mark n ?l acc) _ _) => apply marks; state
  | |- good (dispatch_switch _ _ _ _ _) => apply dispatch; [assumption|state]
  | |- good (set_fs_lscope (fs_lscope ?s) (set_fs_env _ ?u)) =>
      apply restored; state
  | |- good (mkCFuncSt _ (fs_lscope ?u) _ _ _ _ _ _ _ _ _ _ (Some _) _ _ _) => apply install; [state|assumption]
  | |- good (mkCFuncSt _ (fs_lscope ?u) _ _ _ _ _ _ _ _ _ _ _ _ _ _) => change (good u); state
  | |- good (?fn ?u) => change (good u); state
  | |- ?G => fail 1 "state" G
  end.

(** We choose the property of a result before we split on success or
    failure. In particular a computed goto returns a label and a slot.
    Only the second component will be used as an operand. *)
Definition target (p : string * term) := clean (snd p).
Ltac follow Q r :=
  let K := fresh "K" in let v := fresh "v" in let u := fresh "u" in
  let V := fresh "V" in let G := fresh "G" in
  assert (K : post Q r); [idtac|generalize K; clear K; case r;
    [intros v u K; destruct (K v u eq_refl) as [V G]; clear K;
      lazymatch type of v with
      | c_val => destruct v; cbn [value] in V
      | (string * term)%type => destruct v; cbn [target snd] in V
      | _ => idtac
      end|intros msg K]].
Ltac branch r := case r; repeat match goal with |- forall _, _ => intro end.
Ltac inspect_result r :=
  lazymatch type of r with
  | l_res c_val => follow value r
  | l_res c_place => follow place r
  | l_res term => follow clean r
  | l_res (string * term)%type => follow target r
  | l_res ?A => follow (@any A) r
  | (_ * c_func_st)%type =>
    let K := fresh "K" in let st := fresh "st" in let v := fresh "v" in
    assert (K : good (snd r));
      [lazymatch r with
       | l_label ?s => change (good s); state
       | l_enter_origin _ _ _ => apply origin; state
       | l_typed_origin _ _ _ => apply typed; state
       | l_goto_label _ _ => apply jump; state
       end|generalize K; clear K; case r; intros v st K; cbn [snd] in K]
  | _ => branch r
  end.

Create HintDb control discriminated.
#[local] Hint Resolve eval node address location statement body item realized cleanup label
  truth convert assign source copy store zero_return aggregate_return slot : control.

Ltac run := lazymatch goal with |- result ?Q ?s ?r => change (good s -> post Q r); intro end.

Ltac traverse :=
  lazymatch goal with
  | |- result _ _ (?loop ?xs ?s) =>
    let All := fresh "All" in let st := fresh "st" in let ys := fresh "ys" in
    assert (All : forall ys st, result any st (loop ys st));
      [induction ys; intro st; run; cbn beta iota zeta|apply All]
  end.

Ltac control :=
  lazymatch goal with
  | |- post _ (LOk _ _) => apply ok; [first [exact I|assumption|unfold target; cbn [snd]; assumption]|state]
  | |- post _ (LErr _) => apply error
  | |- post _ (l_err _ _ _) => apply error
  | |- post _ (match fs_computed_goto ?s with _ => _ end) =>
    let E := fresh "E" in destruct (fs_computed_goto s) as [[[l a] loc]|] eqn:E;
      [pose proof (saved s _ _ _ ltac:(state) E)|]; control
  | |- post _ (match ?r with _ => _ end) => inspect_result r; control
  | |- post _ (vm_case_check _ _) => unfold vm_case_check; control
  | |- post _ (leaving_cleanups _ _) => unfold leaving_cleanups; control
  | |- post _ (returned_cleanup_var _ _ _ _ _) => unfold returned_cleanup_var; control
  | |- post ?Q (?fn ?s) => refine (use_result Q s _ _ _);
      [lazymatch goal with
       | |- result _ _ (asm_stmt_lowered _ _ _ _ _ _ _ _) => apply asm; [assumption|control]
       | |- result _ _ (asm_empty_lowered _ _ _ _ _ _ _) => apply empty_asm; [assumption|control]
       | _ => first [solve [eauto 3 with control]|traverse; control]
       end|state]
  | |- callbacks _ => unfold callbacks; cbn [ae_judged_rval ae_place]; split; intros x0 c0 s0; run; control
  end.

Lemma wrappers f (F : Frame f) :
  (forall x c s, result value s (lower_f (S f) x c s)) /\
  (forall x c s, result place s (place_f (S f) x c s)) /\
  (forall x c s, result any s (stmt_f (S f) x c s)).
Proof. split; [|split]; intros x c s; run; cbn [lower_f place_f stmt_f]; control. Qed.

Lemma bounds f (F : Frame f) (R : Rules) t c s : result any s (realized_f (S f) t c s).
Proof. run. cbn [realized_f]. control. Qed.

Lemma cleanups f (F : Frame f) ks s : result any s (run_cleanups_f (S f) ks s).
Proof. run. cbn [run_cleanups_f]. control. Qed.

Lemma labels f (F : Frame f) n l s : result any s (label_cleanups_f (S f) n l s).
Proof. run. cbn [label_cleanups_f]. control. Qed.

Lemma statements f (F : Frame f) (R : Rules) b c s : result any s (stmt_body_f (S f) b c s).
Proof. run. cbn [stmt_body_f]. control. Qed.

(** Expressions, places, declarations, initializers and argument lists
    use the same induction hypothesis. Each proof can call any of the
    twelve functions with less fuel without depending on the other
    proofs at its own depth. *)
Record Steps : Prop := {
  node_step : forall f, Frame f -> forall x c s, result value s (lower_node_f (S f) x c s);
  location_step : forall f, Frame f -> forall x c s, result place s (place_node_f (S f) x c s);
  item_step : forall f, Frame f -> forall x c s, result any s (item_f (S f) x c s);
  init_step : forall f, Frame f -> forall a t i c s, clean a -> result any s (init_f (S f) a t i c s);
  args_step : forall f, Frame f -> forall a ts c s,
    result (Forall CLowerGlobals.padded) s (call_args_f (S f) a ts c s)
}.

Theorem frame (R : Rules) (D : Steps) f : Frame f.
Proof.
  induction f as [|f F].
  - constructor; intros; discriminate.
  - destruct (wrappers f F) as [Eval [Address Statement]]. constructor.
    + exact Eval.
    + exact (node_step D f F).
    + exact Address.
    + exact (location_step D f F).
    + exact Statement.
    + exact (statements f F R).
    + exact (item_step D f F).
    + exact (bounds f F R).
    + exact (init_step D f F).
    + exact (args_step D f F).
    + exact (cleanups f F).
    + exact (labels f F).
Qed.
