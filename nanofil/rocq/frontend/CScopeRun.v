(** Expression lowering can call the statement lowerer, and a statement
    can evaluate expressions when it leaves a block. We track the saved
    argument cursor and return destination across both directions. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerInit CLowerAsm CLowerBuiltins CLower CLowerScope.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pair_keeps {A} s (p : A * c_func_st) := operands (snd p) = operands s.

(** Each operation below can update the function state without calling
    the expression or statement lowerer. It suffices to check the two
    saved operands rather than the entire scope. *)
Record Helpers : Prop := {
  abi : forall t v s, keeps s (abi_source t v s);
  arm : forall t v s, keeps s (arm_value t v s);
  assign : forall e v t l s, keeps s (assign_convert e v t l s);
  atomic : forall t x a o s, keeps s (atomic_stored t x a o s);
  atomic_load : forall t p a c s, keeps s (atomic_su_loaded t p a c s);
  binary : forall o x y c s, keeps s (binary_op o x y c s);
  call : forall v t a c s, keeps s (call_result v t a c s);
  converted : forall v t s, keeps s (converted_val v t s);
  convert : forall v t s, keeps s (convert_val v t s);
  copy : forall t a b s, keeps s (copy_object t a b s);
  complex : forall t x y s, keeps s (cx_made t x y s);
  decay : forall p t c s, keeps s (decayed_place p t c s);
  size : forall t c s, keeps s (extent t c s);
  ident : forall n c s, keeps s (id_place n c s);
  join : forall t j a v b w s, keeps s (join_arms t j a v b w s);
  load : forall t a c s, keeps s (loaded_val t a c s);
  words : forall es a s, pair_keeps s (load_words es a s);
  member : forall a t n c s, keeps s (member_lv a t n c s);
  loaded : forall p t c s, keeps s (place_loaded p t c s);
  read_place : forall p c s, keeps s (place_read p c s);
  write_place : forall p v c s, keeps s (place_write p v c s);
  pointer : forall v t i c s, keeps s (ptr_offset BAdd v t i convert_val c s);
  returned : forall t a l s, keeps s (return_struct t a l s);
  modify : forall t a o v c s, keeps s (rmw t a o v c s);
  aligned : forall x c s, keeps s (rmw_aligned x c s);
  store : forall t v a s, keeps s (store_typed t v a s);
  truth : forall v c s, keeps s (truth_val v c s);
  unary : forall o v c s, keeps s (unary_op o v c s);
  slot : forall t a c s, keeps s (vla_slot t a c s);
  zero : forall a t s, keeps s (zero_object a t s);
  zero_return : forall t s, keeps s (zero_ret t s)
}.

(** A builtin or an assembly statement can ask the lowerer to evaluate
    an operand. Its contract can use preservation for that callback. *)
Definition evaluation cb := forall e c s, keeps s (be_rval cb e c s).
Definition assembly cb := (forall e c s, keeps s (ae_judged_rval cb e c s)) /\
  (forall x c s, keeps s (ae_place cb x c s)).
Record Extensions : Prop := {
  builtin : forall cb, evaluation cb -> forall n a c s, keeps s (lower_builtin cb n a c s);
  vector : forall cb, evaluation cb -> forall e t c s, keeps s (generic_vector_convert cb e t c s);
  asm : forall cb, assembly cb -> forall t o i k g c s, keeps s (asm_stmt_lowered cb t o i k g c s);
  empty_asm : forall cb, assembly cb -> forall o i k g c s, keeps s (asm_empty_lowered cb o i k g c s)
}.

(** We group the twelve recursive calls at one fuel level. For example,
    the cleanup runner uses the expression rule from the level below. *)
Record Frame (f : nat) : Prop := {
  eval : forall x c s, keeps s (lower_f f x c s);
  node : forall x c s, keeps s (lower_node_f f x c s);
  place : forall x c s, keeps s (place_f f x c s);
  location : forall x c s, keeps s (place_node_f f x c s);
  statement : forall x c s, keeps s (stmt_f f x c s);
  body : forall x c s, keeps s (stmt_body_f f x c s);
  item : forall x c s, keeps s (item_f f x c s);
  realized : forall t c s, keeps s (realized_f f t c s);
  initialize : forall a t i c s, keeps s (init_f f a t i c s);
  arguments : forall a ts c s, keeps s (call_args_f f a ts c s);
  cleanup : forall ks s, keeps s (run_cleanups_f f ks s);
  label : forall n l s, keeps s (label_cleanups_f f n l s)
}.

Lemma success {A} s (x : A) u : operands u = operands s -> keeps s (LOk x u).
Proof. intros H y t [= _ <-]. exact H. Qed.
Lemma failure {A} s m : keeps s (@LErr A m).
Proof. intros x u E. discriminate. Qed.
Lemma move {A} s u (r : l_res A) : keeps u r -> operands u = operands s -> keeps s r.
Proof. intros K H x t E. now rewrite (K _ _ E). Qed.
Lemma scope s u : fs_lscope s = fs_lscope u -> operands s = operands u.
Proof. unfold operands. now intros ->. Qed.

Lemma result_name x r s : fs_lscope (l_result_name x r s) = fs_lscope s.
Proof.
  unfold l_result_name. repeat match goal with |- fs_lscope (match ?v with _ => _ end) = _ =>
    destruct v; try reflexivity end. apply named.
Qed.
Lemma origin x c s : pair_keeps s (l_typed_origin x c s).
Proof. destruct x. apply scope. cbn [l_typed_origin l_enter_origin snd]. rewrite record. reflexivity. Qed.
Lemma enter_origin l d s : pair_keeps s (l_enter_origin l d s).
Proof. apply scope. cbn [l_enter_origin snd]. rewrite record. reflexivity. Qed.

Local Opaque type_size_align lookup_ordinary complete_array elaborate_loc elaborate vm_type int_type op_fuel convert_f.
Lemma local_min t a s : keeps s (l_local_slot_min t a s).
Proof. intros x u E. apply scope. exact (local_slot _ _ _ _ _ E). Qed.
Lemma local_word t s : keeps s (l_local_slot t s).
Proof. unfold l_local_slot. apply local_min. Qed.
Lemma leave ks s : keeps s (leaving_cleanups ks s).
Proof. unfold leaving_cleanups. destruct (list_Z_strip_suffix _ _); [apply success; reflexivity|apply failure]. Qed.
Lemma check c s : keeps s (vm_case_check c s).
Proof. unfold vm_case_check. destruct (vm_scopes_eqb _ _); [apply success; reflexivity|destruct (entered_cleanup _ _); apply failure]. Qed.
Lemma here s : pair_keeps s (l_here s).
Proof. unfold l_here. destruct (fs_cur _) as [[l p]|]; apply scope,live. Qed.
Lemma jump n s : pair_keeps s (l_goto_label n s).
Proof. unfold l_goto_label. destruct (smap_find _ _); reflexivity. Qed.
Lemma literal l s : pair_keeps s (l_new_literal l s).
Proof. unfold l_new_literal. destruct (new_literal_g _ _ _) as [[x y] z]. reflexivity. Qed.
Lemma function_literal n s : pair_keeps s (l_func_literal n s).
Proof. unfold l_func_literal. destruct (func_literal_g _ _ _) as [[x y] z]. reflexivity. Qed.
Lemma error_scope msg s : fs_lscope (safety_error msg s) = fs_lscope s.
Proof.
  unfold safety_error,l_new_literal. destruct (new_literal_g _ _ _) as [[x y] z].
  cbn [l_let l_fresh]. rewrite !emit. reflexivity.
Qed.
Lemma temp v s : pair_keeps s (callee_temp v s).
Proof.
  unfold callee_temp. destruct v as [| |o [|x [|]]|]; try apply scope,let_scope.
  destruct (String.eqb _ _); [reflexivity|apply scope,let_scope].
Qed.
Lemma var_words es p s : pair_keeps s (va_words es p s).
Proof.
  revert s. induction es as [|e es IH]; intro s; [reflexivity|]. cbn [va_words].
  pose proof (scope _ _ (let_scope (eb_class e) (TAtom "va_arg") [p] s)) as H.
  destruct (l_let _ _ _ _) as [x u]. specialize (IH u). unfold pair_keeps in *.
  destruct (va_words _ _ _). exact (eq_trans IH H).
Qed.
Lemma marks ns l s : operands (fold_left (fun u n => vm_goto_mark n l u) ns s) = operands s.
Proof. revert s. induction ns; intro s; [reflexivity|exact (IHns (vm_goto_mark a l s))]. Qed.

Create HintDb frames discriminated.
#[local] Hint Resolve abi arm assign atomic atomic_load binary call converted convert copy complex decay
  size ident join load words member loaded read_place write_place pointer returned modify aligned store truth
  unary slot zero zero_return eval node place location statement body item realized initialize arguments
  cleanup label register origin enter_origin local_min local_word leave check here jump literal function_literal
  temp var_words : frames.

Ltac same :=
  lazymatch goal with
  | |- operands ?s = operands ?s => reflexivity
  | H : operands ?u = operands ?s |- operands ?u = operands ?s => exact H
  | |- operands (l_restore_origin _ ?u) = operands ?s => change (operands u = operands s); same
  | |- operands (l_result_name ?x ?v ?u) = _ => refine (eq_trans (scope _ _ (result_name x v u)) _); same
  | |- operands (l_emit ?i ?u) = _ => refine (eq_trans (scope _ _ (emit i u)) _); same
  | |- operands (l_term ?i ?u) = _ => refine (eq_trans (scope _ _ (finish i u)) _); same
  | |- operands (l_start ?i ?u) = _ => refine (eq_trans (scope _ _ (start i u)) _); same
  | |- operands (l_bind_ord ?n ?b ?u) = _ => refine (eq_trans (scope _ _ (bind n b u)) _); same
  | |- operands (vm_scope_enter ?t ?u) = _ => refine (eq_trans (enter t u) _); same
  | |- operands (safety_error ?m ?u) = _ => refine (eq_trans (scope _ _ (error_scope m u)) _); same
  | |- operands (store_words ?es ?ws ?a ?u) = _ => refine (eq_trans (scope _ _ (stores es ws a u)) _); same
  | |- operands (dispatch_switch ?cs ?v ?t ?l ?u) = _ => refine (eq_trans (scope _ _ (dispatch cs v t l u)) _); same
  | |- operands (fold_left (fun acc n => vm_goto_mark n ?l acc) ?ns ?u) = _ => refine (eq_trans (marks ns l u) _); same
  | |- operands (set_fs_lscope (fs_lscope ?u) _) = operands ?s => change (operands u = operands s); same
  | |- operands (set_fs_lscope (mkCLowerScope _ _ _ _ (ls_va_args (fs_lscope ?u)) _) _) = operands ?s => change (operands u = operands s); same
  | |- operands (mkCFuncSt _ (fs_lscope ?u) _ _ _ _ _ _ _ _ _ _ _ _ _ _) = operands ?s => change (operands u = operands s); same
  | |- operands (snd (l_enter_origin ?l ?d ?u)) = _ => refine (eq_trans (enter_origin l d u) _); same
  | |- operands (?fn ?u) = operands ?s => change (operands u = operands s); same
  | |- ?G => fail 1 "state" G end.

Ltac branches r := case r; repeat match goal with |- forall _, _ => intro end.

(** Blocks restore their saved scope even if a cleanup changed the
    inner scope. We can go straight to the final state in those cases. *)
Ltac restored :=
  lazymatch goal with
  | |- keeps _ (match ?r with _ => _ end) => branches r; restored
  | |- keeps _ (LOk _ _) => apply success; reflexivity
  | _ => apply failure
  end.

Definition special s (r : option (l_res c_val)) := match r with Some v => keeps s v | None => True end.

Ltac pairs := lazymatch goal with
  | |- pair_keeps ?s (?fn ?u) => unfold pair_keeps; transitivity (operands u);
    [change (pair_keeps u (fn u)); first [solve [eauto 2 with frames]|apply scope,let_scope|apply scope,offset|reflexivity|fail 1 "pair" fn]|same]
  | |- ?G => fail 1 "pairs" G
  end.
Ltac callbacks := unfold assembly; cbn [ae_judged_rval ae_place]; split; intros x0 c0 s0.

(** Some branches walk lists with local recursive functions. Each
    iteration starts with a new state, so we generalize the state
    and the other accumulators before we induct on the list. *)
Ltac nested :=
  let All := fresh "All" in let ys := fresh "ys" in let st := fresh "st" in
  let IH := fresh "IH" in let a := fresh "argA" in let b := fresh "argB" in
  lazymatch goal with
  | |- keeps ?s (?loop ?xs ?u ?v ?s) =>
    assert (All : forall ys a b st, keeps st (loop ys a b st));
      [induction ys as [|? ? IH]; intros a b st; cbn beta iota zeta|apply All]
  | |- keeps ?s (?loop ?xs ?u ?s) =>
    assert (All : forall ys a st, keeps st (loop ys a st));
      [induction ys as [|? ? IH]; intros a st; cbn beta iota zeta|apply All]
  | |- keeps ?s (?loop ?xs ?s) =>
    assert (All : forall ys st, keeps st (loop ys st));
      [induction ys as [|? ? IH]; intro st; cbn beta iota zeta|apply All]
  | |- ?G => fail 1 "loop" G
  end.

(** When a match consumes a stateful result, we first prove that the
    call preserves the operands. The successful branch receives the
    resulting equality. A plain value only needs a case split. *)
Ltac follow := lazymatch goal with
  | |- keeps ?s (match ?r with _ => _ end) =>
    let T := type of r in lazymatch T with
    | option (l_res c_val) =>
      let K := fresh "K" in assert (K : special s r); [idtac|generalize K; clear K; case r; [intros v K; exact K|intro]]
    | l_res _ =>
      let K := fresh "K" in let v := fresh "v" in let u := fresh "u" in let H := fresh "Eq" in
      assert (K : keeps s r); [idtac|generalize K; clear K; case r;
        [intros v u H; specialize (H v u eq_refl)|intros m K]]
    | (_ * c_func_st)%type =>
      let K := fresh "K" in let v := fresh "v" in let u := fresh "u" in let H := fresh "Eq" in
      assert (K : pair_keeps s r); [pairs|generalize K; clear K; case r;
        intros v u H; change (operands u = operands s) in H]
    | _ => branches r
    end
  end.
Ltac walk :=
  lazymatch goal with
  | |- keeps _ (LOk _ _) => apply success; same
  | |- keeps _ (LErr _) => apply failure
  | |- keeps _ (l_err _ _ _) => apply failure
  | |- keeps ?s (match binding_obj ?b ?u with _ => _ end) =>
      unfold binding_obj; destruct b as [| |[]| |]; cbn [l_let l_fresh]; walk
  | |- keeps _ (match ?loop ?xs ?st with _ => _ end) =>
    lazymatch type of xs with
    | list c_block_item => restored
    | _ => follow; walk
    end
  | |- keeps _ (match _ with _ => _ end) => follow; walk
  | |- keeps _ (atomic_su_word _ _ _ _ _) => unfold atomic_su_word; walk
  | |- keeps _ (load_typed _ _ _ _) => unfold load_typed; walk
  | |- keeps _ (returned_cleanup_var _ _ _ _ _) => unfold returned_cleanup_var; walk
  | |- keeps _ (lower_builtin _ _ _ _ _) => apply builtin; [assumption|unfold evaluation; cbn [be_rval]; intros e c0 s0; walk]
  | |- keeps _ (generic_vector_convert _ _ _ _ _) => apply vector; [assumption|unfold evaluation; cbn [be_rval]; intros e c0 s0; walk]
  | |- keeps _ (asm_stmt_lowered _ _ _ _ _ _ _ _) => apply asm; [assumption|callbacks; walk]
  | |- keeps _ (asm_empty_lowered _ _ _ _ _ _ _) => apply empty_asm; [assumption|callbacks; walk]
  | |- keeps ?s (?fn ?u) => refine (move s u _ _ _); [first [solve [eauto 2 with frames]|nested; walk]|same]
  | |- special _ None => exact I
  | |- special _ (Some _) => unfold special; walk
  | |- special _ (match ?r with _ => _ end) => let T := type of r in lazymatch T with
    | (_ * c_func_st)%type => cbn [l_let l_fresh]; walk
    | _ => branches r; walk end
  end.
Local Opaque lower_builtin generic_vector_convert atomic_stored atomic_su_loaded rmw rmw_aligned
  binary_op unary_op converted_val convert_val cx_made assign_convert call_result place_write place_read
  place_loaded ptr_offset extent abi_source loaded_val arm_value copy_object l_local_slot_min l_local_slot
  store_typed join_arms truth_val load_words member_lv decayed_place id_place type_name_type expression_tags.

Lemma wrappers f (F : Frame f) :
  (forall x c s, keeps s (lower_f (S f) x c s)) /\
  (forall x c s, keeps s (place_f (S f) x c s)) /\
  (forall x c s, keeps s (stmt_f (S f) x c s)).
Proof. repeat split; intros x c s; cbn [lower_f place_f stmt_f]; walk. Qed.

Lemma places f (F : Frame f) (P : Helpers) x c s : keeps s (place_node_f (S f) x c s).
Proof. cbn [place_node_f]. walk. Qed.

Lemma init f (F : Frame f) (P : Helpers) a t i c s : keeps s (init_f (S f) a t i c s).
Proof. cbn [init_f]. walk. Qed.

Lemma args f (F : Frame f) (P : Helpers) xs ts c s : keeps s (call_args_f (S f) xs ts c s).
Proof. cbn [call_args_f]. walk. Qed.

Lemma declarations f (F : Frame f) (P : Helpers) i c s : keeps s (item_f (S f) i c s).
Proof. cbn [item_f]. walk. Qed.

Lemma statements f (F : Frame f) (P : Helpers) (X : Extensions) b c s : keeps s (stmt_body_f (S f) b c s).
Proof. cbn [stmt_body_f]. walk. Qed.

Local Opaque statement_label_fuel.
Lemma expressions f (F : Frame f) (P : Helpers) (X : Extensions) x c s : keeps s (lower_node_f (S f) x c s).
Proof. cbn [lower_node_f]. walk. Qed.

(** An array bound may itself contain another variable type. Strong
    induction supplies the expression rule at every smaller depth. *)
Theorem frame (P : Helpers) (X : Extensions) fuel : Frame fuel.
Proof.
  induction fuel as [fuel IH] using lt_wf_ind. destruct fuel as [|f].
  - constructor; intros; discriminate.
  - pose proof (IH f (Nat.lt_succ_diag_r f)) as F.
    destruct (wrappers f F) as [Eval [Place Stmt]]. constructor.
    + exact Eval.
    + exact (expressions f F P X).
    + exact Place.
    + exact (places f F P).
    + exact Stmt.
    + exact (statements f F P X).
    + exact (declarations f F P).
    + intros t c s. apply realize. intros g x u Lt. exact (eval g (IH g Lt) x c u).
    + exact (init f F P).
    + exact (args f F P).
    + intros ks s. apply cleanups. exact (eval f F).
    + intros n l s. apply labels. exact (cleanup f F).
Qed.

Local Opaque lower_fuel stmt_f vm_params_lower lower_function.

(** A successful translation gives us the states on both sides of the
    function body. The parameter bounds and the body preserve the same
    operands, including the cursor that a variadic function installs. *)
Theorem function_scope (P : Helpers) (X : Extensions) opts loc name ret types var dcl code env lg items env' lg' :
  lower_function opts loc name (TFunc ret types var) dcl code env lg = TOk (items,env',lg') ->
  let ts := match types with Some ps => ps | None => [] end in
  let ctx := mkCLowerCtx name ret None None loc in
  exists sym linkage cls params blocks records before after final,
    items = [ir_func sym linkage cls params blocks;ir_context sym records] /\
    Forall CGlobalTerms.clean params /\ safe before /\
    ls_va_args (fs_lscope before) = (if var then Some (ir_tmp "va_args") else None) /\
    vm_params_lower (param_names_of dcl) ts ctx before = LOk tt after /\
    stmt_f lower_fuel code ctx after = LOk tt final /\
    operands after = operands before /\ safe after /\ operands final = operands after /\ safe final.
Proof.
  intros E ts ctx. pose proof (frame P X lower_fuel) as F.
  destruct (function_entry _ _ _ _ _ _ _ _ _ _ _ _ _ E) as
    (sym & linkage & cls & params & blocks & records & before & after & final & Items & Params & Safe & Cursor & VM & B & Ready).
  destruct (Ready (fun t s _ _ => realized _ F t ctx s)) as [Same Good].
  pose proof (statement _ F code ctx after tt final B) as Last.
  exists sym,linkage,cls,params,blocks,records,before,after,final.
  split; [exact Items|]. split; [exact Params|]. split; [exact Safe|]. split; [exact Cursor|].
  split; [exact VM|]. split; [exact B|]. split; [exact Same|]. split; [exact Good|].
  split; [exact Last|]. unfold safe. now rewrite Last.
Qed.
