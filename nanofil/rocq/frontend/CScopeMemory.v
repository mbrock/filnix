(** C loads can build a vector in a temporary slot or assemble a word
    from several smaller loads. We show that each step leaves the saved
    variadic cursor and return destination in the enclosing scope. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerScope.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchanged {A} s (p : A * c_func_st) := operands (snd p) = operands s.
Lemma same_scope u s : fs_lscope u = fs_lscope s -> operands u = operands s.
Proof. unfold operands. now intros ->. Qed.
Lemma ok {A} s (x : A) u : operands u = operands s -> keeps s (LOk x u).
Proof. intros H y t E. now injection E as _ <-. Qed.
Lemma error {A} s m : keeps (A:=A) s (LErr m).
Proof. intros x t E. discriminate. Qed.
Lemma after {A} s u (r : l_res A) : keeps u r -> operands u = operands s -> keeps s r.
Proof. intros H K x t E. now rewrite (H _ _ E). Qed.
Lemma temporary t s : keeps s (l_local_slot t s).
Proof. unfold l_local_slot. intros x u E. exact (same_scope u s (local_slot t 1 s x u E)). Qed.
Lemma put k o a s : unchanged s (l_let k o a s).
Proof. apply same_scope. apply let_scope. Qed.
Lemma address a n s : unchanged s (l_offset a n s).
Proof. apply same_scope. apply offset. Qed.
Lemma fresh_value s : unchanged s (l_fresh s).
Proof. reflexivity. Qed.

(** A fold threads the state either alone or alongside the values
    collected so far. Its invariant does not depend on those values. *)
Lemma fold_state {A} (step : c_func_st -> A -> c_func_st) xs s :
  (forall u x, operands (step u x) = operands u) -> operands (fold_left step xs s) = operands s.
Proof. intro H. revert s. induction xs; intro s; [reflexivity|]. cbn [fold_left]. now rewrite IHxs,H. Qed.
Lemma fold_pair {A B} (step : B * c_func_st -> A -> B * c_func_st) xs v s :
  (forall w u x, unchanged u (step (w,u) x)) -> unchanged s (fold_left step xs (v,s)).
Proof.
  intro H. revert v s. induction xs; intros v s; [reflexivity|]. cbn [fold_left].
  specialize (H v s a). destruct (step (v,s) a) as [w u]. unfold unchanged in *.
  now rewrite IHxs.
Qed.

Create HintDb scope_steps discriminated.
#[export] Hint Resolve temporary put address fresh_value : scope_steps.

(** At each intermediate result we retain just its equality of operands.
    A failed operation has no successor state to check. *)
Ltac step_case r :=
  let T := type of r in let K := fresh "K" in let H := fresh "H" in
  let v := fresh "v" in let u := fresh "u" in
  lazymatch goal with |- ?G =>
  let s := lazymatch G with keeps ?s _ => s | unchanged ?s _ => s | _ = operands ?s => s end in
  lazymatch T with
  | l_res _ => assert (K : keeps s r); [|revert K; case r;
      [intros v u H; specialize (H v u eq_refl)|intros]]
  | (_ * c_func_st)%type => assert (K : unchanged s r); [|revert K; case r;
      intros v u H; change (operands u = operands s) in H]
  | _ => case r; intros
  end end.

Ltac follow :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- operands ?s = operands ?s => reflexivity
  | H : operands ?u = operands ?s |- operands ?u = operands ?s => exact H
  | |- operands (l_emit ?i ?u) = _ => refine (eq_trans (same_scope _ _ (emit i u)) _); follow
  | |- operands (l_term ?i ?u) = _ => refine (eq_trans (same_scope _ _ (finish i u)) _); follow
  | |- operands (l_start ?i ?u) = _ => refine (eq_trans (same_scope _ _ (start i u)) _); follow
  | |- operands (l_record ?i ?u) = _ => refine (eq_trans (same_scope _ _ (record i u)) _); follow
  | |- operands (l_start_phi _ _ ?u) = operands ?s => change (operands u = operands s); follow
  | |- operands (store_words ?es ?vs ?p ?u) = _ => refine (eq_trans (same_scope _ _ (stores es vs p u)) _); follow
  | |- operands (fold_left ?step ?xs ?u) = _ =>
    refine (eq_trans (fold_state step xs u _) _); [intros; follow|follow]
  | |- unchanged _ (fold_left _ _ (_,?u)) =>
    unfold unchanged; transitivity (operands u); [apply fold_pair; intros; follow|follow]
  | |- unchanged ?s (_,?u) => change (operands u = operands s); follow
  | |- keeps _ (LOk _ _) => apply ok; follow
  | |- keeps _ (LErr _) => apply error
  | |- keeps _ (l_err _ _ _) => apply error
  | |- ?P (match ?r with _ => _ end) => step_case r; follow
  | |- operands (match ?r with _ => _ end) = _ => step_case r; follow
  | IH : forall xs u, operands (?loop ?es xs u) = operands u
    |- operands (?loop ?es ?xs ?u) = _ => refine (eq_trans (IH xs u) _); follow
  | |- operands (?loop ?es ?xs ?u) = _ =>
    let L := fresh "L" in let ys := fresh "ys" in
    assert (L : forall ys zs t, operands (loop ys zs t) = operands t);
    [intro ys; induction ys; intros; follow|refine (eq_trans (L es xs u) _); follow]
  | |- keeps ?s (?fn ?u) => refine (after s u _ _ _); [solve [eauto 2 with scope_steps]|follow]
  | |- unchanged ?s (?fn ?u) =>
    unfold unchanged; transitivity (operands u); [change (unchanged u (fn u)); solve [eauto 2 with scope_steps]|follow]
  | |- ?G => fail 1 "scope" G end.

Lemma copy t a b s : keeps s (copy_object t a b s).
Proof. unfold copy_object. follow. Qed.
Lemma words es a s : unchanged s (load_words es a s).
Proof. unfold load_words. follow. Qed.
Lemma access k t a s : keeps s (vector_access k t a s).
Proof. unfold vector_access. follow. Qed.
Lemma typed t a c s : keeps s (load_typed t a c s).
Proof. unfold load_typed. follow. Qed.
#[export] Hint Resolve copy words access typed : scope_steps.

Lemma store t v a s : keeps s (store_typed t v a s).
Proof. unfold store_typed. follow. Qed.
Lemma load t a c s : keeps s (loaded_val t a c s).
Proof. unfold loaded_val. follow. Qed.
Lemma abi t v s : keeps s (abi_source t v s).
Proof. unfold abi_source. follow. Qed.
#[export] Hint Resolve store load abi : scope_steps.
Lemma arm t v s : keeps s (arm_value t v s).
Proof. unfold arm_value. follow. Qed.

(** Each iteration starts with the state left by the preceding lane.
    The induction allows any prefix of the vector to have been processed. *)
Lemma lanes_read t a c s : keeps s (lanes_loaded t a c s).
Proof.
  unfold lanes_loaded. destruct t; try apply error.
  destruct (type_size_align _ _) as [[sz al]|]; [|apply error].
  match goal with |- keeps _ (?loop _ _ _) =>
    assert (L : forall is_ acc u, keeps u (loop is_ acc u)) end.
  { induction is_; intros; follow. }
  apply L.
Qed.
Lemma lanes_write t a i xs s : keeps s (lanes_stored t a i xs s).
Proof.
  unfold lanes_stored. destruct t; try apply error.
  destruct (type_size_align _ _) as [[sz al]|]; [|apply error].
  match goal with |- keeps _ (?loop _ _ _) =>
    assert (L : forall ys j u, keeps u (loop j ys u)) end.
  { induction ys; intros; follow. }
  apply L.
Qed.
#[export] Hint Resolve lanes_read lanes_write : scope_steps.

Lemma clear_bytes n a i sz al s : operands (zero_bytes_aux n a i sz al s) = operands s.
Proof.
  revert i s. induction n; intros i s; [reflexivity|]. cbn [zero_bytes_aux].
  destruct (sz <=? i); [reflexivity|].
  match goal with |- operands (let (_,_) := ?p in _) = _ => destruct p end.
  pose proof (address a i s) as H. destruct (l_offset a i s). rewrite IHn.
  exact (eq_trans (same_scope _ _ (emit _ _)) H).
Qed.
Lemma zero a t s : keeps s (zero_object a t s).
Proof. unfold zero_object. destruct (type_size_align _ _) as [[sz al]|]; [apply ok,clear_bytes|apply error]. Qed.
