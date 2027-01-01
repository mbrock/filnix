(** Inline assembly evaluates C expressions before it reads registers
    and writes results back to C objects. Neither step replaces the
    saved argument cursor or the caller's return destination. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerAsm CLowerScope.
Import ListNotations.

Local Lemma move {A} s u (r : l_res A) : keeps u r -> operands u = operands s -> keeps s r.
Proof. intros K H x t E. now rewrite (K _ _ E). Qed.

Local Lemma scope s u : fs_lscope s = fs_lscope u -> operands s = operands u.
Proof. unfold operands. now intros ->. Qed.

Local Lemma success {A} s u (x : A) : operands u = operands s -> keeps s (LOk x u).
Proof. intros H y t E. now injection E as <- <-. Qed.

Local Lemma literal msg s : operands (snd (l_new_literal msg s)) = operands s.
Proof. unfold l_new_literal. destruct (new_literal_g _ _ _) as [[sym env] lg]. reflexivity. Qed.

(** Each loop passes the state of a successful evaluation to its
    next iteration. We compose the equalities as we follow the
    successful branches. An error returns no state. *)
Local Ltac same :=
  first [assumption | reflexivity |
    refine (eq_trans (scope _ _ (emit _ _)) _); same].

Local Ltac pairs :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- operands (snd (match ?r with _ => _ end)) = _ =>
    case r; repeat match goal with |- forall _, _ => intro end; pairs
  | |- operands (snd (l_let _ _ _ _)) = _ => refine (eq_trans (scope _ _ (let_scope _ _ _ _)) _); same
  | |- operands (snd (l_new_literal _ _)) = _ => refine (eq_trans (literal _ _) _); same
  | _ => cbn [snd]; same
  end.

Local Ltac walk :=
  cbv beta iota zeta;
  lazymatch goal with
  | |- keeps _ (LOk _ _) => apply success; same
  | |- keeps _ (LErr _) => intros ? ? E; discriminate E
  | |- keeps _ (l_err _ _ _) => intros ? ? E; discriminate E
  | |- keeps ?s (match ?r with _ => _ end) =>
    let T := type of r in lazymatch T with
    | l_res _ =>
      let K := fresh "K" in let v := fresh "v" in let u := fresh "u" in let H := fresh "Eq" in
      assert (K : keeps s r); [walk|generalize K; clear K; case r;
        [intros v u H; specialize (H v u eq_refl); walk|intros ? ?; walk]]
    | (_ * c_func_st)%type =>
      let K := fresh "K" in let u := fresh "u" in let H := fresh "Eq" in
      assert (K : operands (snd r) = operands s); [pairs|generalize K; clear K; case r;
        intros ? u H; change (operands u = operands s) in H; walk]
    | _ => case r; repeat match goal with |- forall _, _ => intro end; walk
    end
  | |- keeps ?s (?fn ?u) => refine (move s u _ _ _); [solve [eauto 2]|same]
  end.

Section Assembly.
Variable cb : asm_eval_cb.
Hypothesis callbacks : (forall e c s, keeps s (ae_judged_rval cb e c s)) /\
  (forall x c s, keeps s (ae_place cb x c s)).
Hypothesis store : forall t v a s, keeps s (store_typed t v a s).

(** Even an empty template can tie an input to an output. The last
    loop stores each tied value through its output address. *)
Theorem empty_asm o i k g c s : keeps s (asm_empty_lowered cb o i k g c s).
Proof.
  destruct callbacks as [Eval Place]. unfold asm_empty_lowered. cbv beta iota zeta.
  destruct g; [walk|]. destruct (find _ _) as [[]|]; [walk|walk|].
  lazymatch goal with |- keeps _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Out : forall os acc u, keeps u (loop os acc u)) end.
  { induction os as [|[a e] os IH]; intros acc u; walk. }
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [ps u|] eqn:O end; [|walk].
  pose proof (Out _ _ _ _ _ O) as First.
  lazymatch goal with |- keeps _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Inputs : forall xs acc v, keeps v (loop xs acc v)) end.
  { induction xs as [|[a e] xs IH]; intros acc v; walk. }
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [ts v|] eqn:I end; [|walk].
  refine (move s v _ _ (eq_trans (Inputs _ _ _ _ _ I) First)).
  clear I. revert v. induction ts as [|[[t x] a] ts IH]; intro v; walk.
Qed.

Hypothesis read_place : forall p c s, keeps s (place_read p c s).
Hypothesis convert : forall v t s, keeps s (convert_val v t s).
Hypothesis binary : forall o x y c s, keeps s (binary_op o x y c s).
Hypothesis write_place : forall p v c s, keeps s (place_write p v c s).

(** A fixed register can serve as both input and output. The lowerer
    reads the old value first, allocates fresh names for the registers
    that change and converts each result back to its C type. *)
Lemma fixed m o rs i regs c s : keeps s (asm_fixed_lowered cb m o rs i regs c s).
Proof.
  destruct callbacks as [Eval Place]. unfold asm_fixed_lowered. cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match ?loop _ _ _ _ _ with _ => _ end) =>
    assert (Out : forall os names ps vs u, keeps u (loop os names ps vs u)) end.
  { induction os as [|[a e] os IH]; intros names ps vs u; walk. }
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [[ps vs] u|] eqn:O end; [|walk].
  pose proof (Out _ _ _ _ _ _ _ O) as First. cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match ?loop _ _ _ _ _ with _ => _ end) =>
    assert (Inputs : forall xs names ins ties v, keeps v (loop xs names ins ties v)) end.
  { induction xs as [|[a e] xs IH]; intros names ins ties v; walk. }
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [[ins ties] v|] eqn:I end; [|walk].
  pose proof (eq_trans (Inputs _ _ _ _ _ _ _ I) First) as Second. cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [reads writes] end.
  cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Reads : forall xs acc w, keeps w (loop xs acc w)) end.
  { induction xs as [|r xs IH]; intros acc w; walk. }
  lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r as [args w|] eqn:R end; [|walk].
  pose proof (eq_trans (Reads _ _ _ _ _ R) Second) as Third. cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match fold_left ?step _ _ with _ => _ end) =>
    assert (Names : forall xs acc st, operands (snd (fold_left step xs (acc,st))) = operands st) end.
  { induction xs as [|r xs IH]; intros acc st; [reflexivity|].
    cbn [fold_left l_fresh]. rewrite IH. reflexivity. }
  specialize (Names (filter (fun r => str_mem r rs) writes) [] w).
  destruct (fold_left _ _ _) as [outs z] eqn:Fresh in Names. rewrite Fresh. cbv beta iota zeta.
  change (operands z = operands w) in Names. pose proof (eq_trans Names Third) as Fourth.
  lazymatch goal with |- keeps _ (?loop _ _ _ _) =>
    assert (Stores : forall names n places st, keeps st (loop n names places st)) end.
  { induction names as [|r names IH]; intros n places st; walk. }
  lazymatch goal with |- keeps _ (_ _ _ _ ?st) => refine (move s st _ (Stores _ _ _ _) _) end.
  destruct (String.eqb m "mfence"); same.
Qed.

(** When the runtime must report unsupported assembly, the lowerer
    still evaluates the operands for their side effects. Both lists
    follow the same rule before the call that reports the error. *)
Theorem asm t o i k g c s : keeps s (asm_stmt_lowered cb t o i k g c s).
Proof.
  pose proof fixed as Fixed. destruct callbacks as [Eval Place].
  unfold asm_stmt_lowered. cbv beta iota zeta.
  do 2 (lazymatch goal with |- keeps _ (match ?r with _ => _ end) => destruct r end; [|walk]).
  destruct (asm_runtime_reason _ _ _ _ _); [|walk].
  lazymatch goal with |- keeps _ (match l_new_literal ?msg _ with _ => _ end) =>
    pose proof (literal msg s) as Lit; destruct (l_new_literal msg s) as [sym u] end.
  change (operands u = operands s) in Lit. cbv beta iota zeta.
  lazymatch goal with |- keeps _ (match ?loop _ _ _ with _ => _ end) =>
    assert (Effects : forall os ks st, keeps st (loop os ks st)) end.
  { induction os as [|[a e] os IH]; intros ks st; walk. }
  walk.
Qed.
End Assembly.
