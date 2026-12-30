(** A single [[ssa|SSA]] assignment can require several loads and stores.
    We show that none of the instructions the compiler emits for these
    assignments can call a function in another file. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout EmitOps Regs Amd64File SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Lines.
Context {rt code} {a : addresses rt code} (route : routing a).

Lemma append_stays xs ys : stays_on route xs -> stays_on route ys -> stays_on route (xs ++ ys).
Proof. intros X Y l H. apply in_app_iff in H as [L|R]; [apply X|apply Y]; assumption. Qed.

Lemma ins_stays op suffix args tail : op <> "call" -> stays_on route tail ->
  stays_on route (Ins op suffix args :: tail).
Proof. intros Op Rest l [<-|InL] u; [now apply ordinary_here|exact (Rest l InL u)]. Qed.

Local Ltac lines := repeat first [
  match goal with |- stays_on _ [] => intros ? [] end
  | apply append_stays
  | apply ins_stays; [discriminate || assumption|]
  | match goal with |- stays_on _ (match ?v with _ => _ end) => destruct v end
  | progress cbv beta iota zeta delta [todo slot_store with_slot load_const_reg ins ins0] ].

Lemma load_stays rc x k r : stays_on route (rload rc x k r).
Proof. unfold rload. destruct x; lines. Qed.

Lemma into_stays rc x half r s : stays_on route (rload_into rc x half r s).
Proof. unfold rload_into. destruct x; lines. Qed.

Lemma slot_stays cx r key : stays_on route (slot_store cx r key).
Proof. lines. Qed.

Local Ltac operands := repeat first [apply load_stays | apply into_stays | apply slot_stays | progress lines].

Lemma comm_stays rc op half x y dst r s : op <> "call" ->
  stays_on route (ralu_comm_into rc op half x y dst r s).
Proof.
  intro Op. unfold ralu_comm_into. cbn zeta.
  match goal with |- context [if ?swap then (_,_) else _] => destruct swap end;
    destruct dst; operands.
Qed.

Lemma add_stays rc half x y dst r s : stays_on route (radd_into rc half x y dst r s).
Proof.
  unfold radd_into. destruct x,y; repeat first [apply comm_stays; discriminate | progress operands].
Qed.

Lemma sub_stays rc half x y dst r s : stays_on route (rsub_into rc half x y dst r s).
Proof. unfold rsub_into. destruct x,y; operands. Qed.

Lemma mul_stays rc half x y dst r s : stays_on route (rmul_into rc half x y dst r s).
Proof.
  unfold rmul_into. destruct x,y; repeat first [apply comm_stays; discriminate | progress operands].
Qed.

Lemma compare_stays rc k x y : stays_on route (rcompare_flags rc k x y).
Proof. unfold rcompare_flags,rcompare_with_reg. destruct k,x; operands. Qed.

Lemma extend_stays rc t k x r s : stays_on route (rext_into rc t k x r s).
Proof. unfold rext_into. destruct t,k,x; cbn [ext_op]; operands. Qed.

Lemma shift_stays rc op half x y r s : op <> "call" -> stays_on route (rshift_into rc op half x y r s).
Proof. intro Op. unfold rshift_into. destruct y; operands. Qed.

Lemma division_stays rc sg rem k args : stays_on route (rdivision rc sg rem k args).
Proof.
  unfold rdivision. destruct args as [|x [|y [|z tail]]]; try solve [lines].
  destruct (class_half k) as [half|]; operands.
  all: destruct sg,rem,k; cbn [zero_divisor minus_one_divisor divide sign_extension division_result]; lines.
Qed.

(** Conversions to and from unsigned longs branch around a second
    conversion. Their proofs follow those branches separately. *)
Definition straight_conversion k o := match o,k with
  | IntToFloat L Unsigned,_ | FloatToInt _ Unsigned,L => false
  | _,_ => true end.

Lemma float_load_stays rc x k r : stays_on route (rfloat_load rc x k r).
Proof. unfold rfloat_load. destruct k; cbn [sse_class to_xmm xmm_move]; operands. Qed.

Lemma float_stays site rc o k args : straight_conversion k o = true ->
  stays_on route (rfloat_op site rc o k args).
Proof.
  intro Straight. destruct o; cbn [rfloat_op float_arith]; try solve [lines].
  all: destruct args as [|x [|y [|z tail]]]; try solve [lines].
  all: repeat first [apply float_load_stays | apply append_stays | apply load_stays].
  all: try solve [lines].
  all: repeat match goal with
    | c : cond |- _ => destruct c
    | s : signedness |- _ => destruct s
    | f : class |- _ => destruct f
    end; try discriminate;
    cbn [float_integer integer_float float_condition truncate_float convert_integer float_compare
      float_suffix class_half float_bits sse_class from_xmm xmm_move];
    repeat first [apply float_load_stays | progress operands].
Qed.

Lemma int_stays rc o k args dst r s : stays_on route (rint_op_into rc o k args dst r s).
Proof.
  unfold rint_op_into. destruct (class_half k) as [half|]; [|lines].
  destruct o; repeat first [apply add_stays | apply sub_stays | apply mul_stays
    | apply comm_stays; discriminate | apply shift_stays; discriminate | apply extend_stays
    | apply compare_stays | apply division_stays | apply float_stays; reflexivity | progress operands].
Qed.

(** Allocation can call the runtime. We also leave out x87 arithmetic
    and the operations whose proofs follow branches to local labels. *)
Definition straight_assignment k o := negb (x87_op o k) && straight_conversion k o &&
  match o with Alloc _ | SpanTest _ _ => false | _ => true end.

Lemma assignment_stays rc b idx d k o args : straight_assignment k o = true ->
  stays_on route (rlet_lines rc b idx d k o args).
Proof.
  unfold straight_assignment,rlet_lines. rewrite !andb_true_iff.
  intros [[NotX Straight] Op]. apply negb_true_iff in NotX. rewrite NotX.
  destruct (float_compute o k).
  - apply append_stays; [now apply float_stays|]. unfold rstore_key. lines.
  - destruct o; try discriminate; repeat first [apply int_stays | progress operands].
Qed.
End Lines.
