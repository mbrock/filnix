(** A program can check an entire array before it reads one element.
    The compiler can then reuse the earlier [[check]] or repeat it
    for that element. We show when the two choices give the same
    result, even if the program freed the array between checks. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Renew.
From Backend Require Import Amd64Checks Amd64NativeHeap SelectFootprint.
Import ListNotations.
Local Open Scope Z_scope.

(** Once a program frees an object, no byte lies inside it. Both
    checks therefore report a bounds error. If the object is still
    live, a bounds error means the earlier check did not cover
    the bytes we need. We rule out that case below. *)
Lemma renewal_result K m ro arrays v lw c x n r al result :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m x c n r al = Some result ->
  renew_res result (mkPtr x c) m = Some (checked_res result (WPtr (mkPtr x c))) \/
  renew_res result (mkPtr x c) m = Some (RUnchecked Span).
Proof.
  intros Heap [Lower|[(f & -> & _)|[(d & -> & _)|(k & i & -> & _)]]] Pos Access.
  4: { inversion Access. now right. }
  3: { inversion Access. now right. }
  2: { inversion Access. now right. }
  assert (Object : c = CNone \/ exists b obj, c = object_cap b (ro b) /\
    object_region b (m_regions m) = Some obj /\ (r_life obj = Freed -> r_end obj = addr b)).
  { destruct Lower as [[Root Kept]|(b & obj & Found & _ & End & Eq & _)].
    - destruct Root as [|b obj Found]; [now left|]. right. exists b,obj.
      split; [reflexivity|]. split; [exact Found|].
      destruct Kept as [Bad|Keep]; [destruct (ro b); discriminate|].
      destruct Keep as (i & EqCap & Keep). assert (i = b) by (unfold object_cap in EqCap; destruct (ro b), (ro i); congruence). subst i.
      exact (freed_end _ _ _ _ (headers_on _ _ _ _ _ Heap b obj Keep Found)).
    - right. exists b,obj. auto. }
  destruct Object as [->|(b & obj & -> & Found & End)].
  - inversion Access. now right.
  - destruct (r_life obj) eqn:Life.
    + destruct result as [|why|]; [left; reflexivity| |left; reflexivity].
      destruct why; try (left; reflexivity); destruct (ro b); right; cbn [renew_res object_cap ptr_cap]; now rewrite Found,Life.
    + rewrite (empty_access _ _ _ _ _ _ _ _ Found (End eq_refl) Pos) in Access.
      injection Access as <-. left. destruct (ro b); cbn [renew_res object_cap ptr_cap]; now rewrite Found,Life.
Qed.

(** A program can check the first and last elements separately.
    To read an element between them, it can use both checks together
    if they refer to the same array. The list records which earlier
    checks the program uses. *)
Definition renewal_op n r al (prior : list name) :=
  match prior with
    | [] => Check 0 n r al
    | [_] => Renew 0 n r al
    | _ => RenewHull 0 n r al
  end.

Definition renewed q p n r al prior := Let q A (renewal_op n r al prior) (map Tmp prior ++ [Tmp p]).

Lemma renewal_instruction ge fr m q p n r al prior x c result K ro arrays v lw :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  lookup p (fr_env fr) = Some (WPtr (mkPtr x c)) -> raw_address x 0 = x ->
  access_res m x c n r al = Some result -> (length prior <= 2)%nat ->
  (prior <> [] -> (forall why, inst_step ge fr m (renewed q p n r al prior) <> Some (IStop (Unchecked why))) /\
    Forall (fun i => exists prev, lookup i (fr_env fr) = Some (WPtr prev) /\ ptr_cap prev = c) prior) ->
  inst_step ge fr m (renewed q p n r al prior) =
    Some (bind_res q (checked_res result (WPtr (mkPtr x c))) (fr_env fr) (fr_locals fr) m).
Proof.
  intros Heap Lower Pos Input Exact Access Count Previous.
  destruct prior as [|i tail].
  - cbn [renewed renewal_op map app inst_step op_arg_classes map2_option value_x]. rewrite Input.
    cbn [word_at_class op_res op_res_int ptr_addr ptr_cap]. now rewrite Z.sub_0_r,Exact,Access.
  - destruct (Previous ltac:(discriminate)) as [Safe Earlier]. specialize (Safe Span).
    apply Forall_cons_iff in Earlier as [([a cap] & First & Eq) Earlier]. cbn in Eq. subst cap.
    destruct tail as [|j [|k tail]]; [|apply Forall_cons_iff in Earlier as [([b cap] & Second & Eq) _]; cbn in Eq; subst cap|repeat apply le_S_n in Count; inversion Count].
    all: cbn [renewed renewal_op map app inst_step op_arg_classes map2_option value_x] in Safe |- *;
      rewrite First, ?Second, Input in Safe |- *;
      cbn [word_at_class op_res op_res_int ptr_addr ptr_cap] in Safe |- *;
      rewrite Renew.cap_eqb_refl in Safe |- *; cbn [andb] in Safe |- *;
      rewrite Z.sub_0_r,Exact,Access in Safe |- *;
      destruct (renewal_result _ _ _ _ _ _ _ _ _ _ _ _ Heap Lower Pos Access) as [Good|Bad];
      [now rewrite Good|exfalso; apply Safe; now rewrite Bad].
Qed.
