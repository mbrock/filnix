(** A [[getter]] can return into a shared [[thunk]]. The processor
    first tries the provider's own listing. If it finds no line there,
    the linker must choose the caller's copy. We report the first call
    to the selected getter that fails either check. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Backend Require Import Asm Layout Amd64File SelectCrossEdge FunctionImage.
From Backend Require ImageFold.
Import ListNotations.
Local Open Scope string_scope.

Fixpoint first (call : line) (ok : nat -> bool) (p : nat) (ls : list line) : option nat :=
  match ls with
  | [] => None
  | l :: rest => if (if ImageFold.line_dec l call then negb (ok p) else false)
                 then Some p else first call ok (S p) rest
  end.

Lemma all_calls call ok ls p : first call ok p ls = None ->
  forall d, nth_error ls d = Some call -> ok (p+d) = true.
Proof.
  revert p. induction ls as [|l ls IH]; intros p Check [|d] At; try discriminate.
  - injection At as Eq. subst l. cbn [first] in Check. destruct (ImageFold.line_dec call call); [|contradiction].
    rewrite Nat.add_0_r. destruct (ok p); [reflexivity|discriminate].
  - cbn [first] in Check. destruct (if ImageFold.line_dec l call then negb (ok p) else false); [discriminate|].
    replace (p+S d) with (S p+d) by lia. now apply IH.
Qed.

Section Image.
Context {count : nat}.
Variable files : Fin.t count -> file.
Variable locate : Z -> option (Fin.t count * nat).
Definition accepts i j p := let x := address_of (addr (files i)) (S p) in
  match locate x, line_at (addr (files j)) x with
  | Some (k,r),None => if Fin.eq_dec i k then Nat.eqb r (S p) else false
  | _,_ => false end.
Definition refusal i n j := first (ins0 "call" [plt (getter_symbol (name_text n))])
  (accepts i j) 0 (code (files i)).
Definition checked i n j := match refusal i n j with None => true | Some _ => false end.

Theorem sound i n j : checked i n j = true -> forall p,
  nth_error (code (files i)) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  getter_return_pc files locate i p j.
Proof.
  unfold checked. destruct (refusal i n j) eqn:Check; [discriminate|]. intros _ p At.
  unfold refusal in Check. pose proof (all_calls _ _ _ _ Check p At) as Ok.
  change (accepts i j p = true) in Ok. unfold accepts in Ok. unfold getter_return_pc.
  cbv zeta in Ok |- *. destruct (locate _) as [[k r]|]; [|discriminate].
  destruct (line_at _ _); [discriminate|]. destruct (Fin.eq_dec i k); [|discriminate].
  apply Nat.eqb_eq in Ok. now subst.
Qed.
End Image.
