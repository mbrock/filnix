(** The addresses in a listing must agree with the linked instruction
    boundaries. An [[external-call|external call]] saves the end of its own encoding, even if the
    next line is a label. The ELF reader supplies the starting offset
    and byte length of each instruction. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Amd64File ImageLines.
Import ListNotations.
Local Open Scope Z_scope.

Definition observations := list (option (positive * positive)).
Definition agrees (l : line) (xs : rows) (obs : option (positive * positive)) :=
  match l,obs with
  | Ins op _ _,Some (start,width) => (offset xs O =? Z.pos start) &&
      (negb (String.eqb op "call") || (offset xs 1 =? Z.pos start + Z.pos width))
  | Fixed _,Some (start,_) => offset xs O =? Z.pos start
  | Label _,None | Dir _,None => true
  | _,_ => false end.
Fixpoint replay (code : list line) (xs : rows) (obs : observations) :=
  match code,xs,obs with
  | [],[],[] => true
  | l::ls,_::ys,o::os => agrees l xs o && replay ls ys os
  | _,_,_ => false end.

Lemma replay_at n code xs obs l : replay code xs obs = true -> nth_error code n = Some l ->
  exists o, nth_error obs n = Some o /\ agrees l (skipn n xs) o = true.
Proof.
  revert code xs obs. induction n; intros [|h t] [|x xs] [|o os] H L; try discriminate;
    cbn [replay] in H; apply andb_true_iff in H as [Start Next].
  - injection L as <-. now exists o.
  - exact (IHn _ _ _ Next L).
Qed.

Lemma instruction code xs obs n op suf args : replay code xs obs = true ->
  nth_error code n = Some (Ins op suf args) ->
  exists start width, nth_error obs n = Some (Some (start,width)) /\
    offset xs n = Z.pos start /\ (op = "call"%string -> offset xs (S n) = Z.pos start + Z.pos width).
Proof.
  intros H L. destruct (replay_at _ _ _ _ _ H L) as ([[a w]|] & E & Test); [|discriminate].
  cbn [agrees] in Test. apply andb_true_iff in Test as [Hit End]. apply Z.eqb_eq in Hit.
  exists a,w. split; [exact E|]. unfold offset. rewrite (head_at xs n). split; [exact Hit|].
  intros ->. change ((offset (skipn n xs) 1 =? Z.pos a + Z.pos w) = true) in End.
  apply Z.eqb_eq in End. unfold offset in End.
  rewrite (head_at xs (S n)). rewrite (head_at _ 1),skipn_skipn in End. exact End.
Qed.

Lemma continuation {rt code} (a : addresses rt code) bias xs obs n suf args :
  (forall p, address_of a p = bias + offset xs p) -> replay code xs obs = true ->
  nth_error code n = Some (Ins "call" suf args) ->
  exists start width, nth_error obs n = Some (Some (start,width)) /\
    address_of a n = bias + Z.pos start /\ address_of a (S n) = address_of a n + Z.pos width.
Proof.
  intros Addr H L. destruct (instruction _ _ _ _ _ _ _ H L) as (s & w & E & Start & End).
  exists s,w. rewrite !Addr,Start,(End eq_refl). split; [exact E|]. split; [reflexivity|lia].
Qed.

(** A return can land on a label that shares its address with the next
    instruction. Selecting the instruction instead would lose the exact
    continuation that the caller needs. *)
Section SharedReturn.
Local Open Scope string_scope.
Local Open Scope positive_scope.
Let call := Ins "call" None [OSym (ELit (LSym "dest"))].
Let code := [call; Label (LSym "after"); Ins "ret" None []].
Let points : rows := [(10,true);(15,true);(15,false)].

Example through_label : checked code points = true /\
  replay code points [Some (10,5);None;Some (15,1)] = true.
Proof. vm_compute. easy. Qed.
Example wrong_width : replay code points [Some (10,4);None;Some (15,1)] = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_return : checked code [(10,true);(15,false);(15,true)] = false.
Proof. vm_compute. reflexivity. Qed.
End SharedReturn.
