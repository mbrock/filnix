(** A call to a strong label in this file suspends the caller without
    opening a new image account. The caller still owns the [[snapshot]]
    when the callee starts. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage.
From Backend Require ImageLocalBindings ImagePolicy ImageLibrary ImageOpcode Push.
Import ListNotations.
Local Open Scope string_scope.

Section LocalCall.
Context {count : nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z) (i : Fin.t count).
Let ls := code (files i).

Lemma stays op suf args u : image_linked files locate units relocate ->
  ImageLocalBindings.local_line ls (Ins op suf args) = true ->
  ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false.
Proof.
  intros Linked Check. unfold ImageLocalBindings.local_line in Check.
  destruct (String.eqb_spec op "call") as [->|Other]; [|now apply ImageOpcode.ordinary].
  destruct suf,args as [|arg tail]; try discriminate.
  destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
  destruct tail; [|discriminate]. destruct (label_pc _ _) as [p|] eqn:Label; [|discriminate].
  rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Check. destruct Check as [Range Strong].
  assert (No : ~ In (Dir (DWeak (LSym name))) ls).
  { intro Hit. assert (Found : existsb (ImageLocalBindings.weak name) ls = true).
    { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Hit|apply String.eqb_refl]. }
    congruence. }
  exact (ImageLibrary.direct_here files locate i units relocate name p u Linked
    (ImageLocalBindings.no_override files units i name No)
    (ImageLocalBindings.no_outside files locate units relocate i name No) Label Range).
Qed.

Theorem no_push start first owner log p u j q v l : image_linked files locate units relocate ->
  nth_error ls p = Some l -> ImageLocalBindings.local_line ls l = true ->
  ~ Push.crossing files locate relocate start first owner log i p u j q v.
Proof.
  intros Linked At Check (_ & _ & _ & op & suf & args & h & Line & Move).
  fold ls in Line. rewrite Line in At. injection At as <-.
  pose proof (stays _ _ _ u Linked Check) as Here. unfold ImagePolicy.leaves in Here.
  unfold step in Move. destruct (foreign _ _ _ _ _ _) as [[k r]|]; [discriminate|].
  destruct (file_step _ _ _ _ _) as [[[z|[[y| |]| | | | |]] t]|]; try discriminate.
  - destruct (locate y) as [[k r]|]; discriminate.
  - destruct (locate address); discriminate.
Qed.
End LocalCall.
