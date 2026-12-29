(** A C function can test a pointer for null without knowing whether it
    points to data or code. The IR accepts either kind of pointer, but
    the entry condition for [[gimso|GIMSO]] excludes a function
    [[capability]] even when the callee never uses the argument. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Gimso SelectDriver SelectFamilies SelectPair SelectRuntime
  Amd64NativeHeap Amd64Checks.
Import ListNotations.
Local Open Scope Z_scope.

(** The IR can pass a function pointer to [is_null]. The example also
    checks that the validator accepts the function and that the proof
    covers every instruction in its body. *)
Example ir_accepts_function_argument n :
  validated pointer_branch /\ covered family pointer_branch /\
  exists f fr, pointer_branch = [IFunc f] /\
    call_frame f [WPtr (mkPtr 4096 (Fn n))] = Some fr.
Proof.
  split; [exact (proj1 (SelectPair.recognized _ (or_introl eq_refl)))|].
  split; [exact (proj2 (paired_covered _ (or_introl eq_refl)))|].
  eexists. eexists. split; reflexivity.
Qed.

(** The caller must supply a [[lower]] for every pointer argument.
    [native_root] relates that word only to an empty capability or a data object. *)
Example ready_excludes_function_argument w md c n a :
  SelectRuntime.ready w md c -> In (WPtr (mkPtr a (Fn n))) (call_arguments c) -> False.
Proof.
  intros Ready Arg. destruct (initial_call _ _ _ Ready) as
    [[_ (spec & u & _ & _ & _ & _ & (_ & (K & _ & _ & Roots & _) & _) & _)] _].
  destruct Roots as (_ & _ & _ & Args & _). destruct (Args _ Arg) as [_ [lw Root]].
  simpl in Root. inversion Root. unfold object_cap in *.
  match goal with H : (if ?flag then _ else _) = Fn _ |- _ => destruct flag in H; discriminate end.
Qed.
