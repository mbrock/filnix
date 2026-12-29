(** A C function can test a pointer for null without knowing whether it
    points to data or code. The IR accepts either kind of pointer, but
    the entry condition for [[gimso|GIMSO]] excludes a function
    [[capability]] even when the callee never uses the argument. *)

From Stdlib Require Import List ZArith String.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Gimso SelectDriver SelectFamilies SelectPair SelectRuntime
  Amd64NativeHeap Amd64Checks Amd64Machine Amd64Word Amd64Memory Amd64Procedure SelectRep SelectFootprint.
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

(** The linker puts two function objects at different addresses. Both
    have valid headers. The processor returns the second lower in RCX,
    so changing just the IR function name must invalidate the result. *)
Module FunctionReturn.
Definition f := TAtom "f"%string.
Definition g := TAtom "g"%string.
Definition functions n := if name_eqb n f then Some 4096 else if name_eqb n g then Some 8192 else None.
Definition header bytes b := write_at S64 (write_at S64 bytes (b-16) b) (b-8) (b + 131 * 2^48).
Definition state sp := mkMachine (fun r => match r with RSP => sp | RCX => 8192 | RDX => 123 | _ => 0 end)
  (fun _ => false) (header (header (fun _ => 0) 4096) 8192) (fun _ => true).
Import IRNotation.
Definition echo := ir_fn{ "export" "echo"(P %"x") -> (RClass P) { @"entry": => ret %"x" } }.
Definition request := mkFunctionCall "echo"%string echo [WPtr (mkPtr 123 (Fn g))] ArenaEntry.m (state 256).
Definition returns n := FileCall.result functions request (Returned 0) (state 264)
  (Ret (WPtr (mkPtr 123 (Fn n)))) ArenaEntry.m.
End FunctionReturn.
Import FunctionReturn.

Example same_lower : function_header (state 264) 4096 /\ returns g.
Proof.
  split; [vm_compute; repeat split; easy|].
  split.
  - exists (fun _ => False),(fun _ => false),(fun _ => 0). split.
    + constructor; intros; contradiction.
    + split; [reflexivity|]. split; [reflexivity|]. right. exists g. split; [reflexivity|].
      vm_compute; repeat split; easy.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros r _; destruct r; reflexivity|]. split; reflexivity.
Qed.

Example different_lower : ~ returns f.
Proof. intros (_ & _ & _ & _ & _ & _ & Pin). discriminate Pin. Qed.
