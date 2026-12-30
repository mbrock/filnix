(** An atomic store copies both halves of a pointer into a box.
    This example sends the source and destination through the same
    [[check]] and helper path as a compiled function. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Ops IRNotation.
From Backend Require Import Regs Gimso Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies SelectClearForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition put := [IFunc ir_fn{ "export" "put"(P %"p", P %"v") -> RVoid {
  @"entry": %"q" : A = (Check 0 8 Write 8) %"p";
    (RawStorePointer 0 (Tmp (TAtom "v")) (Tmp (TAtom "q")) Validate.atomic_store_effects) => ret void
} }].

Definition output := Eval vm_compute in match force_pieces (module_code_allocated put) with
  | Some os => os | None => [] end.

Example selected : existsb fam_atomic_store (items put) = true /\ covered family put.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
Qed.

Example put_safe w : closed_safe w put (output_lines output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity|exact (proj2 selected)|].
  exists output. vm_compute. easy.
Qed.
