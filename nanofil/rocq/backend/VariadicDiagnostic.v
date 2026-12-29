(** The native cursor helper checks alignment before bounds. The IR
    tests bounds first. Both reject the same invalid list word, but
    they can disagree about the reason when both tests fail. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Ops IRNotation.
From Backend Require Import Gimso Amd64Compiled Amd64AuditCompiler Regs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition md := [IFunc ir_fn{ "export" "next"(P %"list") -> (RClass L) {
  @"entry": %"x" : L = VaArg %"list" => ret %"x"
} }].
Example valid : validated md.
Proof. vm_compute. reflexivity. Qed.
Definition os := Eval vm_compute in match force_pieces (module_code_allocated md) with Some xs => xs | None => [] end.
Example compiled : compiles_to_amd64 md (output_lines os).
Proof. exists os. vm_compute. now repeat split. Qed.
Definition image upper := mkMem (fun x => if x =? 64 then 96 else 0)
  [mkRegion (Oid 64 O) upper Heap Live; mkRegion (Oid 96 O) 104 Heap Live] (fun x => if x =? 64 then Obj (Oid 96 O) else CNone) (fun _ => None).
Example readonly : va_arg_res L (mkPtr 64 (Ro (Oid 64 O))) (image 72) = Some (RTrap Readonly,image 72).
Proof. reflexivity. Qed.
Example misaligned : va_arg_res L (mkPtr 65 (Obj (Oid 64 O))) (image 80) = Some (RTrap Misaligned,image 80).
Proof. reflexivity. Qed.
Example both_fail : va_arg_res L (mkPtr 65 (Obj (Oid 64 O))) (image 72) = Some (RTrap OutOfBounds,image 72).
Proof. reflexivity. Qed.

(** Both cursors name an object with no readable bytes. Only the
    freed object gives the reporter a free flag to test. *)
Definition bad_cursor cap := mkMem (m_bytes (image 72))
  [mkRegion (Oid 64 O) 72 Heap Live; mkRegion (Oid 96 O) 96 Heap Freed] (fun x => if x =? 64 then cap else CNone) (fun _ => None).
Example freed_cursor : va_arg_res W (mkPtr 64 (Obj (Oid 64 O))) (bad_cursor (Obj (Oid 96 O))) =
  Some (RTrap OutOfBounds,bad_cursor (Obj (Oid 96 O))).
Proof. reflexivity. Qed.
Example special_cursor : let m := mkMem (m_bytes (image 72)) [mkRegion (Oid 64 O) 72 Heap Live]
  (fun x => if x =? 64 then Fn (TAtom "next") else CNone) (fun _ => None) in
  va_arg_res W (mkPtr 64 (Obj (Oid 64 O))) m = Some (RTrap OutOfBounds,m).
Proof. reflexivity. Qed.
Example freed_list : let m := bad_cursor (Obj (Oid 96 O)) in
  va_arg_res W (mkPtr 96 (Obj (Oid 96 O))) m = Some (RTrap OutOfBounds,m).
Proof. reflexivity. Qed.

From Backend Require Import SelectFamilies.

(** The caller supplies the list, so this function needs no variadic
    prologue. The ordinary safety theorem covers its cursor read. *)
Example next_safe w : closed_safe w md (output_lines os).
Proof.
  apply safe_all; [closed_calls|exact valid| |exact compiled].
  split; [intros g [E|[]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-.
  intros _ _ _ [<-|[]] [<-|[]]. exact I.
Qed.
