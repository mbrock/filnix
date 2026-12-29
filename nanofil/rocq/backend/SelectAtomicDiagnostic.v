(** A [[half_check]] tests alignment and the free flag before the
    processor calls the atomic load helper. When two tests fail at
    once, the inline failure path still reports the IR's bounds fault. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Ops IRNotation.
From Backend Require Import Regs Gimso Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies SelectPointerForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition probe := [IFunc ir_fn{ "export" "probe"(P %"p") -> (RClass P) {
  @"entry": %"first" : A = (Check 0 8 Read 8) %"p";
    (Touch (TAtom "first"));
    %"second" : A = (HalfCheck Lower 0 8 Read 8) %"first", %"p";
    %"v" : P = (RawLoadPointer 0 [AtomicRead]) %"second" => ret %"v"
} }].

Definition output := Eval vm_compute in match force_pieces (module_code_allocated probe) with
  | Some os => os | None => [] end.

Example valid_probe : validated probe.
Proof. vm_compute. reflexivity. Qed.

Example compiled : compiles_to_amd64 probe (output_lines output).
Proof. exists output. vm_compute. easy. Qed.

Example selected : existsb fam_pointer_load (items probe) = true /\ covered family probe.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[]]]]]; exact I.
Qed.

Example probe_safe w : closed_safe w probe (output_lines output).
Proof. apply safe_all; [closed_calls|exact valid_probe|exact (proj2 selected)|exact compiled]. Qed.

Definition image hi state := mkMem (fun _ => 0) [mkRegion (global_id 64) hi Heap state] (fun _ => CNone).

Definition lower_test m a :=
  let p := WPtr (mkPtr a (Obj (global_id 64))) in
  op_res (HalfCheck Lower 0 8 Read 8) A [WPtr (mkPtr 64 (Obj (global_id 64))); p] m.

Example misaligned_past_end : let m := image 72 Live in
  half_passes Lower m 65 8 (Obj (global_id 64)) Read 8 = Some (Some false) /\
  lower_test m 65 = Some (OpRes (RTrap OutOfBounds) m).
Proof. split; reflexivity. Qed.

Example freed_at_base : let m := image 64 Freed in
  half_passes Lower m 64 8 (Obj (global_id 64)) Read 8 = Some (Some false) /\
  lower_test m 64 = Some (OpRes (RTrap OutOfBounds) m).
Proof. split; reflexivity. Qed.

(** The lower test alone misses an aligned address just past the end.
    The validator must rule out this [[unchecked]] step. *)
Example missed_upper : let m := image 72 Live in
  half_passes Lower m 72 8 (Obj (global_id 64)) Read 8 = Some (Some true) /\
  lower_test m 72 = Some (OpRes (RUnchecked Half) m).
Proof. split; reflexivity. Qed.
