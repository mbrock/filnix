(** A caller passes no arguments to a function pointer. If the pointer
    names the other function in this file, the adapter reports the
    missing arguments before it tries to move six words. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectDynamicForm SelectDynamicExample.
Import ListNotations.
Local Open Scope string_scope.

Definition target := ir_fn{ "local" "wide"(P %"a", P %"b", P %"c") -> RVoid {
  @"entry": => ret void
} }.
Definition md := [IFunc SelectDynamicExample.Source.caller; IFunc target].

Example short_packet : validated md /\ covered family md /\
  (exists lines, compiles_to_amd64 md lines) /\ existsb (fam_dynamic md) (items md) = true.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - split.
    + intros g [E|[E|[]]]; injection E as <-; reflexivity.
    + split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[]].
      * intros [<-|[<-|[]]]; exact I.
      * intros [].
  - split; [|vm_compute; reflexivity].
    exists (match force_pieces (module_code_allocated md) with Some os => output_lines os | None => [] end).
    eexists. vm_compute. easy.
Qed.

(** Three integer arguments fit the caller's registers. The adapter
    would have to pass three pointers to the body, so the same check
    must refuse this call when the argument count matches. *)
Example full_packet : let args := [Arg L (Const 1); Arg L (Const 2); Arg L (Const 3)] in
  exists sig, Abi.call_signature CVoid args = Some sig /\
    SelectDynamicForm.local_path md sig args RVoid (IFunc target) = false.
Proof. eexists. split; [reflexivity|vm_compute; reflexivity]. Qed.
