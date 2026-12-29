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

(** Three integers fit in the caller's registers. When the count
    matches, the adapter passes three pointers to the body. It needs
    two stack slots for the last pointer. *)
Example full_packet : let args := [Arg L (Const 1); Arg L (Const 2); Arg L (Const 3)] in
  exists sig, Abi.call_signature CVoid args = Some sig /\
    SelectDynamicForm.local_path md sig args RVoid (IFunc target) = true /\
    Layout.stack_bytes (SelectHomes.stack_words target) = 16%Z.
Proof. eexists. split; [reflexivity|vm_compute; now split]. Qed.

(** One argument is too few for either function. With two arguments,
    the first function can ask the runtime to copy them into a
    [[snapshot]]. The second still needs fifteen more arguments. *)
Module Only.
Definition variadic := ir_fn{ "local" "format"(W %"a", W %"b") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #16 => ret void
} }.
Definition fixed := ir_fn{ "local" "long"(W %"a", W %"b", W %"c", W %"d", W %"e", W %"f",
    W %"g", W %"h", W %"i", W %"j", W %"k", W %"l", W %"m", W %"n", W %"o", W %"p", W %"q") -> RVoid {
  @"entry": => ret void
} }.
Definition one := ir_fn{ "export" "apply"(P %"fn") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"fn"; rawcall void %"q"(W #7) => ret void
} }.
Definition two := ir_fn{ "export" "apply"(P %"fn") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"fn"; rawcall void %"q"(W #7, W #9) => ret void
} }.
Definition program f := [IFunc f; IFunc variadic; IFunc fixed].
End Only.

Example generic_only_short : let m := Only.program Only.one in
  validated m /\ existsb (fam_dynamic m) (items m) = true /\ exists lines, compiles_to_amd64 m lines.
Proof.
  intro m. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  exists (match force_pieces (module_code_allocated m) with Some os => output_lines os | None => [] end).
  eexists. vm_compute. easy.
Qed.

Example generic_only_full : let m := Only.program Only.two in
  validated m /\ existsb (fam_dynamic m) (items m) = false /\
  let args := [Arg W (Const 7); Arg W (Const 9)] in
  exists sig, Abi.call_signature CVoid args = Some sig /\
    SelectDynamicForm.local_path m sig args RVoid (IFunc Only.variadic) = false /\
    SelectDynamicForm.local_path m sig args RVoid (IFunc Only.fixed) = true.
Proof. intro m. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. eexists. now repeat split. Qed.
