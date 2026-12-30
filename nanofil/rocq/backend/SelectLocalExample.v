(** A one-byte local forces the compiler to insert padding before
    the second local. The store and load use the last eight bytes
    of that second object. The same [[check]] fails one word later. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation Validate.
From Backend Require Import Regs SelectLocalForm SelectDriver SelectLocalInit Amd64Compiled Amd64AuditCompiler
  Gimso SelectFamilies.
From Backend Require Amd64LocalAccessExamples SelectLocalPath.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition scalar (off : Z) := [IFunc ir_fn{ "export" "scalar"(L %"arg") -> (RClass L) {
  @"entry": alloca "one" 1; alloca "cell" 16;
    %"write" : A = (CheckLocal (TAtom "cell") off 8 Write 8);
    (RawStore Wl 0 (Tmp (TAtom "arg")) (Tmp (TAtom "write")));
    %"read" : A = (CheckLocal (TAtom "cell") off 8 Read 8);
    %"out" : L = (RawLoad LdL 0) %"read" => ret %"out"
} }].

Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated (scalar 8)) with Some os => os | None => [] end.

Example two_locals w : closed_safe w (scalar 8) (output_lines output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists output; vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; exact I.
Qed.

(** The heap allocator must leave the local's reservation intact.
    The function takes a [[poll]] after it initializes the local. *)
Example heap_first w : closed_safe w SelectLocalPath.program SelectLocalPath.code.
Proof.
  apply safe_all; [closed_calls|exact SelectLocalPath.validated| |exact SelectLocalPath.compiled].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]]; [intros [<-|[<-|[]]]; exact I|intros []].
Qed.

(** The [[getter]] can publish the global between a store to a local
    and a load from it. The caller must still read the original word. *)
Definition across_getter := [IFunc ir_fn{ "export" "across"(L %"arg") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    store Wl [%"write" + 0] <- %"arg";
    %"p" : P = Copy $"g";
    %"q" : A = (Check 0 1 Write 1) %"p";
    store Wb [%"q" + 0] <- #1;
    %"read" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"out" : L = (RawLoad LdL 0) %"read" => ret %"out"
} }; IData (TAtom "g") LLocal 16 [Zero 16]].

Definition getter_output := Eval vm_compute in
  match force_pieces (module_code_allocated across_getter) with Some os => os | None => [] end.

Example publication w : closed_safe w across_getter (output_lines getter_output).
Proof.
  apply safe_all; [|vm_compute; reflexivity| |exists getter_output; vm_compute; easy].
  { split; [|split; [reflexivity|split; [|split; [|reflexivity]]]].
    - intros n ((f & b & d & args & [E|[E|[]]] & Block & Inst) & _); [injection E as <-|discriminate].
      destruct Block as [<-|[]]. repeat (destruct Inst as [Bad|Inst]; [discriminate|]). contradiction.
    - intros (_ & _ & _ & _ & f & b & src & [E|[E|[]]] & Block & Inst & _); [injection E as <-|discriminate].
      destruct Block as [<-|[]]. repeat (destruct Inst as [Bad|Inst]; [discriminate|]). contradiction.
    - intros n g (_ & _ & f & b & d & args & [E|[E|[]]] & Block & Inst); [injection E as <-|discriminate].
      destruct Block as [<-|[]]. repeat (destruct Inst as [Bad|Inst]; [discriminate|]). contradiction. }
  split; [intros g [E|[E|[]]]; [injection E as <-; reflexivity|discriminate]|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[E|[]]]; [injection E as <-|discriminate].
  intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; exact I.
Qed.

Definition rejected md := valid md = Some true /\
  match force_pieces (module_code_allocated md) with Some _ => True | None => False end /\
  existsb fam_local_access (items md) = false /\ all_in_family family md = false.

Example outside : rejected (scalar 16).
Proof. vm_compute. repeat split. Qed.
Example misaligned : rejected (scalar 1).
Proof. vm_compute. repeat split. Qed.
Example misaligned_pointer : rejected (Amd64LocalAccessExamples.save_module 1).
Proof. vm_compute. repeat split. Qed.

(** The last aligned word holds a pointer. The result carries the
    same [[capability]] as the argument. *)
Definition pointer_output := Eval vm_compute in
  match force_pieces (module_code_allocated (Amd64LocalAccessExamples.save_module 8)) with Some os => os | None => [] end.

Example pointer w : closed_safe w (Amd64LocalAccessExamples.save_module 8) (output_lines pointer_output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists pointer_output; vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[]]]]]]; exact I.
Qed.

(** The function stops using its argument before the [[poll]]. It
    overwrites one byte of the address, then reads the pointer from
    the local with its original [[lower]]. *)
Definition across_poll := [IFunc ir_fn{ "export" "remember"(P %"p") -> (RClass P) {
  @"entry": alloca "cell" 9;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects);
    %"byte" : A = (CheckLocal (TAtom "cell") 0 1 Write 1);
    store Wb [%"byte" + 0] <- #7 => goto poll "exit";
  @"exit": %"read" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"out" : P = (RawLoadPointer 0 local_load_effects) %"read" => ret %"out"
} }].

Definition poll_output := Eval vm_compute in
  match force_pieces (module_code_allocated across_poll) with Some os => os | None => [] end.

Example pointer_poll w : closed_safe w across_poll (output_lines poll_output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists poll_output; vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[<-|[]]].
  - intros [<-|[<-|[<-|[<-|[<-|[]]]]]]; exact I.
  - intros [<-|[<-|[]]]; exact I.
Qed.

Example late_allocation : let md := [IFunc ir_fn{ "export" "late"() -> (RClass L) {
  @"entry": %"n" : L = Add #2, #3; alloca "one" 8 => ret %"n"
} }] in valid md = Some true /\ existsb fam_local (items md) = true.
Proof. vm_compute. repeat split. Qed.

Example after_check : SelectLocalPrefix.once ir_fn{ "local" "checked"() -> RVoid {
  @"entry": alloca "first" 8; %"q" : A = (CheckLocal (TAtom "first") 0 8 Read 8);
    alloca "second" 8 => ret void
} } = false.
Proof. reflexivity. Qed.

Example after_indirect : SelectLocalPrefix.once ir_fn{ "local" "indirect"(P %"p") -> RVoid {
  @"entry": %"f" : F = CheckFunction %"p"; rawcall void %"f"(); alloca "cell" 8 => ret void
} } = false.
Proof. reflexivity. Qed.

Example after_jump : SelectLocalPrefix.once ir_fn{ "local" "later"() -> RVoid {
  @"entry": => goto "body";
  @"body": alloca "cell" 8 => ret void
} } = false.
Proof. reflexivity. Qed.
