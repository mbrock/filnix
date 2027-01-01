(** A one-byte local forces the compiler to insert padding before
    the second local. The store and load use the last eight bytes
    of that second object. The same [[check]] fails one word later. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax IRNotation Validate.
From Backend Require Import Regs SelectLocalForm SelectDriver SelectLocalInit Amd64Compiled Amd64AuditCompiler
  Gimso SelectRep SelectFamilies.
From Backend Require Amd64LocalAccessExamples SelectLocalPath SelectLibrary SelectRuntime.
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
  { split; [|split; [reflexivity|split; [|split; [|split; [reflexivity|closed_values]]]]].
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

(** The function writes and reads a pointer while the second root is
    still zero. It then allocates the second object before returning. *)
Definition interleaved := [IFunc ir_fn{ "export" "checked"(P %"p") -> (RClass P) {
  @"entry": alloca "first" 8;
    %"write" : A = (CheckLocal (TAtom "first") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects);
    %"read" : A = (CheckLocal (TAtom "first") 0 8 Read 8);
    %"out" : P = (RawLoadPointer 0 local_load_effects) %"read";
    alloca "second" 1 => ret %"out"
} }].

Definition interleaved_output := Eval vm_compute in
  match force_pieces (module_code_allocated interleaved) with Some os => os | None => [] end.

Example after_check w : closed_safe w interleaved (output_lines interleaved_output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists interleaved_output; vm_compute; easy].
  split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
  intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; exact I.
Qed.

(** The entry check permits an intervening store. The [[validator]]
    still rejects a store that names the object not yet allocated. *)
Example before_own_declaration : let f := ir_fn{ "local" "early"() -> RVoid {
  @"entry": alloca "first" 8; %"q" : A = (CheckLocal (TAtom "second") 0 8 Write 8);
    store Wl [%"q" + 0] <- #7; alloca "second" 8 => ret void
} } in SelectLocalPrefix.once f = true /\ valid_locals f = false.
Proof. vm_compute. split; reflexivity. Qed.

Example back_edge : SelectLocalPrefix.once ir_fn{ "local" "again"() -> RVoid {
  @"entry": alloca "cell" 8 => goto poll "entry"
} } = false.
Proof. reflexivity. Qed.

Example after_jump : SelectLocalPrefix.once ir_fn{ "local" "later"() -> RVoid {
  @"entry": => goto "body";
  @"body": alloca "cell" 8 => ret void
} } = false.
Proof. reflexivity. Qed.

(** Each caller adds one to the result after the callee releases its local.
    The second callee stores a pointer, so the local must also hold its
    [[capability]] until the load. *)
Definition caller := ir_fn{ "export" "parent"(L %"x") -> (RClass L) {
  @"entry": call %"r" : L = $"child"(L %"x");
    %"answer" : L = Add %"r", #1 => ret %"answer"
} }.

Definition direct := [IFunc caller; IFunc ir_fn{ "export" "child"(L %"arg") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    store Wl [%"write" + 0] <- %"arg";
    %"read" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"out" : L = (RawLoad LdL 0) %"read" => ret %"out"
} }].

Definition pointer_caller := ir_fn{ "export" "parent"(P %"x") -> (RClass L) {
  @"entry": call %"r" : L = $"child"(P %"x");
    %"answer" : L = Add %"r", #1 => ret %"answer"
} }.

Definition direct_pointer := [IFunc pointer_caller; IFunc ir_fn{ "export" "child"(P %"arg") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "arg")) (Tmp (TAtom "write")) local_store_effects);
    %"read" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"ptr" : P = (RawLoadPointer 0 local_load_effects) %"read";
    %"out" : L = Ptoi %"ptr" => ret %"out"
} }].

Definition direct_output := Eval vm_compute in
  match force_pieces (module_code_allocated direct) with Some os => os | None => [] end.
Definition direct_pointer_output := Eval vm_compute in
  match force_pieces (module_code_allocated direct_pointer) with Some os => os | None => [] end.

Definition direct_safe w f md os := memory_safe OpenIR.E_safe (SelectRuntime.honest w)
  (from_entry (SelectRuntime.ready w) f) FileCall.owned
  (SelectLibrary.links_on (fun _ => true) OpenIR.E_safe w (fun _ => None)) (SelectFamilies.sites w) md (output_lines os).

Local Ltac check_direct os :=
  unfold direct_safe; apply safe_scoped_entry;
  [intro Needed; assumption || discriminate | vm_compute; reflexivity | now left | reflexivity | | exists os; vm_compute; easy];
  split; [intros g [E|[E|[]]]; injection E as <-; reflexivity|];
  split; [|vm_compute; easy];
  intros g pl rc bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[]] I0;
  repeat destruct I0 as [<-|I0]; first [exact I | inversion I0].

Example child_local w : direct_safe w caller direct direct_output.
Proof. check_direct direct_output. Qed.

Example child_pointer w : direct_safe w pointer_caller direct_pointer direct_pointer_output.
Proof. check_direct direct_pointer_output. Qed.

Definition word_caller := ir_fn{ "export" "parent"(W %"x") -> (RClass W) {
  @"entry": call %"r" : W = $"child"(W %"x");
    %"answer" : W = Add %"r", #1 => ret %"answer"
} }.

Definition word_child := ir_fn{ "export" "child"(W %"arg") -> (RClass W) {
  @"entry": alloca "cell" 4;
    %"write" : A = (CheckLocal (TAtom "cell") 0 4 Write 4);
    store Ww [%"write" + 0] <- %"arg";
    %"read" : A = (CheckLocal (TAtom "cell") 0 4 Read 4);
    %"out" : W = (RawLoad (LdNarrow Sw) 0) %"read" => ret %"out"
} }.

Definition direct_word := [IFunc word_caller; IFunc word_child].
Definition word_output := Eval vm_compute in
  match force_pieces (module_code_allocated direct_word) with Some os => os | None => [] end.

Example child_word w : direct_safe w word_caller direct_word word_output.
Proof. check_direct word_output. Qed.

Definition void_caller := ir_fn{ "export" "parent"(L %"x") -> (RClass L) {
  @"entry": call void $"child"(L %"x") => ret #7
} }.

Definition direct_void := [IFunc void_caller; IFunc ir_fn{ "export" "child"(L %"arg") -> RVoid {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    store Wl [%"write" + 0] <- %"arg" => ret void
} }].

Definition void_output := Eval vm_compute in
  match force_pieces (module_code_allocated direct_void) with Some os => os | None => [] end.

Example child_void w : direct_safe w void_caller direct_void void_output.
Proof. check_direct void_output. Qed.

(** The first caller names the function before it checks the pointer.
    The next two callers receive a pointer as an argument. The extra
    word forces the last call through the generic adapter. *)
Definition known := ir_fn{ "export" "parent"(W %"x") -> (RClass W) {
  @"entry": %"fn" : P = Copy $"child"; %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x") => ret %"r"
} }.
Definition matched := ir_fn{ "export" "parent"(P %"fn", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x") => ret %"r"
} }.
Definition extra := ir_fn{ "export" "parent"(P %"fn", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x", W #9) => ret %"r"
} }.

(** The variadic child receives a [[snapshot]] of the arguments.
    It stores the named argument in its own local before returning it. *)
Definition variadic_child := ir_fn{ "local" "child"(W %"arg") -> (RClass W) {
  @"entry": alloca "cell" 4;
    %"cursor" : P = VaArgs #8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 4 Write 4);
    store Ww [%"write" + 0] <- %"arg";
    %"read" : A = (CheckLocal (TAtom "cell") 0 4 Read 4);
    %"out" : W = (RawLoad (LdNarrow Sw) 0) %"read" => ret %"out"
} }.

Definition indirect_safe w f g := let md := [IFunc f; IFunc g] in
  direct_safe w f md (match force_pieces (module_code_allocated md) with Some os => os | None => [] end).

Local Ltac check_indirect :=
  unfold indirect_safe; cbv zeta; match goal with |- direct_safe _ _ _ ?os => check_direct os end.

Example known_child w : indirect_safe w known word_child.
Proof. check_indirect. Qed.
Example matching_child w : (forall b, ~ SelectRuntime.outside_function w b) -> indirect_safe w matched word_child.
Proof. intro Empty. check_indirect. Qed.
Example adapted_child w : (forall b, ~ SelectRuntime.outside_function w b) -> indirect_safe w extra word_child.
Proof. intro Empty. check_indirect. Qed.
Example promoted_child w : (forall b, ~ SelectRuntime.outside_function w b) -> indirect_safe w extra variadic_child.
Proof. intro Empty. check_indirect. Qed.

(** A callback can run between two declarations. The child allocates
    its own local before the caller resumes and initializes the second
    [[root]]. Only the checker for borrowed frames admits this call. *)
Definition pending := ir_fn{ "export" "parent"(P %"fn", W %"x") -> (RClass W) {
  @"entry": alloca "first" 8; %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x"); alloca "second" 4 => ret %"r"
} }.
Definition callbacks := [IFunc pending; IFunc word_child].
Definition callback_output := Eval vm_compute in
  match force_pieces (module_code_allocated callbacks) with Some os => os | None => [] end.

Example after_indirect ge w table : (forall b, ~ SelectRuntime.outside_function w b) ->
  all_in_family family callbacks = false /\
  memory_safe Flavours.flagged (SelectRuntime.honest w)
    (from_entry (SelectLibrarySite.caller_ready ge w) pending) FileCall.owned
    (SelectLibrarySite.links ge (fun _ => true) w table) (sites w) callbacks (output_lines callback_output).
Proof.
  intro Empty. split; [vm_compute; reflexivity|].
  apply safe_library_entry; [intro; exact Empty|vm_compute; reflexivity|now left|reflexivity| |exists callback_output; vm_compute; easy].
  apply SelectScope.whole. split; [intros g [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity].
  intros g pl rc bs b i [E|[E|[]]]; injection E as <-; intros _ _ _ [<-|[]] I0;
    repeat destruct I0 as [<-|I0]; first [exact I | inversion I0].
Qed.
