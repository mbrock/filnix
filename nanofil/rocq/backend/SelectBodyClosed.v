(** A file can define a variadic function that no one calls. The
    linker owes no adapter addresses for that function. When we add a
    caller, the ordinary safety theorem uses the adapter and body links. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Semantics Ops IRNotation.
From Backend Require Import Regs Amd64AuditCompiler Amd64Compiled Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.

Definition next_double := [IFunc ir_fn{ "export" "next_double"(P %"list") -> (RClass Double) {
  @"entry": %"value" : Double = VaArg %"list" => ret %"value"
} }].

Example double_selected : Validate.valid next_double = Some true /\
  match force_pieces (module_code_allocated next_double) with Some _ => True | None => False end /\
  List.length (filter SelectCursorForm.fam_consume (items next_double)) = 1%nat.
Proof. vm_compute. repeat split. Qed.

Definition consume := ir_fn{ "local" "consume"(P %"list") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #8;
    %"q" : A = (Check 0 8 Write 8) %"list";
    (RawStorePointer 0 (Tmp (TAtom "cursor")) (Tmp (TAtom "q")) Validate.store_effects);
    %"a" : L = VaArg %"list";
    %"b" : P = VaArg %"list" => ret %"b"
} }.

(** Five pointers occupy ten words. The adapter puts the last three
    pointers and the hidden [[snapshot]] pointer on the stack. *)
Definition five := ir_fn{ "local" "five"(P %"a", P %"b", P %"c", P %"d", P %"e") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #40;
    %"q" : A = (Check 0 8 Write 8) %"a";
    (RawStorePointer 0 (Tmp (TAtom "cursor")) (Tmp (TAtom "q")) Validate.store_effects) => ret %"e"
} }.
Definition unused := [IFunc ir_fn{ "export" "main"(L %"x") -> (RClass L) {
  @"entry": => ret %"x"
} }; IFunc five].
Definition output := Eval vm_compute in
  match force_pieces (module_code_allocated unused) with Some os => os | None => [] end.

Example unused_safe w : closed_safe w unused (output_lines output).
Proof.
  apply safe_all; [closed_calls|vm_compute; reflexivity| |exists output; vm_compute; now repeat split].
  split; [intros f [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
    intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

(** The two pointers and one integer occupy five machine words.
    The last lower word must travel on the stack before the thunk
    copies it into the argument packet. *)
Definition used := [IFunc ir_fn{ "export" "pass"(P %"list", L %"x", P %"y") -> (RClass P) {
  @"entry": call %"z" : P = $"consume"(P %"list", L %"x", P %"y") => ret %"z"
} }; IFunc consume].
Definition assembly := Eval vm_compute in
  match force_pieces (module_code_allocated used) with Some os => os | None => [] end.

Example pass_safe w table : memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w)
  FileCall.owned (SelectLibrary.links OpenIR.E_safe w table) (sites w) used (output_lines assembly).
Proof.
  apply safe; [intro Needed; discriminate|vm_compute; reflexivity| |exists assembly; vm_compute; now repeat split].
  split; [intros f [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
    intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

(** The caller passes an extra argument. The callee reserves a local
    in its own frame and returns the cursor into the [[snapshot]]. *)
Example nested_local : let md := [IFunc ir_fn{ "export" "send"(L %"x") -> (RClass P) {
    @"entry": call %"result" : P = $"receive"(L %"x") => ret %"result"
  } }; IFunc ir_fn{ "local" "receive"() -> (RClass P) {
    @"entry": alloca "cell" 8; %"cursor" : P = VaArgs #0 => ret %"cursor"
  } }] in validated md /\ all_in_family family md = true.
Proof. vm_compute. now split. Qed.

(** The caller passes a double in an XMM register. The callee reads
    its bits from the [[snapshot]] and returns them as an integer. *)
Definition readback := [IFunc ir_fn{ "export" "pass_bits"(P %"list", Double %"x") -> (RClass L) {
  @"entry": call %"z" : L = $"read_bits"(P %"list", Double %"x") => ret %"z"
} }; IFunc ir_fn{ "local" "read_bits"(P %"list") -> (RClass L) {
  @"entry": %"cursor" : P = VaArgs #8;
    %"q" : A = (Check 0 8 Write 8) %"list";
    (RawStorePointer 0 (Tmp (TAtom "cursor")) (Tmp (TAtom "q")) Validate.store_effects);
    %"value" : Double = VaArg %"list";
    %"bits" : L = Cast %"value" => ret %"bits"
} }].

Example readback_selected : Validate.valid readback = Some true /\
  match force_pieces (module_code_allocated readback) with Some _ => True | None => False end /\
  List.length (filter (fam_variadic readback) (items readback)) = 1%nat /\
  forallb (family readback) (items readback) = true.
Proof. vm_compute. repeat split. Qed.

(** Neither a single nor an extended argument fits this rule. A double
    cannot replace a fixed long even though both occupy one cell. *)
Example refused_arguments v :
  SelectNamedTarget.arguments [P] [Arg P v; Arg Single v] = false /\
  SelectNamedTarget.arguments [P] [Arg P v; Arg Extended v] = false /\
  SelectNamedTarget.arguments [L] [Arg Double v] = false /\
  SelectNamedTarget.arguments [Double] [Arg Double v] = false.
Proof. repeat split. Qed.

(** The adapter rejects an empty packet when it needs the list pointer.
    The proof covers only calls that reach the promotion helper. *)
Definition short := [IFunc ir_fn{ "export" "pass"() -> (RClass P) {
  @"entry": call %"z" : P = $"consume"() => ret %"z"
} }; IFunc consume].

Example too_few : existsb (fun x => match action x with
  | Instruction _ _ _ _ => andb (name_eqb (fn_name (fn x)) (TAtom "pass")) (negb (family short x))
  | _ => false end) (items short) = true.
Proof. vm_compute. reflexivity. Qed.

(** The caller passes ten fixed words and an extra integer. The
    adapter must read three pointers from the [[snapshot]] and
    copy their addresses and bounds to the private stack. *)
Definition wide := [IFunc ir_fn{ "export" "wide"(P %"a", P %"b", P %"c", P %"d", P %"e", L %"x") -> (RClass P) {
  @"entry": call %"z" : P = $"five"(P %"a", P %"b", P %"c", P %"d", P %"e", L %"x") => ret %"z"
} }; IFunc five].
Definition wide_code := Eval vm_compute in
  match force_pieces (module_code_allocated wide) with Some os => os | None => [] end.

Example wide_safe w table : memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w)
  FileCall.owned (SelectLibrary.links OpenIR.E_safe w table) (sites w) wide (output_lines wide_code).
Proof.
  apply safe; [intro Needed; discriminate|vm_compute; reflexivity| |exists wide_code; vm_compute; now repeat split].
  split; [intros f [E|[E|[]]]; injection E as <-; reflexivity|].
  split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
    intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

(** The thunk still has room for only 32 argument cells. *)
Example too_many args sig rc d : List.length args = 33%nat ->
  SelectNamedTarget.accepts wide (TAtom "five") sig args rc d = false.
Proof.
  intro Size. unfold SelectNamedTarget.accepts. cbn zeta. rewrite Size. reflexivity.
Qed.
