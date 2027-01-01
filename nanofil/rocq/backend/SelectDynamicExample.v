(** This caller receives a pointer from outside the module. The compiler
    cannot recover the function name from a copy instruction. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax IRNotation Values Semantics.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary SelectRuntime SelectInstall SelectHomes SelectWire SelectDynamicForm Amd64Machine Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope string_scope.
Module Source.
Definition caller := ir_fn{ "export" "caller"(P %"p") -> RVoid {
  @"entry": %"q" : F = CheckFunction %"p"; rawcall void %"q"() => ret void
} }.
Definition md := [IFunc caller].
End Source.

Example guard : SelectImport.needs_dynamic Source.md = true /\
  existsb (fam_dynamic Source.md) (items Source.md) = true /\ existsb (fam_fast Source.md) (items Source.md) = false.
Proof. vm_compute. now repeat split. Qed.

(** A fast signature cannot distinguish a narrow integer from a wide
    one. We hold the tag fixed so a different argument count or a
    pointer in place of the integer must fail the parameter check. *)
Module Width.
Definition caller := ir_fn{ "export" "send"(P %"fn", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(P %"fn", W %"x") => ret %"r"
} }.
Definition target := ir_fn{ "local" "receive"(P %"p", L %"x") -> (RClass L) {
  @"entry": => ret %"x"
} }.
Definition program := [IFunc caller; IFunc target].
Definition accepts args := SelectDynamicForm.local_path program 2529 args (RClass W) (IFunc target).
End Width.

Example matched_tag : validated Width.program /\ existsb (fam_dynamic Width.program) (items Width.program) = true /\
  Width.accepts [Arg P (Const 0); Arg W (Const 1)] = true /\
  Width.accepts [Arg P (Const 0); Arg P (Const 1)] = false /\ Width.accepts [Arg P (Const 0)] = false.
Proof. vm_compute. now repeat split. Qed.

(** The caller reads a long. A word result takes the fast path because
    both integer widths share a signature. A double takes the adapter
    path, which must save all 64 bits from XMM0. *)
Module Returns.
Definition caller := ir_fn{ "export" "send"(P %"fn", L %"x") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(L %"x") => ret %"r"
} }.
Definition narrow := ir_fn{ "local" "narrow"(W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }.
Definition bits := ir_fn{ "local" "bits"(L %"x") -> (RClass Double) {
  @"entry": %"d" : Double = Cast %"x" => ret %"d"
} }.
Definition md := [IFunc caller; IFunc narrow; IFunc bits].
Definition other k := ir_fn{ "local" "other"(L %"x") -> (RClass k) {
  @"entry": %"value" : k = (IntToFloat L Signed) %"x" => ret %"value"
} }.
Definition accepts k := let code := [IFunc caller; IFunc (other k)] in existsb (fam_dynamic code) (items code).
End Returns.

Example selected : validated Returns.md /\
  (match force_pieces (module_code_allocated Returns.md) with Some _ => True | None => False end) /\
  existsb (fam_dynamic Returns.md) (items Returns.md) = true /\ forallb (family Returns.md) (items Returns.md) = true.
Proof. vm_compute. now repeat split. Qed.

Example result_classes : validated [IFunc Returns.caller; IFunc (Returns.other Single)] /\
  Returns.accepts Double = true /\ Returns.accepts Single = false /\ Returns.accepts Extended = false.
Proof. vm_compute. now repeat split. Qed.

(** The caller casts the returned double back to a long. A matching
    target returns the bits in XMM0. The integer target returns them
    through the adapter's first buffer word. *)
Module DoubleBits.
Definition send := ir_fn{ "export" "send"(P %"fn", L %"x", L %"y") -> (RClass L) {
  @"entry": %"a" : Double = Cast %"x"; %"b" : Double = Cast %"y";
    %"q" : F = CheckFunction %"fn";
    rawcall %"r" : Double = %"q"(Double %"a", Double %"b");
    %"bits" : L = Cast %"r" => ret %"bits"
} }.
Definition first k := ir_fn{ "local" "first"(k %"x", k %"y") -> (RClass k) {
  @"entry": => ret %"x"
} }.
Definition program k := [IFunc send; IFunc (first k)].
End DoubleBits.
Import DoubleBits.

Example double_routes : forall k, k = Double \/ k = L -> validated (program k) /\
  existsb (fam_dynamic (program k)) (items (program k)) = true /\
  all_in_family family (program k) = true.
Proof. intros k [->| ->]; vm_compute; now repeat split. Qed.

Example double_safe k (K : k = Double \/ k = L) : exists lines, compiles_to_amd64 (program k) lines /\
  forall w imports, (forall b, ~ SelectRuntime.outside_function w b) ->
  memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) (program k) lines.
Proof.
  destruct (double_routes k K) as (Valid & _ & Checked).
  assert (Covered : covered family (program k)).
  { split.
    - intros g [E|[E|[]]]; injection E as <-; destruct K as [->| ->]; reflexivity.
    - split; [|exact Checked]. intros g pl rc bs b i [E|[E|[]]]; injection E as <-;
        intros _ _ _ B I; cbn [fn_blocks send first In] in B;
        destruct B as [<-|[]]; cbn [b_insts In] in I; repeat destruct I as [<-|I]; contradiction || exact Logic.I. }
  assert (Labels : match force_pieces (module_code_allocated (program k)) with
    | Some os => Amd64Labels.unique_labels (output_lines os) | None => false end = true)
    by (destruct K as [->| ->]; vm_compute; reflexivity).
  destruct (force_pieces (module_code_allocated (program k))) as [os|] eqn:Code; [|discriminate].
  set (lines := output_lines os).
  assert (Built : compiles_to_amd64 (program k) lines) by (exists os; auto).
  exists lines. split; [exact Built|]. intros w imports Empty. exact (SelectFamilies.safe OpenIR.E_safe w imports _ lines (fun _ => Empty) Valid Covered Built).
Qed.

(** Lua calls its writer with four arguments. We must check every
    local target, including the two-argument function that writes a
    number. The proof does not predict which target the writer names. *)
Module Writer.
Definition caller := ir_fn{ "export" "send"(P %"fn", P %"out", P %"data", L %"n", P %"ctx") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(P %"out", P %"data", L %"n", P %"ctx") => ret %"r"
} }.
Definition number := ir_fn{ "local" "number"(P %"out", Double %"x") -> RVoid {
  @"entry": => ret void
} }.
Definition single := ir_fn{ "local" "single"(P %"out", Single %"x") -> RVoid {
  @"entry": => ret void
} }.
Definition swapped := ir_fn{ "local" "swapped"(Double %"x", P %"out") -> RVoid {
  @"entry": => ret void
} }.
Definition status := ir_fn{ "local" "status"(P %"out", Double %"x") -> (RClass W) {
  @"entry": => ret #1
} }.
Definition extended := ir_fn{ "local" "extended"(Extended %"x") -> RVoid {
  @"entry": => ret void
} }.
Definition reserved := ir_fn{ "local" "reserved"(Double %"x") -> RVoid {
  @"entry": alloca "cell" 8 => ret void
} }.
Definition program g := [IFunc caller; IFunc g].
Definition accepts g := existsb (fam_dynamic (program g)) (items (program g)).
End Writer.

Example writer_targets : validated (Writer.program Writer.number) /\ Writer.accepts Writer.number = true /\
  Writer.accepts Writer.swapped = true /\ Writer.accepts Writer.status = true /\
  Writer.accepts Writer.single = false /\ Writer.accepts Writer.extended = false /\ Writer.accepts Writer.reserved = true.
Proof. vm_compute. now repeat split. Qed.

(** Why does the checker accept the public call but reject the private
    one? The caller runs out of argument registers and puts two doubles
    and an integer on the stack. The private entry moves the doubles
    into RSI and RAX. The checker cannot yet follow them from those
    registers to their assigned slots. *)
Module Banks.
Definition full := ir_fn{ "local" "full"(Double %"a", Double %"b", L %"c", Double %"d", Double %"e", L %"f",
    Double %"g", Double %"h", L %"i", Double %"j", Double %"k", L %"l") -> (RClass L) {
  @"entry": => ret %"l"
} }.
Definition overflow := ir_fn{ "local" "overflow"(Double %"a", Double %"b", L %"c", Double %"d", Double %"e", L %"f",
    Double %"g", Double %"h", L %"i", Double %"j", Double %"k", L %"l", Double %"m", Double %"n", L %"o") -> (RClass L) {
  @"entry": => ret %"o"
} }.
Definition public := mkFunc (fn_name overflow) (TAtom "export") (fn_ret overflow) (fn_params overflow) (fn_blocks overflow).
Definition accepts g := let args := repeat (Arg L (Const 1)) (List.length (fn_params g)) in
  match Abi.call_signature (CResult (TAtom "r") L) args with
  | Some sig => SelectDynamicForm.local_path [IFunc g] sig args (RClass L) (IFunc g)
  | None => false end.
End Banks.

Example mixed_slots : SelectHomes.stack_words Banks.full = 0%Z /\ SelectHomes.stack_words Banks.overflow = 3%Z /\
  Banks.accepts Banks.full = true /\ Banks.accepts Banks.public = true /\
  SelectWire.direct_mode [IFunc Banks.overflow] Banks.overflow = true /\ Banks.accepts Banks.overflow = false.
Proof. vm_compute. now repeat split. Qed.

(** The safety theorem covers this caller without knowing which
    function the pointer names or whether the check will succeed. *)
Example parameter_safe : validated Source.md /\ exists lines, compiles_to_amd64 Source.md lines /\
  forall w imports, (forall b, ~ SelectRuntime.outside_function w b) ->
  memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) Source.md lines.
Proof.
  assert (V : validated Source.md) by (vm_compute; reflexivity).
  assert (Covered : covered family Source.md).
  { split.
    - intros g [E|[]]. injection E as <-. reflexivity.
    - split; [|vm_compute; reflexivity]. intros g p r bs b i [E|[]]. injection E as <-.
      intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I. }
  split; [exact V|].
  set (lines := match force_pieces (module_code_allocated Source.md) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 Source.md lines) by (eexists; vm_compute; easy).
  exists lines. split; [exact Built|]. intros w imports Empty. exact (SelectFamilies.safe OpenIR.E_safe w imports Source.md lines (fun _ => Empty) V Covered Built).
Qed.

Local Open Scope Z_scope.
(** The caller keeps six integers live across the indirect call.
    It saves the answer on the stack while it calls count. *)
Definition pressure := [IFunc ir_fn{ "export" "pressure"(P %"p", L %"a", L %"b", L %"c", L %"d", L %"e", L %"f") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"x" : L = %"q"(L #7, L #3);
    call %"i" : W = $"count"();
    call %"j" : W = $"measure"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f");
    call %"z" : L = $"send"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f", L %"x", W %"i") => ret %"z"
} }].

Example spilled_answer : validated pressure /\
  existsb (fun x => fam_dynamic pressure x && spilled x (TAtom "x")) (items pressure) = true.
Proof. vm_compute. now split. Qed.

(** The caller passes four machine words. The adapter expands the two
    integers into pointers when the target expects them. Both bodies
    take a [[poll]] before they read through the first pointer. *)
Module Wide.
Definition caller := ir_fn{ "export" "apply"(P %"fn", P %"p") -> (RClass L) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : L = %"q"(P %"p", W #23, W #37) => ret %"r"
} }.
Definition five := ir_fn{ "local" "five"(P %"a", P %"b", W %"c") -> (RClass L) {
  @"entry": => goto poll "read";
  @"read": %"addr" : A = (Check 0 8 Read 1) %"a";
    %"x" : L = (RawLoad LdL 0) %"addr" => ret %"x"
} }.
Definition six := ir_fn{ "local" "six"(P %"a", P %"b", P %"c") -> (RClass L) {
  @"entry": => goto poll "read";
  @"read": %"addr" : A = (Check 0 8 Read 1) %"a";
    %"x" : L = (RawLoad LdL 0) %"addr" => ret %"x"
} }.
Definition four := ir_fn{ "local" "four"(P %"a", P %"b", P %"c", W %"d") -> (RClass L) {
  @"entry": => ret #1
} }.
Definition md := [IFunc caller;IFunc five;IFunc six;IFunc four].
End Wide.
Import Wide.

Example dispatch : validated md /\ existsb (fam_dynamic md) (items md) = true.
Proof. vm_compute. now split. Qed.

(** The shim loads the fifth word from the stack. The body starts with
    that word in RSI. Checking the public image against the private
    inputs would reject this call. *)
Example fifth_word :
  let sy := Abi.module_symbols md in
  match Abi.lower_function sy five with
  | Some pl => match Amd64StaticUsesLines.allocated_context sy five pl with
    | Some rc => match SelectHomes.final_image five pl rc, SelectWire.direct_image five pl rc with
      | Some public, Some private =>
        Some (SelectInstall.registers public Amd64Machine.RSI, SelectInstall.registers private Amd64Machine.RSI,
          SelectWire.direct_check md five pl rc public, SelectDynamicForm.private_inputs md five pl rc)
      | _,_ => None end
    | None => None end
  | None => None end = Some (SelectInstall.OldSlot (-16), SelectInstall.Original Amd64Machine.RSI, false, true).
Proof. vm_compute. reflexivity. Qed.

(** The fourth target expects one more argument than the caller sends.
    The adapter checks the byte count before it reads the packet. *)
Example short p : indirect_call_conv four (CResult (TAtom "r") L)
  [Arg P (Tmp (TAtom "p"));Arg W (Const 23);Arg W (Const 37)] [WPtr p;WInt 23;WInt 37] = Some (ConvTrap Memory.ArgumentSize).
Proof. reflexivity. Qed.

Example wide_safe : exists lines, compiles_to_amd64 md lines /\
  forall w imports, (forall b, ~ SelectRuntime.outside_function w b) ->
  memory_safe OpenIR.E_safe (SelectRuntime.honest w) (SelectRuntime.ready w) FileCall.owned
    (SelectLibrary.links OpenIR.E_safe w imports) (SelectFamilies.sites w) md lines.
Proof.
  assert (Covered : covered family md).
  { split.
    - intros g [E|[E|[E|[E|[]]]]]; injection E as <-; reflexivity.
    - split; [|vm_compute; reflexivity]. intros g pl rc bs b i [E|[E|[E|[E|[]]]]]; injection E as <-;
        intros _ _ _ B I; cbn [fn_blocks caller five six four b_insts In] in B;
        repeat destruct B as [<-|B]; try contradiction; cbn [b_insts In] in I; repeat destruct I as [<-|I]; contradiction || exact Logic.I. }
  set (lines := match force_pieces (module_code_allocated md) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 md lines) by (eexists; vm_compute; easy).
  exists lines. split; [exact Built|]. intros w imports Empty. exact (SelectFamilies.safe OpenIR.E_safe w imports md lines (fun _ => Empty) (proj1 dispatch) Covered Built).
Qed.
