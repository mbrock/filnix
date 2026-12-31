(** The caller uses the return type to find the result after the callee
    restores its [[frame]]. These examples hold the heap and stack fixed
    while changing which register contains each word. *)

From Stdlib Require Import List ZArith String.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import SelectFootprint Gimso SelectRep SelectRuntime Amd64Machine Amd64Procedure Amd64Word
  Regs Amd64Compiled Amd64AuditCompiler.
From Backend Require SelectFamilies SelectDriver.
Import ListNotations.
Local Open Scope Z_scope.

Module Returns.
Import IRNotation.
Definition narrow := ir_fn{ "export" "narrow"() -> (RClass Single) { @"start": => ret #17 } }.
Definition wide := ir_fn{ "export" "wide"() -> (RClass Double) { @"start": => ret #4294967313 } }.
Definition pair := ir_fn{ "export" "pair"() -> (RTuple [L;L]) {
  @"start": => (JRets [Const 17; Const 31]) } }.
Definition doubles := ir_fn{ "export" "doubles"() -> (RTuple [Double;Double]) {
  @"start": => (JRets [Const 4294967313; Const 31]) } }.
Definition mixed := ir_fn{ "export" "mixed"() -> (RTuple [Double;L]) {
  @"start": => (JRets [Const 4294967313; Const 31]) } }.
Definition pointer_first := ir_fn{ "export" "pointer_first"(P %"p") -> (RTuple [P;Double]) {
  @"start": => (JRets [Tmp (TAtom "p"); Const 4294967313]) } }.
Definition pointer_last := ir_fn{ "export" "pointer_last"(P %"p") -> (RTuple [Double;P]) {
  @"start": => (JRets [Const 4294967313; Tmp (TAtom "p")]) } }.
Definition small := ir_fn{ "export" "small"() -> (RTuple [Double;W]) {
  @"start": => (JRets [Const 4294967313; Const 31]) } }.
Definition local_pair := ir_fn{ "export" "local_pair"() -> (RTuple [L;L]) {
  @"start": alloca "first" 8; alloca "second" 24 => (JRets [Const 17; Const 31]) } }.
End Returns.
Import Returns.

Definition machine_at sp d c lane := mkMachineState
  (fun r => match r with RSP => sp | RDX => d | RCX => c | _ => 0 end)
  (fun _ => false) (fun _ => 0) (fun _ => true) []
  (fun r => match r with XMM0 => lane | _ => 0 end).
Definition returns f d c lane o := FileCall.result (fun _ => None)
  (mkFunctionCall "test"%string f [] ArenaEntry.m (machine_at 256 0 0 0))
  (Returned 0) (machine_at 264 d c lane) o ArenaEntry.m.

Example examples_compile : forall f, In f [narrow;wide;pair;local_pair;doubles;mixed;pointer_first;pointer_last] ->
  validated [IFunc f] /\ exists code, compiles_to_amd64 [IFunc f] code.
Proof.
  intros f Member. repeat destruct Member as [<-|Member]; try contradiction.
  all: split; [vm_compute; reflexivity|];
    match goal with |- exists code, compiles_to_amd64 ?md code =>
      let os := eval vm_compute in (match force_pieces (module_code_allocated md) with Some xs => xs | None => [] end) in
      exists (output_lines os),os; vm_compute; now repeat split end.
Qed.

(** Bit 32 distinguishes the two floating-point results. The caller
    ignores it for a single and requires it for a double. *)
Example accepted : returns narrow 0 0 4294967313 (Ret (WInt 17)) /\
  returns wide 0 0 4294967313 (Ret (WInt 4294967313)) /\
  returns pair 17 31 0 (Rets [WInt 17;WInt 31]).
Proof.
  split; [|split].
  all: split; [exists (plain (fun _ => False)),(fun _ => false),(fun _ => 0); split;
      [constructor; intros; contradiction|repeat split; reflexivity]|];
    split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
    split; [intros r _; destruct r; reflexivity|]; split; reflexivity.
Qed.

Example refused : ~ returns narrow 17 0 0 (Ret (WInt 17)) /\
  ~ returns wide 4294967313 0 17 (Ret (WInt 4294967313)) /\
  ~ returns pair 31 17 0 (Rets [WInt 17;WInt 31]).
Proof.
  split; [|split]; intros [(K & ro & arr & Heap & Flag & Value) _]; vm_compute in Value; intuition discriminate.
Qed.

Example local_pair_return : existsb SelectFamilies.fam_return (SelectDriver.items [IFunc local_pair]) = true.
Proof. vm_compute. reflexivity. Qed.

Example small_refused : existsb SelectFamilies.fam_return (SelectDriver.items [IFunc small]) = false /\
  List.length (SelectDriver.items [IFunc small]) = 2%nat.
Proof. vm_compute. now split. Qed.

Example results_covered : forall f, In f [narrow;wide;pair;doubles;mixed;pointer_first;pointer_last] ->
  SelectDriver.covered SelectFamilies.family [IFunc f].
Proof.
  intros f Member. repeat destruct Member as [<-|Member]; try contradiction.
  all: split; [intros g [E|[]]; injection E as <-; reflexivity|].
  all: split; [|vm_compute; reflexivity].
  all: intros g p r bs b i [E|[]]; injection E as <-; intros _ _ _ [B|[]]; subst b; intros [].
Qed.
