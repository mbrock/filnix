(** A worker saves a pointer in a local object and calls another file
    with a different pointer. It then reloads the saved pointer and
    returns the value it finds there. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage.
From Backend Require LinkedIR MachineReplay SelectFamilies SelectDriver SelectScope.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The root passes both global pointers to the next file. *)
Definition root := ir_fn{ "export" "root"(P %"p", P %"q") -> (RClass L) {
  @"entry": call %"r" : L = $"wrap"(P %"p", P %"q") => ret %"r"
} }.
(** The wrapper reaches the private worker through an ordinary call. *)
Definition wrapfn := ir_fn{ "export" "wrap"(P %"p", P %"q") -> (RClass L) {
  @"entry": call %"r" : L = $"worker"(P %"p", P %"q") => ret %"r"
} }.
(** Varying the argument lets us test an attempt to pass a checked address. *)
Definition worker (arg : name) := ir_fn{ "local" "worker"(P %"p", P %"q") -> (RClass L) {
  @"entry": alloca "cell" 8;
    %"write" : A = (CheckLocal (TAtom "cell") 0 8 Write 8);
    (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "write")) local_store_effects);
    (Call CVoid (Global (TAtom "paint")) [Arg P (Tmp arg)]);
    %"addr" : A = (CheckLocal (TAtom "cell") 0 8 Read 8);
    %"saved" : P = (RawLoadPointer 0 local_load_effects) %"addr";
    %"a" : A = (Check 0 8 Read 8) %"saved";
    %"result" : L = (RawLoad LdL 0) %"a" => ret %"result"
} }.
(** The override writes a value that the helper must see before replacing it. *)
Definition paint := ir_fn{ "export" "paint"(P %"q") -> RVoid {
  @"entry": %"a" : A = (Check 0 8 Write 8) %"q";
    (RawStore Wl 0 (Const 29) (Tmp (TAtom "a")));
    call void $"dye"(P %"q") => ret void
} }.
(** Only the wrapper and the worker share a file. *)
Definition ma := [IFunc root].
(** The worker passes the second pointer to the override. *)
Definition mb := [IFunc wrapfn; IFunc (worker (TAtom "q"))].
(** The third file exports only the override. *)
Definition mc := [IFunc paint].
(** The replay uses the compiler's output for each module. *)
Definition a := Eval vm_compute in MachineReplay.listing ma.
(** The middle listing contains both the wrapper and the private worker. *)
Definition b := Eval vm_compute in MachineReplay.listing mb.
(** The final listing contains the call to the library helper. *)
Definition c := Eval vm_compute in MachineReplay.listing mc.
(** We check the instruction families separately from IR validation. *)
Definition family md := forallb (SelectFamilies.family_with true false md) (SelectDriver.items md).
(** All three files pass both checks. *)
Example checked : validated ma /\ validated mb /\ validated mc /\ family ma = true /\ family mb = true /\ family mc = true.
Proof. vm_compute. repeat split. Qed.
(** The validator rejects a checked local address in an ordinary pointer argument. *)
Example escape : valid [IFunc wrapfn; IFunc (worker (TAtom "write"))] <> Some true.
Proof. vm_compute. discriminate. Qed.
(** The listings satisfy the compiler relation, including label uniqueness. *)
Example compiled : compiles_to_amd64 ma a /\ compiles_to_amd64 mb b /\ compiles_to_amd64 mc c.
Proof. split; [|split]; apply MachineReplay.compiled; vm_compute; easy. Qed.
