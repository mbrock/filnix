(** One file passes a pointer nine times to a function in another file.
    The function takes four named arguments and opens a cursor over the rest. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Abi Layout EmitData Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  SelectFootprint Amd64Published Amd64NativeHeap SelectLocalSpace Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditInterface Amd64StaticUsesLines
  Amd64AuditCompiler Amd64Compiled Gimso Located LocatedAllocation SelectTerms SelectRep
  SelectStack SelectHeap SelectRuntime SelectContext SelectFramedSafety SelectIndirectLink SelectImport
  SelectCall SelectDriver SelectReturn SelectAdapterFrame SelectReservation.
From Backend Require SelectPacket SelectNamedTarget SelectVariadicDepth SelectSnapshotLayout
  SelectFramed SelectInv SelectRetained SelectFileExit SelectHomes SelectInstall SelectSuspended
  SelectSnapshotLines Amd64LoopGuard LocatedTyped SelectGenericSend SelectFunctionGet
  SelectSnapshotPacket SelectVariadicStep.
Import ListNotations Semantics.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Nanofil Require Import IRNotation.
Definition sender := ir_fn{ "export" "sender"(P %"p") -> RVoid {
  @"entry": call void $"leaf"(P %"p", P %"p", P %"p", P %"p", P %"p",
    P %"p", P %"p", P %"p", P %"p") => ret void
} }.
Definition leaf := ir_fn{ "export" "leaf"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": %"cursor" : P = VaArgs #32 => ret void
} }.
