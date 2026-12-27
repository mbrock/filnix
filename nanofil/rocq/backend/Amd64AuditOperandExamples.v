(** We start at a [[raw-access|raw access]] in each of
    three final modules, locate its guard in assembly and
    ask which IR position emitted the assembly instruction.
    The two lookups agree even for identical stores that
    reuse the same proof. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Compile Amd64Compiled
  Amd64CompiledExamples Amd64ProcedureLoopIR Amd64StaticUsesExamples
  Amd64StaticUsesLookup Amd64StaticUsesReport Amd64StaticUsesReverse
  Amd64AuditGuard Amd64AuditOperand Amd64AuditOperandProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The guard and the instruction

    The site starts at an address calculation. The guard
    finder returns the position just after the guard. On
    a store that position can still precede a move that
    prepares the value. *)

Definition operand_sites md :=
  map (fun '(item,b,k,tag,start,_) =>
    (item,b,k,tag,start,guard_for_operand md item b k)) (proof_map md).

Example count_down_sites :
  operand_sites repeat_module = [(0,1,1,"check",24,Some (37,GuardTest None 8 Write 1))] /\
  lookup_source repeat_module 0 37 =
    Some (1,1,"check",24,13,rendered_line (ins "mov" "q" [reg "rbx";mem 0 "rax"])).
Proof. vm_compute. split; reflexivity. Qed.

Example read_back_sites :
  operand_sites reads_module =
    [(0,0,2,"check",14,Some (25,GuardTest None 8 Read 1));
     (0,0,4,"lower",26,Some (32,GuardTest (Some Lower) 8 Read 1))] /\
  lookup_source reads_module 0 25 =
    Some (0,2,"check",14,11,rendered_line (ins "mov" "q" [mem 0 "rax";reg "r11"])) /\
  lookup_source reads_module 0 32 =
    Some (0,4,"lower",26,6,rendered_line (ins "mov" "q" [mem 0 "rax";reg "r10"])).
Proof. vm_compute. repeat split. Qed.

(** ## Equal stores

    The first store has a guard. The two remaining
    stores use the earlier fact. All three native stores
    have exactly the same spelling. *)

Definition zero_store_text := rendered_line (ins "mov" "b" [imm 0;mem 0 "rax"]).

Example clear_sites :
  operand_sites repeated_stores =
    [(0,0,1,"check",14,Some (27,GuardTest None 1 Write 1));
     (0,0,2,"reused",28,None);(0,0,3,"reused",30,None)] /\
  lookup_source repeated_stores 0 27 = Some (0,1,"check",14,13,zero_store_text) /\
  lookup_source repeated_stores 0 29 = Some (0,2,"reused",28,1,zero_store_text) /\
  lookup_source repeated_stores 0 31 = Some (0,3,"reused",30,1,zero_store_text).
Proof. vm_compute. repeat split. Qed.
