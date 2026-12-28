(** Machine instructions that name memory carry a direction,
    a byte count and an address. We expose this information
    before we run the instruction. A missing byte must not
    hide an attempted access from the proof.

    A helper call leaves the modeled instruction stream.
    Its contract accounts for its memory operations. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive footprint :=
| Registers
| Operand (addr : address) (width : Z) (need : rights)
| Helper (name : string)
| IndexedRead (a : address) (index : gpr)
| IndexedWrite (a : address) (index : gpr).

Definition operand_size z := Z.of_nat (size_bytes z).

Definition ordinary_footprint i :=
  match i with
  | ILoad z a _ | ILoadExt _ z _ a _ => Operand a (operand_size z) Read
  | IReadArithmetic _ a _ => Operand a (operand_size S64) Read
  | IStore z _ a => Operand a (operand_size z) Write
  | _ => Registers
  end.

Definition touches op :=
  match op with
  | Ordinary i => ordinary_footprint i
  | Push => Operand (mkAddress RSP (-8)) 8 Write
  | Leave => Operand (mkAddress RBP 0) 8 Read
  | Return => Operand (mkAddress RSP 0) 8 Read
  | Invoke name => Helper name
  | CompareMemory side a => Operand a (operand_size (compare_size side)) Read
  | TestByte _ a => Operand a 1 Read
  | Immediate z _ a | Exchange z _ a => Operand a (operand_size z) Write
  | Extended write a => Operand a 10 (if write then Write else Read)
  | IndexedLoad a index _ => IndexedRead a index
  | IndexedStore a index _ => IndexedWrite a index
  | CompareZero a => Operand a 4 Read
  | Overflow | Fail | Trap | Jump _ _ | Lea _ _ | Rip _ _ | IndexedLea _ _ _ => Registers
  end.

Definition operand_effect v t addr width need :=
  let p := effective_address addr v in
  all_mapped (Z.to_nat width) (mapped v) p = true /\
  mapped t = mapped v /\
  match need with
  | Read => bytes t = bytes v
  | Write => forall x, x < p \/ p + width <= x -> bytes t x = bytes v x
  end.

Definition instruction_effect v t op :=
  match touches op with
  | Registers => mapped t = mapped v /\ bytes t = bytes v
  | Operand addr width need => operand_effect v t addr width need
  | Helper _ => True
  | IndexedRead a index =>
      accessible S64 (indexed_target a index v) v = true /\ mapped t = mapped v /\ bytes t = bytes v
  | IndexedWrite a index =>
      let p := indexed_target a index v in
      accessible S64 p v = true /\ mapped t = mapped v /\
      forall x, x < p \/ p + 8 <= x -> bytes t x = bytes v x
  end.

Lemma operand_positive op addr width need :
  touches op = Operand addr width need -> 0 < width.
Proof.
  destruct op; try discriminate; try destruct i; try discriminate.
  all: intro Eq; inversion Eq; subst; try reflexivity.
  all: match goal with |- 0 < operand_size ?size => destruct size; reflexivity end.
Qed.

Lemma helper_touch op name :
  touches op = Helper name <-> op = Invoke name.
Proof.
  destruct op; try destruct i; cbn [touches ordinary_footprint]; split; congruence.
Qed.
