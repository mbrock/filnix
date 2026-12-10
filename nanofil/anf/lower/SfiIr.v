(** Pure functional code that allocates inside a single 32-bit word arena
    does not need 64-bit pointer arithmetic or dynamic capability checks.
    This module defines a standalone 32-bit [[ssa|SSA]] intermediate
    representation targeting the proof-certified x86-64 Software Fault
    Isolation sandbox verified by [AnfSfiValid.sfi_valid].

    Every virtual register carries a 32-bit word, while arena bases,
    shadow-root pointers, and dispatch tables remain implicit in the
    target ABI. Frontends such as CertiRocq λANF lower into [sfi_ir_module],
    and [SfiEmit] compiles that module through liveness analysis and
    linear-scan register allocation into structured [Backend.Asm.line]
    instructions. *)

From Stdlib Require Import String ZArith List Bool.
From Backend Require Import Text.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Values, Operators, and Instructions

    Operations in the SFI intermediate representation distinguish 32-bit
    virtual registers from immediate word constants and separate pure
    arithmetic from explicit arena, shadow-root, and call primitives.
    Because 64-bit addresses never appear as operands, frontends cannot
    express arbitrary pointer arithmetic in this layer. *)

(** An operand in 32-bit SFI SSA form is either a virtual register or an
    immediate 32-bit word constant. *)
Inductive nop : Type :=
| NV (v : Z)
| NC (k : Z).

(** Binary 32-bit arithmetic and bitwise operators lowered to single
    x86-64 ALU instructions. *)
Inductive nalu : Type :=
| AAdd | ASub | AMul | AAnd | AOr | AXor | AShl | AShr.

(** Comparison predicates for 32-bit conditional branches and set-byte
    materialization. *)
Inductive ncc : Type :=
| CEq | CNe | CSlt | CSle | CSgt | CSge | CUlt | CUle | CUgt | CUge.

(** Straight-line instructions inside a basic block. Arena loads and box
    allocations access the pinned arena slab, root loads and stores access
    the pinned shadow-root frame, and calls target internal functions,
    verified dispatch tables, or allowlisted runtime helpers. *)
Inductive ninst : Type :=
| NEntryArgs (ds : list Z)
| NMov (d : Z) (s : nop)
| NLoadArena (d : Z) (base : nop) (disp : Z)
| NAllocBox (d : Z) (hdr : Z) (vs : list nop)
| NLoadRoot (d : Z) (slot : Z)
| NStoreRoot (slot : Z) (v : nop)
| NAlu (d : Z) (op : nalu) (a b : nop)
| NNeg (d : Z) (a : nop)
| NCmp (d : Z) (cc : ncc) (a b : nop)
| NCallDirect (d : Z) (sym : string) (args : list nop) (nroots : Z)
| NCallInd (d : Z) (arity : nat) (lo count : Z) (fid : nop) (args : list nop) (nroots : Z)
| NCallRt (d : option Z) (sym : string) (args : list nop) (nroots : Z) (collects : bool).

(** ## Control Flow, Functions, and Modules

    Basic blocks use block parameters (phi arguments carried on jumps)
    rather than separate phi instructions, keeping liveness and parallel-move
    lowering uniform across edges. A complete [sfi_ir_module] packages the
    entry function, internal functions, read-only dispatch tables, and
    static constant-pool words needed to emit a self-contained shared object. *)

(** Block terminators covering local jumps with block arguments, conditional
    branches, nursery capacity checks, returns, and direct or indirect tail
    calls. *)
Inductive njump : Type :=
| NGoto (l : Z) (args : list nop)
| NBranch (v : nop) (l1 l2 : Z)
| NBranchCmp (cc : ncc) (a b : nop) (l1 l2 : Z)
| NBranchBit0 (v : nop) (l1 l2 : Z)
| NBranchReserve (words : Z) (lslow lcont : Z) (cont_args : list nop)
| NRet (v : nop)
| NTailDirect (sym : string) (args : list nop)
| NTailInd (arity : nat) (lo count : Z) (fid : nop) (args : list nop)
| NUnreachable.

(** A basic block carries its numeric label, incoming block parameters,
    body instructions, terminator, and a cold-placement hint. *)
Record nblock := mknb {
  nb_id : Z;
  nb_phis : list Z;
  nb_insts : list ninst;
  nb_jump : njump;
  nb_cold : bool
}.

(** One sandboxed function in SFI SSA form. *)
Record nfunc := mknf {
  nf_name : string;
  nf_nparams : nat;
  nf_blocks : list nblock
}.

(** A read-only indirect dispatch table for closures of fixed arity. *)
Record sfi_ir_table := mksfitbl {
  sit_arity : nat;
  sit_lo : Z;
  sit_entries : list string
}.

(** A complete SFI IR compilation unit ready for [SfiEmit]. *)
Record sfi_ir_module := mksfimod {
  sim_entry : nfunc;
  sim_funcs : list nfunc;
  sim_tables : list sfi_ir_table;
  sim_pool_words : list Z
}.

(** ## Shared Naming and Sorted-Set Utilities

    The emitter and frontends agree on the symbol names of per-arity
    dispatch tables and share small sorted-integer set operations for
    liveness calculation. Keeping these helpers here avoids coupling
    [SfiEmit] to any specific frontend. *)

(** The symbol name for the `.data.rel.ro` dispatch table of arity [n]. *)
Definition sfi_table_name (n : nat) : string :=
  ("anf_fns" ++ decimal (Z.of_nat n))%string.

(** Insert an integer into an ascending duplicate-free list. *)
Fixpoint sfi_zinsert (x : Z) (ys : list Z) : list Z :=
  match ys with
  | [] => [x]
  | y :: ys' => if x <? y then x :: ys else if x =? y then ys else y :: sfi_zinsert x ys'
  end.

(** Compute the union of two ascending duplicate-free integer lists. *)
Fixpoint sfi_zunion (xs : list Z) : list Z -> list Z :=
  match xs with
  | [] => fun ys => ys
  | x :: xs' =>
      fix go (ys : list Z) : list Z :=
        match ys with
        | [] => xs
        | y :: ys' =>
            if x <? y then x :: sfi_zunion xs' ys
            else if x =? y then x :: sfi_zunion xs' ys'
            else y :: go ys'
        end
  end.

(** Convert an arbitrary integer list into a sorted duplicate-free set. *)
Definition sfi_zset (xs : list Z) : list Z :=
  fold_right sfi_zinsert [] xs.
