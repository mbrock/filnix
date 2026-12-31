(** In Fil-C, a pointer at run time is not a bare 64-bit integer
    address. Instead, every pointer carries an address together with an
    invisible [[capability]] that records which memory object, if any,
    the pointer is allowed to access. This module defines the run-time
    values that [[temporary|temporaries]] hold during execution:
    capabilities [cap], pointers [ptr], and run-time words [word].

    ![[capability]]

    ## Words

    Rather than indexing the type of run-time values by their IR
    [[class]], this module collects all run-time values into a single
    inductive type [word], and checks class compatibility separately.
    An integer word [WInt] holds an integer of class [W] or [L], or the
    bit pattern of a floating-point value.

    Pointer words preserve both an address and the authority to use
    it, including the [[proof]] values produced by successful checks.
    The constructor [WPtr] carries these pointers, while [WLimit]
    carries an opaque [[limit]] snapshot used for bounds comparisons.

    In C, a test harness or caller may occasionally pass a raw integer
    where a pointer parameter is declared. To match the Prolog
    [[interpreter]], [word_at_class] permits an integer word at the
    pointer class so the entry call can begin, and any instruction that
    dereferences or checks that integer as a pointer is then stuck. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax.
Import ListNotations.
Open Scope Z_scope.

(** ## Capabilities, pointers, and words

    At run time, every temporary holds a [word], and every pointer word
    pairs an integer address with a [cap]. This section defines those
    types and the functions that coerce a word to a target class or
    read its raw address. *)

(** An object's [[identity]] pairs its base address with a generation.
    Integer comparisons see the address. A capability comparison also
    checks that the two pointers refer to the same allocation. *)
#[projections(primitive)] Record oid := Oid { addr : Z; generation : nat }.

(** Two capabilities can name the same object even if their access rights differ. *)
Definition oid_eqb (i j : oid) : bool :=
  Z.eqb (addr i) (addr j) && Nat.eqb (generation i) (generation j).

Lemma oid_eqb_eq i j : oid_eqb i j = true <-> i = j.
Proof.
  destruct i,j. unfold oid_eqb. rewrite andb_true_iff, Z.eqb_eq, Nat.eqb_eq.
  simpl. intuition congruence.
Qed.

Lemma oid_eqb_neq i j : oid_eqb i j = false <-> i <> j.
Proof. rewrite <- not_true_iff_false, oid_eqb_eq. reflexivity. Qed.

Lemma oid_eqb_refl i : oid_eqb i i = true.
Proof. apply oid_eqb_eq. reflexivity. Qed.

(** Each global object starts at generation zero at its assigned address. *)
Definition global_id (base : Z) : oid := Oid base O.

(** The runtime keeps some of its own data in special objects and hands the
    program pointers to them. The object's header names its type. This list
    has every type in `c: filc_runtime.h` except functions, which have
    capabilities of their own. *)
Inductive special_kind : Type :=
| ThreadObject (* the runtime's record of a thread *)
| SignalHandler (* a handler that the program installed for a signal *)
| PtrTable (* a table that encodes pointers as integers *)
| PtrTableArray (* the array of pointers inside such a table *)
| DlHandle (* a library handle, as `dlopen` returns it *)
| JumpBuffer (* the state that a setjmp saved *)
| ExactPtrTable (* a table that encodes a pointer as its own address *)
| WeakPointer (* a pointer that does not keep its target alive *)
| WeakMap (* a map that does not keep its keys alive *)
| FinalizerQueue (* a queue of objects that wait for finalization *)
| FiberContext (* the saved state of a fiber *)
| LlvmJit. (* a wrapper around an object of the LLVM JIT *)

(** The header stores the type as this number. *)
Definition special_type (k : special_kind) : Z :=
  match k with
  | ThreadObject => 2 | SignalHandler => 3 | PtrTable => 4 | PtrTableArray => 5
  | DlHandle => 6 | JumpBuffer => 7 | ExactPtrTable => 8 | WeakPointer => 9
  | WeakMap => 10 | FinalizerQueue => 11 | FiberContext => 12 | LlvmJit => 13
  end.
Definition special_kind_eqb k l := special_type k =? special_type l.
Lemma special_kind_eqb_eq k l : special_kind_eqb k l = true <-> k = l.
Proof. split; [destruct k,l; (reflexivity || discriminate)|intros ->; apply Z.eqb_refl]. Qed.

(** A [cap] is the [[capability]] that a pointer carries beside its
    integer address to identify which memory object, if any, the pointer
    may access. An object capability records the object's [[identity]].
    Its [[region]] in memory holds the current bounds. A special object
    has no region, because the program may not access it. Its identity is
    the address after its header, the [[lower]] of the native pointer. The
    pointer's own address can differ. A pointer from `dlopen`, for example,
    holds the C library's handle.

    A library can store a function pointer in an object without giving
    the program a name for that function. [OpaqueFn] identifies such a
    function by the lower of its function object. *)
Inductive cap : Type :=
| CNone (* a null or forged pointer with no target object *)
| Obj (base : oid) (* a writable object *)
| Ro (base : oid) (* a read-only object *)
| Fn (f : name) (* a function defined in the current module *)
| External (n : name) (* a symbol defined outside the current module *)
| Special (k : special_kind) (i : oid) (* one of the runtime's own objects *)
| OpaqueFn (b : Z).

(** The function [cap_eqb] tests whether two capabilities name the same
    object or symbol with the same access rights. *)
Definition cap_eqb (c c' : cap) : bool :=
  match c, c' with
  | CNone, CNone => true
  | Obj b, Obj b' | Ro b, Ro b' => oid_eqb b b'
  | Special k b, Special k' b' => special_kind_eqb k k' && oid_eqb b b'
  | Fn f, Fn f' | External f, External f' => name_eqb f f'
  | OpaqueFn b, OpaqueFn b' => Z.eqb b b'
  | _, _ => false
  end.

(** A [ptr] pairs a 64-bit integer address with its [[capability]] as a
    single indivisible value, which is the pair that a [[flight]]
    instruction constructs. *)
Record ptr : Type := mkPtr { ptr_addr : Z; ptr_cap : cap }.

(** A [word] is the run-time value that a [[temporary]] holds during
    execution: an integer or floating-point bit pattern, a pointer or
    checked [[proof]], or an opaque [[limit]] snapshot. *)
Inductive word : Type :=
| WInt (n : Z) (* an integer, or the bit pattern of a floating-point value *)
| WPtr (p : ptr) (* a pointer of class P, or a checked proof of class A or F *)
| WLimit (c : cap) (size : Z). (* an opaque [[limit]] snapshot of a capability and access size *)

(** Given an IR [[class]] and a run-time [word], [word_at_class]
    truncates or checks the word to fit that class. Integer and
    floating-point bit patterns are reduced modulo the bit width of the
    class, pointers and proofs pass through unchanged at classes [P],
    [A], and [F], and a limit snapshot remains valid at class [L]. Any
    other combination is a run-time class mismatch and returns `None`. *)
Definition word_at_class (k : class) (x : word) : option word :=
  match k, x with
  | W, WInt n => Some (WInt (n mod 2 ^ 32))
  | L, WInt n => Some (WInt (n mod 2 ^ 64))
  | L, WLimit _ _ => Some x
  | Single, WInt n => Some (WInt (n mod 2 ^ 32))
  | Double, WInt n => Some (WInt (n mod 2 ^ 64))
  | Extended, WInt n => Some (WInt (n mod 2 ^ 80))
  | (P | A | F), _ => Some x
  | _, _ => None
  end.

(** Given a run-time [word], [pointer_address] extracts the integer
    address from a pointer word or returns a raw integer word directly,
    and returns `None` for a limit snapshot. *)
Definition pointer_address (x : word) : option Z :=
  match x with
  | WPtr p => Some (ptr_addr p)
  | WInt n => Some n
  | WLimit _ _ => None
  end.
