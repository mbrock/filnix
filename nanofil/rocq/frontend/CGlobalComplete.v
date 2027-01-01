(** A statement can evaluate an expression, and an expression can
    contain a statement. Both can pass operands to a builtin or a
    fragment of inline assembly. The lowerer spends one unit of fuel
    at each recursive call, so a single induction covers all these
    paths through a C function. *)
From Frontend Require Import CLowerState CGlobalTerms CGlobalFrame CGlobalControl.
From Frontend Require CGlobalMath CGlobalPlaces CGlobalArgs CGlobalReturn CGlobalInit
  CGlobalAsm CGlobalNodes CGlobalBuiltins CGlobalMemory CScopeMemory.

Local Definition read := CGlobalPlaces.read_place CGlobalMath.convert.
Local Definition write := CGlobalPlaces.write_place CGlobalMath.convert CGlobalMath.converted.
Local Definition update := CGlobalPlaces.modify CGlobalMath.convert CGlobalMath.unary CGlobalMath.binary.

(** The assembly template receives values and destinations from C.
    Stores through tied outputs obey the same rule as assignments. *)
Lemma rules : Rules.
Proof.
  exact (Build_Rules CGlobalArgs.slot CGlobalMath.truth CGlobalMath.convert CGlobalMath.assign
    CGlobalArgs.source CGlobalReturn.copy CGlobalReturn.store CGlobalReturn.zero_return
    CGlobalReturn.aggregate_return
    (fun cb h => CGlobalAsm.asm cb h read CGlobalMath.convert CGlobalMath.binary write)
    (fun cb h => CGlobalAsm.empty_asm cb h CGlobalReturn.store)).
Qed.

(** Before a builtin reads or writes individual lanes, the lowerer
    emits a check for the whole vector at the supplied address. *)
Lemma access k t a s : clean a -> result any s (vector_access k t a s).
Proof.
  intro A. apply CGlobalReturn.effect; [apply CScopeMemory.access|].
  intro B. exact (CGlobalMemory.access k t a s B A).
Qed.

Lemma helpers : CGlobalBuiltins.Helpers.
Proof.
  exact (CGlobalBuiltins.Build_Helpers CGlobalArgs.slot CGlobalMath.assign CGlobalPlaces.atomic
    CGlobalPlaces.atomic_load CGlobalMath.binary CGlobalMath.convert CGlobalReturn.copy
    CGlobalNodes.join CGlobalPlaces.load update CGlobalReturn.store CGlobalMath.unary
    CGlobalPlaces.fetch access CGlobalMath.lanes_read CGlobalMath.lanes_write).
Qed.

(** A recursive call returns both an operand and the instructions
    that produced it. We need the name invariant on both because
    the caller may use the operand in a different block. *)
Lemma steps : Steps.
Proof.
  constructor.
  - intros f F. exact (CGlobalNodes.node f F CGlobalArgs.slot CGlobalArgs.callee
      CGlobalPlaces.member CGlobalMath.pointer CGlobalMath.complex CGlobalPlaces.load
      (CGlobalPlaces.loaded CGlobalMath.convert) CGlobalPlaces.atomic_load
      CGlobalMath.unary CGlobalMath.binary CGlobalMath.truth CGlobalMath.convert
      CGlobalMath.converted CGlobalMath.assign CGlobalPlaces.arm CGlobalPlaces.atomic
      CGlobalPlaces.atomic_word_value CGlobalPlaces.aligned update read write
      CGlobalReturn.store CGlobalMath.size CGlobalReturn.copy (CGlobalBuiltins.builtin helpers)
      (CGlobalBuiltins.vector helpers) CGlobalArgs.packed CGlobalArgs.variadic CGlobalArgs.unproto).
  - intros f F. exact (CGlobalNodes.location f F CGlobalArgs.slot CGlobalArgs.callee
      CGlobalPlaces.member CGlobalMath.pointer).
  - exact CGlobalInit.item_step.
  - intros f F. exact (CGlobalInit.init_step f F CGlobalReturn.zero CGlobalMath.assign CGlobalReturn.store write).
  - exact (CGlobalArgs.step CGlobalMath.convert CGlobalMath.converted).
Qed.

Theorem frame fuel : Frame fuel.
Proof. exact (CGlobalControl.frame rules steps fuel). Qed.
