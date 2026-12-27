(** We compile a function that stores the same byte three
    times. The first store has a [[check]]. Both later
    stores use the resulting fact. They emit identical
    instructions at different positions in the function.

    The example illustrates why a search for the first
    matching instruction sequence would give the wrong
    answer for the last store. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile PizlonateEvidenceProof
  Amd64Compiled Amd64CompiledExamples
  Amd64LoopGuard Amd64StaticUsesMapped Amd64StaticUsesLookup Amd64StaticUsesReport.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition clear_byte := UStore Wb (Const 0) (Tmp (TAtom "p")).
Definition unchecked_stores :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "clear") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") [] [clear_byte;clear_byte;clear_byte]
        (JRet (Const 0))])].

Definition byte_check :=
  Let (TAtom "chk0") A (Check 0 1 Write 1) [Tmp (TAtom "p")].
Definition store_zero :=
  RawStore Wb 0 (Const 0) (Tmp (TAtom "chk0")).

Definition repeated_block :=
  mkBlock (TAtom "entry") [] [byte_check;store_zero;store_zero;store_zero]
    (JRet (Const 0)).

Definition repeated_stores :=
  [IFunc (mkFunc (TAtom "clear") (TAtom "export") (RClass W)
    [(P,TAtom "p")] [repeated_block])].

Example repeated_valid : Validate.valid repeated_stores = Some true.
Proof. vm_compute. reflexivity. Qed.

Example repeated_final :
  final_module CMCombined unchecked_stores = Some repeated_stores.
Proof. vm_compute. reflexivity. Qed.

Example repeated_compiled :
  exists ps outputs,
    compile_allocated_checks CMCombined unchecked_stores = Pieces ps /\
    force_pieces ps = Some outputs /\ mapped_positions repeated_stores outputs.
Proof.
  assert (Build : Amd64CompiledExamples.complete
    (compile_allocated_checks CMCombined unchecked_stores)) by (vm_compute; exact I).
  destruct (Amd64CompiledExamples.complete_pieces _ Build) as (ps & outputs & Entry & All).
  destruct (compiled_guards _ _ _ _ (or_introl Entry) All) as (md & Final & Valid & Pieces & _).
  rewrite repeated_final in Final. injection Final as <-.
  exists ps,outputs. split; [exact Entry|]. split; [exact All|].
  apply validated_mapped_positions; [exact Valid|]. rewrite Pieces in All. exact All.
Qed.

(** ## Equal instructions at distinct positions

    We look up the stores by counting from zero in the
    final block. The check occupies the first position.
    The second and third stores select the same address
    calculation and byte store. *)

Local Open Scope nat_scope.

Definition zero_instructions :=
  [Ins "lea" (Some "q") [OMem (LInt 0) "r10";OReg "rax"];
   Ins "mov" (Some "b") [OImm (ELit (LInt 0));OMem (LInt 0) "rax"]].

Example repeated_lookup :
  lookup_operand repeated_stores 0 0 0 = None /\
  lookup_operand repeated_stores 0 0 2 = Some (28,zero_instructions) /\
  lookup_operand repeated_stores 0 0 3 = Some (30,zero_instructions).
Proof. vm_compute. repeat split. Qed.

Example repeated_report :
  exists first, proof_map repeated_stores =
    [(0,0,1,"check",14,first);
     (0,0,2,"reused",28,map rendered_line zero_instructions);
     (0,0,3,"reused",30,map rendered_line zero_instructions)].
Proof. vm_compute. eexists. reflexivity. Qed.

(** Both answers describe the very same emitted function.
    The line indices come from the lookup, while placement
    follows from its soundness theorem. *)
Example repeated_positions :
  exists ps outputs code,
    compile_allocated_checks CMCombined unchecked_stores = Pieces ps /\
    force_pieces ps = Some outputs /\ nth_error outputs 0 = Some [code] /\
    placed_at code 28 zero_instructions /\ placed_at code 30 zero_instructions.
Proof.
  destruct repeated_compiled as (ps & outputs & Entry & All & Sites).
  destruct repeated_lookup as (_ & Second & Third).
  destruct (lookup_sound _ _ _ _ _ _ _ Sites Second) as
    (f & b & raw & rest & q & x & off & need & _ & pl & code & Piece & _ & _ & Here & _).
  destruct (lookup_sound _ _ _ _ _ _ _ Sites Third) as
    (g & c & op & tail & p & y & delta & r & _ & pl' & code' & Piece' & _ & _ & There & _).
  rewrite Piece in Piece'. injection Piece' as <-.
  exists ps,outputs,code.
  exact (conj Entry (conj All (conj Piece (conj Here There)))).
Qed.
