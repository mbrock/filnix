(** We start with the source IR before [[pizlonate|pizlonation]].
    The program takes a pointer, stores a word, crosses a
    block boundary and reads one of the bytes. Nothing in
    the source says that one check can cover both accesses.

    We ask the ordinary compiler for the output and prove
    its memory safety for every literal and every byte of
    the word. The caller need not run an assembly checker. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile
  PizlonateEvidenceProof Amd64Compiled Amd64AuditInterface Amd64AuditSafety
  Amd64ByteFamily Amd64ByteCertificate.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition byte_source n d :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_byte") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        [UStore Wl (Const n) (Tmp (TAtom "p"))]
        ir{ goto "next" };
       mkUBlock (TAtom "next") []
        [UCore ir{ %"a" : P = Add %"p", #d };
         ULoad (TAtom "y") W (LdNarrow Ub) (Tmp (TAtom "a"))]
        ir{ ret %"y" }])].

Lemma byte_final n d :
  0 <= d < 8 -> final_module CMCombined (byte_source n d) = Some (byte_ir n d).
Proof.
  intro Range. each_byte d Range. all: vm_compute; reflexivity.
Qed.

Lemma byte_pieces n d :
  0 <= d < 8 ->
  compile_allocated_checks CMCombined (byte_source n d) =
    Pieces (module_code_allocated (byte_ir n d)).
Proof.
  intro Range.
  change (promoted_code CMCombined module_code_allocated (byte_source n d) =
          Pieces (module_code_allocated (byte_ir n d))).
  generalize module_code_allocated. intro emit.
  each_byte d Range. all: vm_compute; reflexivity.
Qed.

(** ## The result of compiling the source

    The function occupies the first piece. No thunk is
    needed, and the final piece marks the stack section.
    We prove safety for the emitted function, including
    attempts that end in a fault. *)

Definition byte_code n d := byte_template (choose_store n) d.

Theorem byte_source_safe n d :
  0 <= d < 8 ->
  exists ps spec,
    compile_allocated_checks CMCombined (byte_source n d) = Pieces ps /\
    force_pieces ps = Some [[byte_code n d]; []; [EmitModule.end_lines]] /\
    final_module CMCombined (byte_source n d) = Some (byte_ir n d) /\
    valid (byte_ir n d) = Some true /\
    byte_interface n d = Some spec /\
    safe_entry (byte_sy n d) (byte_function n d) spec (byte_code n d).
Proof.
  intro Range.
  destruct (byte_safe n d _ Range (byte_emission n d Range))
    as (spec & Spec & _ & _ & Safe).
  exists (module_code_allocated (byte_ir n d)),spec.
  split; [exact (byte_pieces n d Range)|].
  split; [exact (byte_module_emission n d Range)|].
  split; [exact (byte_final n d Range)|].
  split; [exact (byte_valid n d Range)|]. exact (conj Spec Safe).
Qed.
