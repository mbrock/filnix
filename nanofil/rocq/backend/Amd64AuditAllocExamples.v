(** This unchecked procedure allocates a caller-specified
    number of bytes, writes a word and reads it back.
    The second access reuses the first [[check]]. There
    are no pointer arguments, so every successful payload
    access must use the allocation made by this call. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Machine Amd64Step Amd64Compiled Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditEffect Amd64AuditPermit Amd64AuditCheck Amd64AuditInterface
  Amd64AuditSelected Amd64AuditDiagnostic Amd64AuditExamples Amd64AuditAlloc
  Amd64AuditAllocWords Amd64AuditAllocStep Amd64AuditAllocRun Amd64AuditAllocCompiler.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two helpers

    The plain call receives the byte count in [%rsi].
    The aligned call also uses [%rdx] for the alignment.
    Both return a header address in [%rax]. *)

Definition unchecked_allocation align (twice : bool) :=
  let n := TAtom "n" in let p := TAtom "p" in let q := TAtom "q" in let x := TAtom "x" in
  let second := if twice then [UCore (Let q P (Alloc 64) [Tmp n]); UStore Wl (Const 27) (Tmp q)]
                else [] in
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "make_word") (TAtom "export") (RClass L) [(L,n)]
      [mkUBlock (TAtom "start") []
        ([UCore (Let p P (Alloc align) [Tmp n])] ++ second ++
         [UStore Wl (Const 23) (Tmp p); ULoad x L LdL (Tmp p)])
        (JRet (Tmp x))])].

Definition make_word_entry := "pizlonatedFIP135_make_word".
Definition make_word_bounds := CallBounds 72 [].

Local Open Scope nat_scope.

Definition make_word_checked al twice :=
  compile_allocation 2 CMCombined (unchecked_allocation al twice) 0.

Definition make_word_code al twice :=
  match compile_allocated_checks CMCombined (unchecked_allocation al twice) with
  | Pieces ps =>
      match force_pieces ps with Some ([code] :: _) => code | _ => [] end
  | _ => []
  end.

Example checked_allocation :
  map (fun al => option_map (fun e => (symbol (entry_spec e),bounds (entry_spec e)))
    (make_word_checked al false)) [8%Z;64%Z] =
    [Some (make_word_entry,make_word_bounds);Some (make_word_entry,make_word_bounds)].
Proof. vm_compute. reflexivity. Qed.

(** The second dynamic allocation remains in the emitted
    procedure. The checker rejects that exact call even
    though both calls supply valid arguments. *)

Local Definition diagnostic al twice edit :=
  match final_module CMCombined (unchecked_allocation al twice) with
  | Some (IFunc f :: _ as md) =>
      match function_interface (module_symbols md) f with
      | Some spec =>
          let a := bounds spec in let entry := symbol spec in let cx := context spec in
          let code := edit (make_word_code al twice) in
          diagnose_control code entry allocation_start_row allocation_weaker
            (allocation_transfer a code cx) (allocation_rows 2 a code entry cx)
      | None => Some (LengthMismatch 0 0)
      end
  | _ => Some (LengthMismatch 0 0)
  end.

Local Definition rejected pc := Some (RejectedLine pc RejectedTransfer).

Example second_allocation_rejected :
  nth_error (make_word_code 8 true) 34 = Some (ins0 "call" [plt alloc_aligned]) /\
  diagnostic 8 true (fun code => code) = rejected 34 /\
  make_word_checked 8 true = None.
Proof. vm_compute. repeat split. Qed.

(** ## Changes to the emitted instructions

    A missing thread argument or non-power-of-two alignment
    makes the call invalid. A change to the pointer after
    allocation can invalidate the header access, or just
    the later read that relies on the earlier guard. *)

Local Definition changed al pc l :=
  diagnostic al false (fun code => at_line code pc l).

Example changed_arguments :
  changed 8 22 (ins "mov" "q" [reg "r10";reg "rdi"]) = rejected 23 /\
  changed 64 23 (ins "mov" "l" [imm 48;reg "edx"]) = rejected 24 /\
  changed 64 23 (ins "mov" "l" [imm 64;reg "ecx"]) = rejected 24.
Proof. vm_compute. repeat split. Qed.

Example changed_lower :
  changed 8 24 (ins "lea" "q" [mem 8 "rax";reg "rax"]) = rejected 34 /\
  changed 8 43 (ins "mov" "q" [mem 1 "rax";reg "r10"]) = rejected 43.
Proof. vm_compute. repeat split. Qed.

(** A copy of the input [%rax] in a callee-saved register
    or slot cannot become a pointer to the new object.
    Both aliases disappear. The ordinary frame-pointer
    spill survives. *)

Example stale_result_aliases :
  let old := Facts (fun _ => Some (Origin RAX 0))
    [(-16%Z,Origin RAX 16);(-8%Z,Origin RBP 0)] in
  let reset := allocation_words old in
  known_reg reset RBX = None /\
  known_slot reset (-16) = None /\
  known_slot reset (-8) = Some (Origin RBP 0) /\
  known_reg reset RAX = Some (Origin RAX (-16)).
Proof. vm_compute. repeat split. Qed.
