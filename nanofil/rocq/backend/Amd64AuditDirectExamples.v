(** This function loads a word at a pointer plus a byte
    index supplied by its caller. The index may be negative.
    Adding it may wrap. The checker needs the original
    [[capability]] and the final address, but does not have
    to predict the sum. *)

From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile PizlonateEvidenceProof
  Amd64Word Amd64Machine Amd64Step Amd64Procedure Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditState Amd64AuditClaims Amd64AuditDecode
  Amd64AuditEffect Amd64AuditCheck Amd64AuditRun Amd64AuditSpans
  Amd64AuditDirect Amd64AuditGuard Amd64AuditInterface Amd64AuditCompiler Amd64AuditSafety
  Amd64AuditReport.
From Backend Require PizlonateProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition unchecked_lookup :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "lookup") (TAtom "export") (RClass L)
      [(P,TAtom "ptr");(L,TAtom "index")]
      [mkUBlock (TAtom "entry") []
        [UCore (Let (TAtom "x") P Add [Tmp (TAtom "ptr"); Tmp (TAtom "index")]);
         ULoad (TAtom "v") L LdL (Tmp (TAtom "x"))]
        (JRet (Tmp (TAtom "v")))])].

Definition lookup_entry := "pizlonatedFIP2529_lookup".

(** ## The address at the load

    We recover the only possible grant at the actual
    memory operand. The proof permits a machine with no
    mapping for the bytes at that address. *)

Definition lookup_bounds := CallBounds 88 [RCX].
Local Definition load_word := ins "mov" "q" [mem 0 "rax";reg "r10"].

Lemma lookup_shape :
  match compile_report 2 CMCombined unchecked_lookup with
  | AcceptedAssembly [IFunc f] outputs =>
      match function_interface (module_symbols [IFunc f]) f with
      | Some spec =>
          symbol spec = lookup_entry /\ bounds spec = lookup_bounds /\
          nth_error (output_lines outputs) 26 = Some load_word
      | _ => False
      end
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Local Opaque compile_report load_word.

Theorem indexed_read_authorized :
  exists md outputs, compile_report 2 CMCombined unchecked_lookup = AcceptedAssembly md outputs /\
    forall w rt hs tick v, well_placed lookup_bounds w -> poll_contract lookup_bounds w rt ->
    arrives rt hs lookup_entry (output_lines outputs) (initial w) tick 26 v ->
    access_res (objects w) (get_reg S64 RAX v) (authority w RCX) 8 Read 1 = Some ok.
Proof.
  pose proof lookup_shape as Shape.
  destruct (compile_report _ _ _) as [md outputs|] eqn:Compiled; [|contradiction].
  exists md,outputs. split; [reflexivity|].
  destruct md as [|[f| | |] [|it tail]]; try contradiction.
  destruct (accepted_memory_safety _ _ _ _ _ Compiled O f eq_refl) as (spec & Spec & Safe).
  rewrite Spec in Shape.
  destruct Shape as (Entry & Frame & Line).
  unfold safe_entry in Safe. rewrite Entry, Frame in Safe.
  intros w rt hs tick v Layout Poll Visit.
  destruct (Safe w rt hs Layout Poll _ _ _ Visit) as (_ & Each).
  change (nth_error (output_lines outputs) 26 = Some (Ins "mov" (Some "q") [mem 0 "rax";reg "r10"])) in Line.
  destruct (Each _ _ _ Line) as (op & Decode & Permissions & _).
  change (Some (Ordinary (ILoad S64 (mkAddress RAX 0) R10)) = Some op) in Decode.
  injection Decode as <-.
  destruct (proj2 (Permissions (mkAddress RAX 0) 8 Read eq_refl) eq_refl)
    as (root & obj & _ & [<-|[]] & _ & _ & _ & Allowed).
  unfold effective_address in Allowed. cbn [address_base address_displacement] in Allowed.
  rewrite Z.add_0_r, wrap_small in Allowed by apply get_reg_range.
  exact Allowed.
Qed.

(** ## Changing the instruction

    An eight-byte read check suffices for the last byte
    of the word. It cannot cover a store, an access through
    a different register or a load beyond the word. *)

Example changed_operand :
  let test := GuardTest None 8 Read 1 in
  contains_operand test (mkAddress RAX 7) 1 Read 1 = true /\
  contains_operand test (mkAddress RAX 8) 1 Read 1 = false /\
  contains_operand test (mkAddress RAX (-1)) 1 Read 1 = false /\
  contains_operand test (mkAddress RAX 0) 8 Write 1 = false /\
  contains_operand test (mkAddress RAX 0) 8 Read 8 = false /\
  contains_operand test (mkAddress RDX 0) 8 Read 1 = false /\
  contains_operand (GuardTest (Some Lower) 8 Read 1) (mkAddress RAX 0) 8 Read 1 = false.
Proof. vm_compute. repeat split. Qed.
