(** The [[fast-generic-convention|adapter]] saves a register and calls the
    fixed body. Each nested call must preserve the two return addresses
    and the saved register until the body returns. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Located Gimso
  SelectRep SelectStack SelectTerms SelectRuntime SelectRetained SelectHeap SelectFootprint
  SelectDriver SelectInv SelectRouting SelectFragment.
From Backend Require SelectHomes SelectReturn SelectGenericLines BufferedOrigin.
From Backend Require FixedActivation FixedSender.
Import ListNotations.
Local Open Scope Z_scope.
Section Entry.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (how : BufferedOrigin.binding).
Definition tail c b := let f := call_function c in let s := call_machine c in let t := call_machine b in
  FixedActivation.fixed_ready w md c how /\
  (exists tag need ws res pc,
    Abi.public_object f = Some (FastAndGeneric tag need ws res) /\
    b = mkFunctionCall (impl_symbol tag (name_text (fn_name f))) f (call_arguments c) (call_memory c) t /\
    SelectReturn.caller_pc t = address_of a pc /\ line_at a (address_of a pc) = Some pc /\
    let lines := SelectGenericLines.epilogue (call_label c) res (stack_bytes (SelectHomes.stack_words f)) in
    placed_at (output_lines os) pc lines /\
    forall j, (pc <= j < pc + List.length lines)%nat -> cuts os md j = false) /\
  word_at t (stack s - 8) = get_reg S64 RBX s /\ get_reg S64 RBX t = tls s /\
  (forall r, In r [RBP;R12;R13;R14;R15] -> get_reg S64 r t = get_reg S64 r s) /\
  word_at t (stack s) = SelectReturn.caller_pc s /\
  FixedSender.backed c t /\ surviving s t /\ metadata_kept w s t /\ callers_linked w s t t.
Definition anchor c b u := let s := call_machine c in let t := call_machine b in
  tail c b /\ stack t + 16 + stack_bytes (SelectHomes.stack_words (call_function b)) = stack s /\
  limit s - stack_slack + 8 <= stack t /\ tls t = tls s /\ limit t = limit s /\
  top_link s t = top_link s s /\ borrowed c b /\
  forall x, stack t <= x < stack s + 8 -> bytes u x = bytes t x.

(** A nested call can change the current machine without changing the
    private entry. Only the bytes in the saved interval need a new proof. *)
Lemma carry c b u v : anchor c b u ->
  (forall x, stack (call_machine b) <= x < stack (call_machine c) + 8 -> bytes v x = bytes (call_machine b) x) ->
  anchor c b v.
Proof. intros (A & B & C & D & E & F & G & _) V. do 7 (split; [assumption|]). exact V. Qed.
End Entry.
