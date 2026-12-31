(** A fixed function can start at its public adapter. We state what
    remains to prove when the adapter finishes loading the arguments
    and calls the fast entry. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64File Amd64AuditCompiler Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Regs Amd64Compiled Gimso SelectRep SelectTerms SelectRuntime SelectHeap SelectFootprint SelectDriver
  SelectCrossEdge FunctionImage BufferedOrigin.
From Backend Require SelectHomes SelectGenericLines SelectGenericEntry SelectGenericRead BufferEntry BufferBody.
From Backend Require FixedActivation FixedSender FixedAnchor.
Local Open Scope Z_scope.

(** The caller opens the packet once. The prologue supplies the receipt
    for those cells, and the call pushes the address of the epilogue. *)
Definition transfer := forall w md os rt (a : addresses rt (output_lines os)) ge table family c how,
  let A := File md (output_lines os) rt a ge table in
  let s := call_machine c in let f := call_function c in let ps := fn_params f in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  built A -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  all_in_family family md = true -> honest w rt ->
  FixedActivation.target w A c -> FixedActivation.fixed_ready w md c how ->
  exists site xs words K ro tag need ws res q,
    BufferEntry.cells w (with_arguments c xs) K ro site (call_arguments c) words /\
    (match how with ordinary => True | packet ys raw => ys = call_arguments c /\ raw = xs end) /\
    Abi.public_object f = Some (FastAndGeneric tag need ws res) /\
    label_pc (output_lines os) (call_label c) = Some q /\
    let resume := (q + List.length (SelectGenericLines.prologue (call_label c) need ws pop))%nat in
    forall h zs t,
      SelectGenericRead.receipt (home_lower w K (call_memory c) ro s) ps (call_arguments c) zs t ->
      SelectGenericRead.installed (SelectGenericEntry.ready_bank c s need h) t pop ->
      let u := push_address t (address_of a resume) in
      let b := mkFunctionCall (impl_symbol tag (name_text (fn_name f))) f (call_arguments c) (call_memory c) u in
      SelectRuntime.ready w md b /\ FixedAnchor.anchor w md os a how c b u.

Lemma thread_top w md c how u : FixedActivation.fixed_ready w md c how ->
  tls u = tls (call_machine c) -> tls u + 24 <= size_modulus S64.
Proof.
  intros Ready ->. destruct (FixedSender.bounds _ _ _ _ Ready) as (_ & (Top & _) & _). lia.
Qed.
