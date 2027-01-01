(** A variadic adapter returns a value at the provider's width. We
    recover the value that the suspended caller reads from the same
    cell and keep its private [[root]]s registered across the call. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectContext SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice GenericMiss JointInvariant JointReceipt StackWindow
  BufferedOrigin SelectReturn LinkedIR LinkedRows ConvertedDelivery ConvertedLeave IndexedReport
  ExitHistory PrivateHeap Receipt MissEntry.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Let entry loader := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.

(** The actual result fixes the outcome before conversion. The entry
    and the report agree on the converted prefix because both convert
    the same original arguments at the same call site. *)
Theorem leave_with {loader} i p u j q D c how d child site cfg F ys words rc receive v body t :
  let w := active_world V i D in let dst := active_world V j d in
  let k := address_of (addr (files i)) (S p) in let ge := env (files j) in
  LinkedRows.environments L -> entry loader i D c how -> entry loader j d child (BufferedOrigin.packet ys (call_arguments child)) ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d child site cfg F ->
  MissEntry.entry dst (program (files j)) child (SelectCrossMap.live dst (kept F) (call_machine child) (call_memory child))
    (readonly F) site ys words rc ->
  receive = (fun y => exists o m, Receipt.receipt E w (env (files i)) ge F d child k y site o m) ->
  ConvertedDelivery.returned E dst ge site child (Returned (SelectReturn.caller_pc (call_machine child))) v body t ->
  StackWindow.full (BufferedOrigin.lender first) v ->
  receive v /\ PrivateHeap.registered extra t /\ ExitHistory.trace w E (call_memory child) t /\
  exists o, LinkedIR.delivery (site_result site) words body = Some o /\
    IndexedReport.report_at E dst ge child k v site body o t /\ Receipt.receipt E w (env (files i)) ge F d child k v site o t.
Proof.
  intros w dst k ge Envs (_ & _ & _ & _ & _ & _ & _ & Space & Within & _)
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Roots) Ask (_ & (_ & _ & Conv & _) & _) Reply [Account [o Report]] Full.
  pose proof Ask as (_ & _ & _ & _ & _ & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & Cont & _ & [Prov _] & [Ret _] & _).
  assert (Pc : SelectReturn.caller_pc (call_machine child) = k) by exact (eq_trans Ret Cont).
  rewrite Pc in Report.
  destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
  destruct (ConvertedLeave.leave (extra:=extra) files locate relocate V L i p u j q D c how d child site cfg F v o t (call_memory child)
    Ask Envs Loan (Within v Full) (ExitHistory.begin _ _ _) Account (IndexedReport.forget _ _ _ _ _ _ _ _ _ _ Report)) as [Paid Trace].
  split; [rewrite Reply; now exists o,t|]. split.
  - destruct Account as (ls & [Persist _] & _). exact (PrivateHeap.retained _ _ _ Persist Roots).
  - split; [exact Trace|]. exists o. split; [|now split].
    destruct Report as (zs & conv & fr & fuel & ir & K & ro & arr & Actual & Out & _).
    rewrite Conv in Actual. now injection Actual as <- <-.
Qed.
Definition leave := @leave_with None.
End Image.
