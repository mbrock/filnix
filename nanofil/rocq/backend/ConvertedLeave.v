(** A call into another file changes the names available to the
    collector. We transfer the saved [[root]]s to the callee and back
    without changing the arguments, the result or the memory. The
    packet-indexed handler will use this transfer on return. No
    top-level theorem uses it yet. *)
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  SelectCrossProtect Amd64ProcedureLoop FunctionImage FileCuts ImageViews Receipt BufferReturn.
From Backend Require BufferEntry BufferBody BufferCells ViewTransport LinkedIR LinkedRows ExitHistory Ledger.
Local Open Scope Z_scope.
From Backend Require BufferedOrigin GenericMiss ColdOrigin PacketTransfer SelectRetained.
Section Leave.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> String.string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.

(** The caller recovers the slots it lent, even if it entered through an adapter. *)
Lemma leave : forall i p u j q D origin how D' raw site cfg F v o t first,
  let src := active_world V i D in let dst := active_world V j D' in let E := LinkedIR.E_link L in
  let k := address_of (addr (files i)) (S p) in
  GenericMiss.generic_entry files locate relocate V L i p u j q D origin how D' raw site cfg F ->
  LinkedRows.environments L -> stack_space src (BufferedOrigin.lender origin) -> slots_at (BufferedOrigin.lender origin) v ->
  ExitHistory.trace src E first (call_memory raw) -> Ledger.account dst (call_memory raw) t ->
  BufferReturn.report E dst (env (files j)) raw k v site o t ->
  Receipt.receipt E src (env (files i)) (env (files j)) F D' raw k v site o t /\ ExitHistory.trace src E first t.
Proof.
  intros i p u j q D origin how D' child site cfg F v o t first src dst E k
    (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      Link & Found & Name & _ & Label & _ & Child & _ & Valid & (( _ & Source & Base & Loan & _ & Survive & _) & _) & Entry & Reg & _)
    Envs Space Slots Trace Account Report.
  assert (Preserve : SelectRetained.preservation src (program (files i)) origin).
  { destruct how; [exact (ColdOrigin.source_preservation _ _ _ Source)|now destruct Source as (_ & _ & _ & _ & ? & _)]. }
  assert (Ready : SelectRetained.preservation src (program (files i)) (BufferedOrigin.lender origin)).
  { unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered origin); [destruct Preserve; constructor; assumption|assumption]. }
  assert (Same : call_machine (BufferedOrigin.lender origin) = call_machine origin)
    by (unfold BufferedOrigin.lender; destruct (BufferedOrigin.buffered origin); reflexivity).
  assert (Lent : loan F = SelectRep.lent (BufferedOrigin.lender origin))
    by (unfold BufferedOrigin.lender,BufferedOrigin.lent in *; destruct (BufferedOrigin.buffered origin); assumption).
  rewrite Child in *.
  refine (BufferReturn.resume L src (program (files i)) (BufferedOrigin.lender origin) (mkFunctionCall symbol f xs (c_mem cfg) (push_address u k)) F thread D' (env (files i)) (env (files j)) k v site o t first
    Envs Link Name Found Label Ready Space Slots (eq_trans Base (eq_sym Same)) Lent Valid Entry _ Reg Trace Account _).
  { now rewrite Same. }
  destruct Report as (ys & words & raw & fr & fuel & ir & K & ro & arr & Conv & Out & Frame & Neg & Run & Stack & Final & Exit & Clean & Free &
    Restore & Parents & Words & Heap & Lock & Back & End & (Scan & Cells & Aux) & Held & Fit & Typed).
  exists ys,words,raw,fr,fuel,ir,K,ro,arr. do 11 (split; [assumption|]). split.
  - intros a z C. destruct (Parents a z C) as (X & Y & R & Tail).
    exact (conj X (conj Y (conj (ViewTransport.origin V D' j i _ _ R) Tail))).
  - split; [exact Words|]. split; [exact (ViewTransport.keep V D' j i _ _ _ _ _ _ Heap)|].
    split; [exact Lock|]. split; [exact Back|]. split; [exact End|].
    split; [exact (conj (ViewTransport.shape V D' j i _ _ _ _ _ Scan) (conj Cells Aux))|].
    split; [destruct Held; constructor; assumption|now split].
Qed.
End Leave.
