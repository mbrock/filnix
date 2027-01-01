(** A fixed body returns to the adapter before the caller observes a
    result. The body sees the converted arguments. The caller reads
    the same return cell at its own width. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime ExternalMachine.
From Backend Require Import Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectIndirectLink SelectImport SelectCrossEdge Gimso SelectFootprint.
From Backend Require SelectFramed SelectRetained BufferEntry PacketRoot SelectReturn BufferedOrigin
  SelectFileExit ConvertedResult IndexedReport LinkedIR OpenIR.
From Backend Require FixedActivation DoubleResult.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Return.
Variable E : OpenIR.effect.
Variable w : world.
Variable ge : genv.
Variable c : function_call.
Variable k : Z.
Variable v : machine.
Variable raw : outcome.
Variable t : Memory.mem.
Let s := call_machine c.
Let f := call_function c.
Definition result :=
  PacketRoot.packet_delivery E (fun K => context_slots w s K t v (stack v))
    (Context s (BufferEntry.loan c) (SelectReturn.caller_pc s) []
      (Footprint (fun _ => False) (fun _ _ => False)) (plain (fun _ => False)) (fun _ => false) (arrays_of s) [])
    w ge c k v raw t /\ objects_fit (m_regions t) /\ SelectFileExit.packet (fn_ret f) raw.

(** The root observes the declared result class. The IR run ends
    before cleanup, whereas the returned cell describes the heap
    after cleanup. Both facts refer to the same run. *)
Lemma external site : result -> fn_ret f = Abi.result_ret (site_result site) ->
  exists fr fuel ir, call_frame f (call_arguments c) = Some fr /\ fuel < 0 /\
    ir_runs E ge (mkConfig fr [] (call_memory c) fuel) ir /\ final ge ir raw /\
    same_exit (Returned k) raw /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
    SelectFramed.restored c k v /\ exists K ro arrays, heap_on K t ro arrays v /\
      SelectIndirectLink.buffer_result w K t ro c v (site_result site) raw raw.
Proof.
  intros [(fr & fuel & ir & K & ro & arr & Frame & Neg & Run & _ & Final & Exit & Clean & _ & _ &
    Restore & _ & Cell & Heap & _) _] Ret.
  exists fr,fuel,ir. do 6 (split; [assumption|]). split; [exact Restore|]. exists K,ro,arr.
  split; [|exact (Cell _ Ret)]. exact (storage _ _ _ _ _ _ _ Heap v eq_refl (fun _ _ => conj eq_refl eq_refl)).
Qed.

(** The compiled caller instead needs a report about its original
    arguments. Its result class may differ from the callee's. *)
Lemma compiled site xs words : result -> variadic_func f = false ->
  BufferEntry.check f site = true ->
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted (call_arguments c) words) ->
  exists o, IndexedReport.report_at E w ge (BufferedOrigin.with_arguments c xs) k v site raw o t.
Proof.
  intros ((fr & fuel & ir & K & ro & arr & Frame & Neg & Run & Parents & Final & Exit & Clean & Free & _ &
    Restore & Links & Cell & Heap & Lock & Map & Limit & Slots & Held) & Fit & _) Fixed Check Conv.
  apply Bool.andb_true_iff in Check as [Check Caller]. apply Bool.andb_true_iff in Check as [_ Kind].
  destruct (DoubleResult.read w K t ro c v raw (site_result site) Kind Caller Cell) as (o & Read & Typed).
  exists o,(call_arguments c),words,fr,fuel,ir,K,ro,arr. split; [exact Conv|]. split.
  { rewrite (DoubleResult.conv_words_spec _ _ _ _ _ _ Conv).
    exact (DoubleResult.cell_delivers _ _ _ _ _ _ _ _ _ Kind Caller Read). }
  split.
  { change (packet_frame f (call_arguments c,xs) = Some fr).
    change (call_frame f (call_arguments c) = Some fr) in Frame.
    unfold packet_frame,call_frame in Frame |- *. now rewrite Fixed in Frame |- *. }
  do 12 (split; [assumption|]). split; [exact Map|]. split; [exact Limit|]. split; [exact Slots|].
  split; [destruct Held; constructor; assumption|now split].
Qed.
End Return.
From Backend Require Import FunctionImage ImageViews Amd64ProcedureLoop.
From Backend Require ReturnCut ProviderDelivery NextChoice DirectManifest Ledger BTied.

(** The caller needs the ledger after cleanup. The body supplies the
    memory from before cleanup when it reaches the return instruction. *)
Lemma post E w ge c k v raw pre : BTied.returned E w ge c k v raw pre -> exists t,
  result E w ge c k v raw t /\ Ledger.account w (call_memory c) t.
Proof. intros (t & H & L). exists t. split; [exact (BTied.forget _ _ _ _ _ _ _ _ _ H)|exact L]. Qed.

Definition at_label_by run E w ge c : FileCall.exit_contract :=
  if BufferedOrigin.fixed_buffer c then fun b why v o m => match why with
  | Returned k => BTied.returned E w ge b k v o m
  | AccessFailure => FileCall.result (function_lower w) b AccessFailure v o m
  | StackOverflow => True end
  else if PacketRoot.adapter c then ProviderDelivery.result E w ge
  else ReturnCut.result_by run w ge.

(** The packet proofs unfold the label once to inspect both tests.
    We expand the shared selector here so those tests remain visible. *)
Definition at_label {count} (files : Fin.t count -> file) (V : @views count) providers i D c : FileCall.exit_contract :=
  Eval cbv beta delta [at_label_by] in
  let owner := DirectManifest.owner providers in let image := NextChoice.image files owner V in
  let L := NextChoice.links image owner in let E := LinkedIR.E_link_roots extra L in let w := active_world V i D in
  at_label_by (ir_runs E) E w (env (image i)) c.
End PrivateRoots.
