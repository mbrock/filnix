(** A return instruction still sees the callee's live local objects.
    The caller sees those objects after cleanup. We connect both
    memories to the same execution of the callee. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime ExternalMachine.
From Backend Require Import Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectIndirectLink SelectImport SelectCrossEdge Gimso SelectFootprint.
From Backend Require SelectFramed SelectRetained BufferEntry PacketRoot SelectReturn BufferedOrigin
  SelectFileExit ConvertedResult IndexedReport LinkedIR OpenIR.
From Backend Require SelectInv Ledger.
From Nanofil Require Import Machine.
Import ListNotations.
Local Open Scope Z_scope.
Definition packet pre E (scan : tracked -> Prop) F w ge c k v o t := exists fr fuel ir (K : tracked) ro arrays,
  call_frame (call_function c) (call_arguments c) = Some fr /\ fuel < 0 /\
  ir_runs E ge (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final ge ir o /\
  same_exit (Returned k) o /\ c_mem ir = pre /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  k = continuation F /\ SelectFramed.restored c k v /\ SelectInv.callers_linked w (outer F) (call_machine c) v /\
  (forall r, fn_ret (call_function c) = Abi.result_ret r -> buffer_result w K t ro c v r o o) /\
  retained w (outer F) t v K ro arrays /\ lock_state w (bytes v) (tls (outer F)) = released /\
  (forall x, loan F x -> mapped v x = mapped (outer F) x) /\ word_at v (tls (outer F)) = limit (outer F) /\
  scan K /\ SelectRetained.holds (registered_frame w) w c t v K ro arrays.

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
Definition tied (pre : mem) :=
  packet pre E (fun K => context_slots w s K t v (stack v))
    (Context s (BufferEntry.loan c) (SelectReturn.caller_pc s) []
      (Footprint (fun _ => False) (fun _ _ => False)) (plain (fun _ => False)) (fun _ => false) (arrays_of s) [])
    w ge c k v raw t /\ objects_fit (m_regions t) /\ SelectFileExit.packet (fn_ret f) raw.
Lemma forget pre : tied pre ->
  PacketRoot.packet_delivery E (fun K => context_slots w s K t v (stack v))
    (Context s (BufferEntry.loan c) (SelectReturn.caller_pc s) []
      (Footprint (fun _ => False) (fun _ _ => False)) (plain (fun _ => False)) (fun _ => false) (arrays_of s) [])
    w ge c k v raw t /\ objects_fit (m_regions t) /\ SelectFileExit.packet (fn_ret f) raw.
Proof.
  intros [(fr & fuel & ir & K & ro & arr & Frame & Neg & Run & Parents & Final & Exit & _ & Rest) More].
  split; [|exact More]. exists fr,fuel,ir,K,ro,arr. do 6 (split; [assumption|]). exact Rest.
Qed.
End Return.
Definition returned E w ge c k v raw pre := exists t, tied E w ge c k v raw t pre /\ Ledger.account w (call_memory c) t.
