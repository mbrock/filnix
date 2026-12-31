(** A caller may ignore the result that a callee returns. The
    packet-indexed handler will keep the callee's original outcome
    until it has checked the caller's [[frame]]. No top-level theorem
    uses this report yet. *)
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import SelectFootprint Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  SelectCrossProtect Amd64ProcedureLoop FunctionImage FileCuts ImageViews Receipt.
From Backend Require BufferEntry BufferBody BufferReturn BufferedOrigin GenericMiss LinkedIR LinkedRows ExitHistory Ledger
  PacketRoot SelectPacket SelectVariadicDepth SelectNamedTarget SelectInv SelectRetained SelectFileExit Amd64AuditWorld SelectFramed.
From Backend Require Import SelectAdmission SelectMap SelectStack SelectRebind SelectCrossRestore SelectMapKeep SelectAuxKeep OpenIR.
Import ListNotations.
Local Open Scope Z_scope.
(** Both outcomes describe the same execution and the same return cell. *)
Definition report_at E w dst c k v site raw o t :=
  let s := call_machine c in let f := call_function c in let xs := call_arguments c in
  exists ys words fr fuel ir (K : tracked) ro arr,
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys words) /\
  LinkedIR.delivery (site_result site) words raw = Some o /\ packet_frame f (ys,xs) = Some fr /\ fuel < 0 /\
  OpenIR.open_reachable E dst (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  same_exit (Returned k) raw /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  SelectFramed.restored c k v /\ SelectInv.callers_linked w s s v /\ buffer_result w K t ro c v (site_result site) raw o /\
  retained w s t v K ro arr /\ lock_state w (bytes v) (tls s) = released /\
  (forall x, BufferEntry.loan c x -> mapped v x = mapped s x) /\ word_at v (tls s) = limit s /\
  context_slots w s K t v (stack v) /\ SelectRetained.holds (registered_frame w) w c t v K ro arr /\
  objects_fit (m_regions t) /\ exists zs, result_packet (site_result site) o zs.

(** The caller can use the ordinary report once it has checked the original result. *)
Lemma forget E w dst c k v site raw o t :
  report_at E w dst c k v site raw o t -> BufferReturn.report E w dst c k v site o t.
Proof. intros (ys & words & fr & fuel & ir & K & ro & arr & H). exists ys,words,raw,fr,fuel,ir,K,ro,arr. exact H. Qed.

(** Every ordinary report contains a witness for the callee's result. *)
Lemma index E w dst c k v site o t :
  BufferReturn.report E w dst c k v site o t -> exists raw, report_at E w dst c k v site raw o t.
Proof. intros (ys & words & raw & fr & fuel & ir & K & ro & arr & H). exists raw,ys,words,fr,fuel,ir,K,ro,arr. exact H. Qed.
