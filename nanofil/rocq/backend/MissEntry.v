(** A signature miss can change the named arguments without changing
    the [[snapshot]]. The adapter reads the original packet and binds
    the converted prefix in its private frame.
    No top-level theorem uses this entry contract yet. *)
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  SelectCrossProtect Amd64ProcedureLoop FunctionImage FileCuts ImageViews Receipt.
From Backend Require BufferEntry BufferBody BufferReturn BufferedOrigin GenericMiss LinkedIR LinkedRows ExitHistory Ledger
  PacketRoot SelectPacket SelectVariadicDepth SelectNamedTarget SelectInv SelectRetained SelectFileExit Amd64AuditWorld SelectFramed.
From Backend Require Import SelectAdmission SelectMap SelectStack SelectRebind SelectCrossRestore SelectMapKeep SelectAuxKeep OpenIR.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require Import SelectVariadicDepth.
(** One depth check per function covers every supported packet. *)
Definition fits f rc := promotion_bound + PacketRoot.drop f + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack.

(** The argument count bounds the space the adapter uses for promotion. *)
Lemma fits_at_site f rc site : fits f rc -> BufferEntry.check f site = true ->
  SelectVariadicDepth.promotion_depth (site_args site) + PacketRoot.drop f + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack.
Proof.
  intros Fit Test. unfold BufferEntry.check in Test. repeat rewrite andb_true_iff in Test.
  destruct Test as [[[[Len _] _] _] _]. apply Nat.leb_le in Len.
  pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Len))). unfold fits in Fit. lia.
Qed.

(** The adapter uses the same retained objects for the packet, the heap
    and the registered [[root]]s. The caller's result class determines
    how it reads the return cell, not how the provider enters. *)
Definition entry w md c K ro site ys words rc := let s := call_machine c in let m := call_memory c in
  let f := call_function c in
  BufferedOrigin.source w md c (BufferedOrigin.packet ys (call_arguments c)) /\
  BufferEntry.cells w c K ro site ys words /\
  Forall (fun p => In (fst p) [W;L;P]) (fn_params f) /\
  Forall (fun a => In (SelectPacket.arg_class a) [W;L;P]) (buffer_args (site_args site)) /\
  In (fn_ret f) [RVoid;RClass W;RClass L;RClass P] /\
  local_objects f = [] /\ SelectNamedTarget.separate f = true /\
  stack s mod 16 = 8 /\ stack s + 8 <= size_modulus S64 /\
  limit s <= stack s - 24 + SelectVariadicDepth.promotion_depth (site_args site) /\ fits f rc /\
  backing (limit s - stack_slack) (Amd64AuditWorld.World s m ro (fun _ => CNone)) /\
  private_heap s K m ro (arrays_of s) s /\ caller_roots w K s m /\ cache_state w K m ro s /\
  shadow_rules w s K m (arrays_of s) s /\ protected_apart w s K m (arrays_of s) s /\
  BufferBody.registration (registered_frame w) w c K ro.
