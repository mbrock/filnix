(** When the callee returns, the caller recovers the stack space that
    it lent to the call. The registered bytes account for the rest of
    the caller's frame, including its links to older frames. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require MissScan.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep.
From Backend Require Import SelectCrossRestore SelectCrossEdge FunctionImage.
From Backend Require BufferedOrigin ColdOrigin FastEvent LinkedIR LinkedRows Ledger ExitHistory History ThroughExit.
Import ListNotations.
Local Open Scope Z_scope.

(** The lender's roots and stack bounds suffice to restore its frame,
    even when it entered through an adapter. *)
Theorem restore_by E w origin c F thread D ge pc v o m :
  let a := call_machine origin in let s := call_machine c in
  (exists K,caller_roots w K a (call_memory origin)) -> stack_space w origin -> (represents_memory w v m -> slots_at origin v) ->
  outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered F w c -> surviving a s -> registered_at w thread c F D ->
  compiled_delivery E (rebind w D) ge c pc v o m ->
  delivered_open_with E F (rebind w D) ge c pc v o m.
Proof.
  intros a s Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles)
    (fr & fuel & ir & K & ro & arr & Start & Neg & Run & Empty & Done & Exit & Free & Out & _ &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held & Reserve).
  pose proof Entry as (Addr & _ & _ & _ & _ & Limit & Thread & High & _).
  assert (State : retained w s m v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists fr,fuel,ir,K,ro,arr. split; [exact Start|]. split; [exact Neg|]. split; [exact Run|].
  split; [exact Empty|]. split; [exact Done|]. split; [exact Exit|]. split; [exact Free|]. split; [exact Out|].
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained_by w origin c F Ready Base Entry Links Space v m K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin c F Base Entry v D
          (Overflow (history _ _ _ _ _ _ _ State)) Loan Back _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        intros x Range Miss. apply Complete. right. rewrite Base. now split.
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|exact (conj Held Reserve)].
        exact (compiled_entries w D (outer F) s v (SelectContext.kept F) (call_memory c) K m
          Thread Slots Pins (pins_held _ _ _ _ _ _ _ _ Held) Handles (handles_held _ _ _ _ _ _ _ _ Held)).
Qed.

(** The caller observes the result at its own width. Narrowing discards
    the high bits and widening preserves the unsigned word. *)
Lemma result sig r o : compatible_result sig (Abi.result_ret r) -> packet sig o ->
 exists zs, OpenIR.result_packet r (LinkedIR.observed r o) zs.
Proof.
 intros [->|[[-> E]|[-> E]]] P.
 - destruct (P r eq_refl) as [zs Q]. destruct r as [|n []|],o as [[x| |]| | | | | | | |];try (exists zs;exact Q).
   exists [WInt (wrap S32 x)]. split;[reflexivity|]. split;[apply wrap_range|now split].
 - destruct r as [|n []|];try discriminate. destruct (P (CResult n L) eq_refl) as [zs Q].
   destruct o as [[x| |]| | | | | | | |];try contradiction;destruct Q as [_ [Word [_ Ok]]];try contradiction.
   exists [WInt (wrap S32 x)]. split;[reflexivity|]. split;[apply wrap_range|now split].
 - destruct r as [|n []|];try discriminate. destruct (P (CResult n W) eq_refl) as [zs Q].
   destruct o as [[x| |]| | | | | | | |];try contradiction;destruct Q as [_ [Word [_ Ok]]];try contradiction.
   exists [WInt x]. split;[reflexivity|]. split;[change (0 <= x < 2^32) in Word;change (0 <= x < 2^64);lia|now split].
Qed.

(** The machine return, the linked call and the allocation history
    all use the memory left after the callee frees its locals. *)
Theorem through {extra} L w A B origin how s b xs ys m p u F thread D q v o last child initial :
 let E := LinkedIR.E_link_roots extra L in let k := address_of (addr A) (S p) in let c := invoke b ys m u k in
 let lender := BufferedOrigin.lender origin in
 LinkedRows.environments L -> FastEvent.fast_ask_roots extra L w A B origin how s b xs ys m p u F thread D q ->
 compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result s)) ->
 stack_space w lender -> slots_at lender v -> ExitHistory.trace w E initial m -> Ledger.account w m last ->
 cleanup_result E (rebind w D) (env B) child c (Returned k) v o last ->
 exists t, delivered_open_with E F (rebind w D) (env B) c k v o t /\
 LinkedIR.accepted E (env A) s xs m (LinkedIR.observed (site_result s) o) t /\
 History.paid w m t /\ ExitHistory.trace w E initial t.
Proof.
 intros E k c lender Envs Ask Match Space Slots Before Account [_ Done].
 destruct (Done k eq_refl) as (t & Given & Fit & Typed & Pop).
 pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Context & [(Valid & Source & Base & Loan & _ & Links & _) _] & _ & _ & Entry) & _ & Reg & _).
 assert (Roots:exists K, caller_roots w K (call_machine lender) (call_memory lender)).
 { unfold lender,BufferedOrigin.lender. assert (P:preservation w (program A) origin).
   { exact (MissScan.preserve _ _ _ _ Source). }
   destruct (BufferedOrigin.buffered origin);exact (entry_frames _ _ _ P). }
 assert (Base':outer F = call_machine lender) by (unfold lender,BufferedOrigin.lender;destruct (BufferedOrigin.buffered origin);exact Base).
 assert (Loan':loan F = lent lender) by (unfold lender,BufferedOrigin.lender;unfold BufferedOrigin.lent in Loan;destruct (BufferedOrigin.buffered origin);exact Loan).
 rewrite <- Base,Base' in Links.
 pose proof (restore_by E w lender c F thread D (env B) k v o t Roots Space (fun _ => Slots) Base' Loan' Context Entry Links Reg Given) as Delivery.
 destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & _ & Empty & _).
 pose proof (result _ _ _ Match Typed) as Packet.
 pose proof (FastEvent.same_exit_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Delivery Packet) as Effect.
 pose proof (LinkedRows.E_link_boundary_roots extra _ _ _ _ _ _ _ Envs Effect Bytes Empty Fit Packet) as Bound.
 assert (Accepted : LinkedIR.accepted E (env A) s xs m (LinkedIR.observed (site_result s) o) t) by exact (conj Effect (fun _ => Bound)).
 pose proof (ThroughExit.refund _ _ _ _ _ Account Pop (LinkedIR.lifetimes _ _ _ _ Bound)) as Carry.
 pose proof (History.finish _ _ _ _ _ Carry Pop) as Paid.
 exists t. exact (conj Delivery (conj Accepted (conj Paid (ExitHistory.returned w E _ _ _ _ _ _ _ Before Accepted Paid)))).
Qed.
