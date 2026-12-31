(** A generic adapter reports the value its body returned and the
    word it left for the caller. We use the same IR execution to
    justify the caller's result, release the callee's stack objects
    and recover the caller's saved [[root]]s. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Memory Runtime Semantics ExternalMachine.
From Backend Require Import SelectFootprint Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep SelectStack
  SelectRuntime SelectRetained SelectMap SelectContext SelectFramed SelectFramedSafety SelectImport SelectAdmission
  SelectRebind SelectCrossProtect SelectFileExit SelectMapKeep SelectAuxKeep SelectCrossRestore SelectIndirectLink
  OpenIR Receipt PacketTransfer.
From Backend Require BufferEntry ExitHistory ThroughExit Ledger LinkedIR LinkedRows SelectReturn SelectInv.
Import ListNotations.
Local Open Scope Z_scope.

Definition report E w dst c k v site o t :=
  let s := call_machine c in let f := call_function c in let xs := call_arguments c in
  exists ys words raw fr fuel ir (K : tracked) ro arr,
  indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys words) /\
  LinkedIR.delivery (site_result site) words raw = Some o /\ packet_frame f (ys,xs) = Some fr /\ fuel < 0 /\
  open_reachable E dst (mkConfig fr [] (call_memory c) fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  same_exit (Returned k) raw /\ invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  (forall n b, In (n,Some b) (fr_locals (c_frame ir)) -> ~ K b) /\
  restored c k v /\ SelectInv.callers_linked w s s v /\ buffer_result w K t ro c v (site_result site) raw o /\
  retained w s t v K ro arr /\ lock_state w (bytes v) (tls s) = released /\
  (forall x, BufferEntry.loan c x -> mapped v x = mapped s x) /\ word_at v (tls s) = limit s /\
  context_slots w s K t v (stack v) /\ holds (registered_frame w) w c t v K ro arr /\
  objects_fit (m_regions t) /\ exists zs, result_packet (site_result site) o zs.

Theorem resume {extra} L w md origin c F thread D src dst k v site o t first :
  let E := LinkedIR.E_link_roots extra L in let s := call_machine c in let a := call_machine origin in
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function c) ->
  fn_name (call_function c) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function c)) ->
  BufferEntry.label (call_function c) = Some (call_label c) ->
  preservation w md origin -> stack_space w origin -> slots_at origin v -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered_generic F w c (buffer_args (site_args site)) -> surviving a s -> registered_generic w thread c F D ->
  ExitHistory.trace w E first (call_memory c) -> Ledger.account w (call_memory c) t ->
  report E (rebind w D) dst c k v site o t ->
  receipt E w src dst F D c k v site o t /\ ExitHistory.trace w E first t.
Proof.
  intros E s a Envs Link Name Found Label Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles) Trace Account
    (ys & words & raw & fr & fuel & ir & K & ro & arr & Conv & Out & Frame & Neg & Run & Stack & Final & Exit & Clean & Free &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held & Fit & Typed).
  pose proof Entry as (Addr & _ & _ & _ & Limit & Thread & High & _ & _ & _ & _ & _ & Bytes & _ & Empty & _).
  assert (Eff : E src site (call_arguments c) (call_memory c) o t).
  { refine (LinkedIR.compiled_return_roots extra L _ _ _ _ _ _ _ _ Link Name Found _).
    exists ys,words,fr,fuel,ir,raw. repeat first [assumption|split]. }
  pose proof (LinkedRows.E_link_boundary_roots extra L _ _ _ _ _ _ Envs Eff Bytes Empty Fit Typed) as Bound.
  pose proof (ThroughExit.refund w (call_memory c) t [] t Account eq_refl (LinkedIR.lifetimes _ _ _ _ Bound)) as Paid.
  assert (Accept : LinkedIR.accepted E src site (call_arguments c) (call_memory c) o t) by exact (conj Eff (fun _ => Bound)).
  split; [|eapply ExitHistory.returned; eassumption].
  assert (State : retained w s t v K ro arr) by (apply (proj2 (retained_rebind w D _ _ _ _ _ _)); exact Small).
  exists ys,words,raw,fr,fuel,ir,K,ro,arr. do 10 (split; [assumption|]).
  split; [exact (eq_trans (proj1 Restore) Addr)|]. split; [exact Restore|]. split.
  - exact (returned_links w F c v Valid Parents (fun p t L => proj1 (links_held _ _ _ _ _ _ _ _ Held p t L))).
  - split; [exact Words|]. split.
    + rewrite Base. apply retained_rebind. exact (wide_retained_by w origin (physical c) (erase F) (entry_frames _ _ _ Ready) Base (enter _ _ _ _ Entry) Links Space v t K ro arr State Lock).
    + split; [rewrite <- Thread; exact Lock|]. split.
      * rewrite Loan,Base. refine (wide_backed w origin (physical c) (erase F) Base (enter _ _ _ _ Entry) v D
          Overflow Loan _ _ (bytes_held _ _ _ _ _ _ _ _ Held)).
        -- intros x X. apply Back,BufferEntry.buffer_loan; [exact Label|].
           destruct X as [X|X]; [left|now right]. change (limit s - stack_slack <= x < stack s + 8 + 8 * 0) in X. fold s. lia.
        -- intros x Range Miss. apply Complete. right. rewrite Base. split; [exact Range|].
           intros [R|R]; apply Miss; [apply lent_stack; exact R|right; exact R].
      * split; [rewrite <- Thread,<- Limit; exact End|]. split; [|auto].
        exact (compiled_entries w D (outer F) s v (SelectContext.kept F) (call_memory c) K t
          Thread Slots Pins (pins_held _ _ _ _ _ _ _ _ Held) Handles (handles_held _ _ _ _ _ _ _ _ Held)).
Qed.
