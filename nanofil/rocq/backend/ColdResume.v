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

From Backend Require ColdLinked ColdProduce BufferReturn.
Theorem resume_framed {extra} L w md origin c F thread D src dst k v site o t first :
  let E := ColdLinked.framed extra L in let s := call_machine c in let a := call_machine origin in
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function c) ->
  fn_name (call_function c) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function c)) ->
  BufferEntry.label (call_function c) = Some (call_label c) ->
  preservation w md origin -> stack_space w origin -> slots_at origin v -> outer F = a -> loan F = lent origin ->
  valid_context w F c -> entered_generic F w c (buffer_args (site_args site)) -> surviving a s -> registered_generic w thread c F D ->
  ExitHistory.trace w E first (call_memory c) -> Ledger.account w (call_memory c) t ->
  BufferReturn.report E (rebind w D) dst c k v site o t ->
  receipt E w src dst F D c k v site o t /\ ExitHistory.trace w E first t.
Proof.
  intros E s a Envs Link Name Found Label Ready Space Overflow Base Loan Valid Entry Links (_ & Complete & _ & _ & Pins & Handles) Trace Account
    (ys & words & raw & fr & fuel & ir & K & ro & arr & Conv & Out & Frame & Neg & Run & Stack & Final & Exit & Clean & Free &
      Restore & Parents & Words & Small & Lock & Back & End & Slots & Held & Fit & Typed).
  pose proof Entry as (Addr & _ & _ & _ & Limit & Thread & High & _ & _ & _ & _ & _ & Bytes & _ & Empty & _).
  assert (Eff : E src site (call_arguments c) (call_memory c) o t).
  { refine (ColdProduce.compiled extra L _ _ _ _ _ _ _ _ Link Name Found _).
    exists ys,words,fr,fuel,ir,raw. repeat first [assumption|split]. }
  pose proof (LinkedRows.E_link_boundary_roots extra L _ _ _ _ _ _ Envs (ColdLinked.linked extra L _ _ _ _ _ _ Eff) Bytes Empty Fit Typed) as Bound.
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
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64File SelectTerms SelectRep
  SelectRuntime SelectContext SelectFramedSafety SelectImport SelectIndirectLink SelectCrossEdge
  SelectCrossProtect Amd64ProcedureLoop FunctionImage FileCuts ImageViews Receipt.
From Backend Require BufferEntry BufferBody BufferCells ViewTransport LinkedIR LinkedRows ExitHistory Ledger.
Local Open Scope Z_scope.
From Backend Require BufferedOrigin GenericMiss MissScan PacketTransfer SelectRetained.
Section Leave.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> String.string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.

(** The caller recovers the slots it lent, even if it entered through an adapter. *)
Lemma leave {extra} : forall i p u j q D origin how D' raw site cfg F v o t first,
  let src := active_world V i D in let dst := active_world V j D' in let E := ColdLinked.framed extra L in
  let k := address_of (addr (files i)) (S p) in
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D origin how D' raw site cfg F ->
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
  { exact (MissScan.preserve _ _ _ _ Source). }
  assert (Ready : SelectRetained.preservation src (program (files i)) (BufferedOrigin.lender origin)).
  { unfold BufferedOrigin.lender. destruct (BufferedOrigin.buffered origin); [destruct Preserve; constructor; assumption|assumption]. }
  assert (Same : call_machine (BufferedOrigin.lender origin) = call_machine origin)
    by (unfold BufferedOrigin.lender; destruct (BufferedOrigin.buffered origin); reflexivity).
  assert (Lent : loan F = SelectRep.lent (BufferedOrigin.lender origin))
    by (unfold BufferedOrigin.lender,BufferedOrigin.lent in *; destruct (BufferedOrigin.buffered origin); assumption).
  rewrite Child in *.
  refine (resume_framed (extra:=extra) L src (program (files i)) (BufferedOrigin.lender origin) (mkFunctionCall symbol f xs (c_mem cfg) (push_address u k)) F thread D' (env (files i)) (env (files j)) k v site o t first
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
