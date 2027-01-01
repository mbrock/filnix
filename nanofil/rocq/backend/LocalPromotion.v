(** The variadic adapter copies the entire packet, including arguments
    that the function never names. We connect the words in the thread
    buffer to the [[snapshot]] that the IR builds on entry. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics Identity.
From Backend Require Import SelectRouting Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File Amd64NativeHeap
  Amd64Procedure Amd64ProcedureLoop Amd64Checks Located Gimso SelectFile SelectGetter SelectHelper
  SelectRep SelectHeap SelectFootprint SelectRuntime SelectRetained SelectInline SelectGenericSend.
From Backend Require SelectVariadicStep SelectBankGrow.
From Backend Require Import SelectPromotion Amd64AuditCompiler.
From Backend Require BufferedBase BufferedHelper BufferedHeld PacketTransfer BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.
Lemma retain w md rt c l v t K ro arrays more next flags arr :
  let m := lc_mem l in BufferedBase.ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  helper_prefix c v -> valid_call w helper v -> loans w helper v (PacketTransfer.physical c) -> call_helper rt helper v = Some t ->
  borrowed_storage w (PacketTransfer.physical c) helper v t -> represents_memory w t next -> extends K m ro more next flags ->
  (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions next) = Some (mkRegion d e Stack Live) /\ (more d -> K d)) ->
  keeps_heap w K (loans w helper v) v t m ro arrays more next flags arr ->
  forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr.
Proof.
  intros m R H [_ Lock Apart Heap Cache Protect Rules Meta Held Hidden] Prefix Valid Loan Run
    (_ & _ & Locks & _ & Saved & _ & _ & Caches) History Extension Stacks (_ & _ & _ & Shadow & Safe & Space & Private) cfg Eq.
  destruct (Locks Lock Apart) as [Lock' Apart']. constructor; try assumption; try rewrite Eq.
  - exact History.
  - exact (Private (PacketTransfer.physical c) Loan Heap).
  - pose proof (cache_unchanged _ _ _ _ v t Cache Caches) as Old.
    intros n g flag Row a b. destruct (Old _ _ _ Row) as (A & B & Hit).
    split; [exact A|]. split; [exact B|]. intros X Y.
    destruct (Hit X Y) as (Addr & Lower & Keep & Flag & obj & Found & Kind & Life).
    destruct (proj2 (proj2 Extension) _ _ Found (or_introl Keep)) as [At Same]. unfold b. rewrite Same. split; [exact Addr|].
    split; [exact Lower|]. split; [now apply Extension|]. split; [exact Flag|]. exists obj. tauto.
  - exact (Safe (PacketTransfer.physical c) Loan Protect).
  - exact (Shadow (PacketTransfer.physical c) Loan Rules).
  - eapply keep_metadata; eassumption.
  - eapply BufferedHeld.helper with (name:=helper); [exact R|exact H|exact Valid|exact Loan|exact Run|exact Prefix|exact Meta|exact Held|apply (Space (PacketTransfer.physical c) Loan)| |].
    + intros d D. destruct (Hidden d D) as [e F]. exact (proj2 (Stacks d e F)).
    + intros lw tag. now apply old_home.
  - intros d D. destruct (Hidden d D) as [e F]. exists e. exact (proj1 (Stacks d e F)).
Qed.

Theorem call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge lo cut rep c l pc v args xs K ro arrays :
  let s := call_machine c in let m := lc_mem l in let run := run_by mode BufferEntry.owned result ge lo cut rep c in
  BufferedBase.ready w md c -> honest w rt -> compiles_to_amd64 md (output_lines os) -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  reaches mode c pc v -> nth_error (output_lines os) pc = Some (ins0 "call" [plt helper]) ->
  limit s - 1072 <= stack v <= stack s -> stack v mod 16 = 0 ->
  reg64_at v RDI = tls s -> reg64_at v RSI = 8 * Z.of_nat (List.length args) ->
  (List.length args <= 32)%nat -> packet_at c (home_lower w K m ro v) v 0 args xs ->
  retained_on w md c l v (small w K v m xs) ro arrays -> helper_prefix c v -> Runtime.freed_empty (m_regions m) ->
  (forall t (more : tracked) flags arr, let b := reg64_at t RAX in let next := SelectVariadicStep.promoted m xs b in
    (stable w -> forall p n, fst (local_space w) <= p -> SelectLocalSpace.room (p,snd (local_space w)) m n -> SelectLocalSpace.room (p,snd (local_space w)) next n) -> borrowed_storage w (PacketTransfer.physical c) helper v t -> thread_call 0 None v t -> reg64_at t RDX = b ->
    forallb snapshot_word xs = true -> (xs <> [] -> fresh m (SelectVariadicStep.packet_request xs) b) ->
    (xs <> [] -> b + req_extent (SelectVariadicStep.packet_request xs) <= 2^48) ->
    (xs = [] -> b = 0) -> (xs <> [] -> more (new_id m b) /\ flags (new_id m b) = true) ->
    extends (small w K v m xs) m ro more next flags ->
    (forall d e, object_region d (m_regions m) = Some (mkRegion d e Stack Live) -> more d -> small w K v m xs d) ->
    (forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr) ->
    reaches mode c (S pc) t -> exists cfg, lreachable ge lo l cfg /\ run (cut (S pc)) cfg (S pc) t) ->
  run false l pc v.
Proof.
  intros s m run R H Built Sites Reach Line Range Align Thread Size Count Packet State Prefix Empty Next.
  pose proof (history_at _ _ _ _ _ _ _ _ State) as History. pose proof (locks_at _ _ _ _ _ _ _ _ State) as Lock.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  eapply (BufferedHelper.line w md a mode ge lo cut rep c l pc v helper);
    [exact R|exact H|exact Built|exact Sites|exact Reach|exact Line|reflexivity|discriminate| | |exact History|exact Lock|intros Bad; discriminate| |].
  - unfold helper,reporter; simpl; intuition discriminate.
  - split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. unfold helper,site_helpers. simpl. tauto.
  - intros why [->|[_ Large]]; [now left|]. unfold max_allocation_size in Large. lia.
  - intros t Valid Loan Run Storage At.
    destruct (packet_words _ _ _ _ _ _ _ _ Thread Count Packet) as (Len & W & Cells).
    destruct (shadows_at _ _ _ _ _ _ _ _ State) as (_ & _ & _ & Auth & _).
    destruct (packet_cut w _ _ _ _ _ Auth Cells) as [Roots Narrow]. rewrite <- Len in Size.
    set (J := small w K v m xs) in *.
    assert (Space : stable w -> forall p n, fst (local_space w) <= p -> SelectLocalSpace.room (p,snd (local_space w)) m n ->
      SelectLocalSpace.room (p,snd (local_space w)) (SelectVariadicStep.promoted m xs (reg64_at t RAX)) n).
    { intros Stable p n Start Room.
      exact (SelectBankGrow.promote_room w J m ro arrays v t xs _ _ n Stable Start eq_refl Room Empty Size W Narrow Roots History Heap (promote_ok _ _ H _ _ Valid Run)). }
    destruct (promote_packet w J m ro arrays v t xs Size W Narrow Roots History Heap (promote_ok _ _ H _ _ Valid Run))
      as (Call & Pair & Words & Fresh & End & Safe & Hist & array & Kept).
    pose proof (retain w md rt c l v t J ro arrays) as Keep.
    destruct xs as [|x xs].
    + destruct Kept as [Zero Same]. assert (Ext : extends J m ro J m ro) by (split; auto).
      exact (Next t J ro arrays Space Storage Call Pair Words Fresh End (fun _ => Zero) ltac:(contradiction) Ext (fun _ _ _ X => X)
        (Keep _ _ _ _ R H State Prefix Valid Loan Run Storage Hist Ext (fun _ _ F => conj F (fun X => X)) Same) At).
    + set (b := reg64_at t RAX) in *. set (more := grow J (new_id m b)).
      set (flags := fun d => if oid_eqb d (new_id m b) then true else ro d). set (arr := fun d => if oid_eqb d (new_id m b) then array else arrays d).
      assert (Ext : extends J m ro more (SelectVariadicStep.promoted m (x::xs) b) flags).
      { split; [intros; now left|]. split; [intros; assumption|]. intros d obj Found Protected.
        destruct (spared_region _ _ _ _ _ _ (Safe ltac:(discriminate)) Found Protected) as [At' Diff].
        unfold SelectVariadicStep.promoted,flags. rewrite snapshot_values_regions, Diff. auto. }
      refine (Next t more flags arr Space Storage Call Pair Words Fresh End ltac:(discriminate) _ Ext _
        (Keep _ _ _ _ R H State Prefix Valid Loan Run Storage Hist Ext _ Kept) At).
      * intro. split; [now right|unfold flags; now rewrite oid_eqb_refl].
      * intros d e F [Old|Eq]; [exact Old|]. subst d. now rewrite unused_id in F.
      * intros d e F. split.
        -- unfold SelectVariadicStep.promoted. rewrite snapshot_values_regions, (lookup_old _ _ _ _ _ F). reflexivity.
        -- intros [Old|Eq]; [exact Old|]. subst d. now rewrite unused_id in F.
Qed.
