(** The processor removes the private [[frame]] before the variadic
    adapter can read the return registers. The public packet still
    owns the saved words and the caller's stack map at that point. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectRouting PacketBodyCut SelectMapLocal SelectMapOuter SelectMapStack SelectFragment SelectCopy SelectMoves Amd64Flow
  SelectInv SelectWindows SelectLiveness SelectMapKeep.
From Backend Require SelectFileExit PacketRoot Ledger ProviderRoot SelectSnapshotLines SelectCall SelectAuxRow BufferEntry
  RootInstall MissEntry ConvertedDelivery RemoteReplay RemoteResume.
From Backend Require JointPolicy JointInvariant BufferedOrigin DirectManifest NextChoice ImageViews SelectCrossEdge LinkedIR.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The image driver starts at the same public packet frame, even when
    the adapter has already promoted the snapshot before the first cut. *)
Lemma joint_path {count : nat} extra (raw : Fin.t count -> SelectCrossEdge.file) V providers i c ys l :
  let owner := DirectManifest.owner providers in let files := NextChoice.image raw owner V in
  let E := LinkedIR.E_link_roots extra (NextChoice.links files owner) in
  RemoteReplay.replay E (SelectCrossEdge.program (files i)) (SelectCrossEdge.env (files i)) c ys l ->
  JointPolicy.path (private:=extra) raw V providers i (BufferedOrigin.packet ys (call_arguments c))
    (JointInvariant.initial raw V providers i c) l.
Proof.
  intros owner files E Replay.
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & Neg & Frame & Load & Run).
  eexists. split; [|exact Run]. exists fr,st,fuel. exact (conj Neg (conj Frame (conj Load eq_refl))).
Qed.

(** The caller's own links remain visible after the private epilogue.
    Every link in the current chain already belonged to that caller. *)
Lemma public_links w K s m v : caller_roots w K s m -> surviving s v -> metadata_kept w s v ->
  callers_linked w s s v.
Proof.
  intros (_ & Outer & _) Now Meta p o Link.
  pose proof (RootInstall.reverse _ _ Now _ _ Link) as Old.
  destruct (Outer _ _ Old) as (_ & _ & _ & _ & Listed & Above & [[Away _] _] & _).
  pose proof (proj1 (counts_kept _ _ _ _ Meta Listed)) as Eq.
  split; [exact Above|]. split; [lia|]. split; [now rewrite Eq|]. split; [now right|].
  rewrite (proj1 (Now _ _ Old)). intro NZ. right.
  destruct (Outer _ _ (parent _ _ _ _ _ Old NZ)) as (_ & _ & _ & _ & _ & Bound & _). exact Bound.
Qed.

(** The local prefix carries the packet replay to the return instruction.
    Once the private frame is gone, the adapter can use the same outcome
    and allocation ledger to finish the public call. *)
Theorem leave_from E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c inner pc resume u rc st b j m fuel K ro arr v0 o first
    before flags site ys words ctx :
  let s := call_machine c in let t := call_machine inner in let f := call_function c in let lo := layout_of md in
  let l := at_inst f st [] [] b [] j m fuel in let r := fn_ret f in
  let result := ConvertedDelivery.returned E w ge site in
  MissEntry.entry w md c before flags site ys words ctx -> returns_outside a c -> program_ok md ge ->
  RemoteReplay.replay E md ge c ys first -> Ledger.account w (call_memory c) m ->
  resume_at a c t resume -> borrowed c inner -> line_at a (address_of a resume) = Some resume ->
  (forall res, Abi.adapter_return r = Some res -> forall j,
    (resume <= j < resume + List.length (SelectSnapshotLines.finish (call_label c) res (PacketRoot.drop f)))%nat -> cut j = false) ->
  (forall p, stack t <= p < stack s+8 -> bytes u p = bytes t p) ->
  retained_on w md c l u K ro arr -> lock_state w (bytes u) (tls s) = released ->
  PacketRoot.backed c u -> mapped_slots w s K m u -> word_at u (tls t) = limit t ->
  frame rc t u -> frame rc t v0 -> exit_area rc t v0 -> mapped v0 = mapped u -> bytes v0 = bytes u ->
  lfinal ge lo l o -> same_exit (Returned (caller_pc s)) o -> SelectFileExit.packet r o ->
  (forall v, private_change s u v -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX v0 ->
    get_reg S64 RCX v = get_reg S64 RCX v0 -> exit_registers K ro m (Returned (caller_pc t)) v o /\
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p))) ->
  local_path ge lo [] first l ->
  fragment (fun _ => result c) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c false l resume v)
    (rframe_pop rc ++ rsuccess rc Registers) pc first v0.
Proof.
  intros s t f lo l r result Ready Out Program Replay Account Return Loan Addr Tail Keep Heap Lock Back
    (Pages & Scan & Aux) Limit Frame Loaded Area Map0 Bytes0 Final Exit Packet Words Prefix.
  pose proof Ready as ((Member & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (_ & Apart & _) & _ & Outer & _).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Replay Prefix) as Last.
  pose proof (RemoteReplay.path _ _ _ _ _ _ Last) as Path.
  pose proof Return as (Adapter & Private & Address & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj Adapter (conj Private Loan)).
  destruct Private as (_ & _ & _ & Floor & TLS & Lim & Head & _).
  fold s t in Floor,TLS,Lim.
  pose proof (ProviderRoot.below _ _ Root) as High. fold t s in High.
  change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Apart.
  assert (Top : top_link t t = top s) by (unfold top_link at 1;rewrite TLS;exact Head).
  assert (NZ : rc_framed rc = true -> frame_link rc t <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  assert (Slots : return_map w K m s t u).
  { split; [exact Pages|]. split; [exact TLS|]. split; [split|].
    - rewrite Top,TLS. apply (lower_floor _ _ _ (stack s+8)); [lia|].
      exact (proj1 (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Outer)))
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Pages (metadata_at _ _ _ _ _ _ _ _ Heap))).
    - exact (proj2 (proj1 (frame_words w K m s t u u rc TLS Frame eq_refl NZ) Scan)).
    - exact (proj2 (proj1 (SelectAuxRow.frame_arrays w K m s t u u rc TLS Frame eq_refl NZ) Aux)). }
  eapply SelectCall.numeric_exit with (resume:=resume); [exact Loaded|exact Area| |].
  - change (line_at a (caller_pc t) = Some resume). now rewrite Address.
  - intros v Map Bytes Clear D C _ SP BP Link Saved. exists l. split; [exact (local_run _ _ _ _ _ Prefix)|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite Map0 in Map. rewrite Bytes0 in Bytes. fold t in Bytes.
    assert (Change : private_change s u v) by (intros p X;split; [apply Bytes;rewrite TLS;lia|now rewrite Map]).
    pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Change) as Kept.
    destruct (Words v Change Clear D C) as [Regs Pin].
    refine (RemoteResume.resume E w md a mode ge cut rep c l resume v inner o K ro arr before flags site ys words ctx Ready Out Program Path
      eq_refl eq_refl Final Exit (proj1 Last) Packet Return Loan _ _ Regs Pin Kept _ _ _ _ _ Account Tail).
    + exact (conj (eq_sym Address) (conj SP (conj BP (conj Saved Link)))).
    + intros p X. fold s t in X. rewrite Bytes by lia. apply Keep;lia.
    + exact (public_links _ _ _ _ _ Outer (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept))
        (metadata_at _ _ _ _ _ _ _ _ Kept)).
    + exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
    + unfold PacketRoot.backed. now rewrite Map.
    + fold s. rewrite <- TLS,<- Lim,<- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes;lia.
    + refine (unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes). unfold top_link at 1. rewrite <- TLS. exact Link.
Qed.
