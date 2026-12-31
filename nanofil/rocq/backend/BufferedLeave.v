(** The adapter must recover the public return address and the caller's
    saved registers before it delivers a result. A pointer result also
    needs its [[lower]] word to survive the removal of the private frame. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectRouting PacketBodyCut SelectMapLocal SelectMapOuter SelectMapStack SelectFragment SelectCopy SelectMoves Amd64Flow.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderDelivery ProviderRoot ProviderReturn ColdOrigin
  SelectSnapshotLines SelectCall SelectAuxRow BufferEntry RootInstall RootEntry RootCut RootKind SelectTyped SelectFamilies.
From Backend Require Import SelectInv SelectWindows LocatedTyped LocatedBindings OpenIR Amd64AuditCompiler SelectLiveness SelectTrack RootReturn.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
From Backend Require BufferedReturn BufferedPop BufferedLinks BufferedBase BufferedSegment BufferedOrigin FixedSender.
From Nanofil Require Import Machine.
From Backend Require Import SelectReleaseLocals.

(** The epilogue removes the private [[frame]] from the collector's map.
    The saved bytes then justify the adapter's own restore sequence. *)
Lemma leave_from E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c inner pc resume u rc st locals b j m fuel (K : tracked) ro arr v0 o first :
  let s := call_machine c in let t := call_machine inner in let f := call_function c in let lo := layout_of md in
  let l := at_inst f st locals [] b [] j m fuel in let r := fn_ret f in
  let result := BufferedBase.result E w ge in
  BufferedBase.ready w md c -> BufferedOrigin.fixed_buffer c = true -> returns_outside a c -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  objects_fit (m_regions m) -> Ledger.account w (call_memory c) m ->
  BufferedPop.at_tail a cut c inner resume -> BufferedBase.root c inner ->
  (forall n b, In (n,Some b) locals -> ~ K b) ->
  (forall v, represents_memory w v m -> exists post, invalidate_locals locals m = Some post /\ represents_memory w v post /\ released_locals K m post) ->
  surviving s t -> (forall p, stack t <= p < stack s+8 -> bytes u p = bytes t p) ->
  retained_on w md c l u K ro arr -> lock_state w (bytes u) (tls s) = released ->
  FixedSender.backed c u -> mapped_slots w s K m u -> word_at u (tls t) = limit t ->
  frame rc t u -> frame rc t v0 -> exit_area rc t v0 -> mapped v0 = mapped u -> bytes v0 = bytes u ->
  lfinal ge lo l o -> same_exit (Returned (caller_pc s)) o -> SelectFileExit.packet r o ->
  (forall v, private_change s u v -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX v0 ->
    get_reg S64 RCX v = get_reg S64 RCX v0 -> xmm_bits v = xmm_bits v0 -> exit_registers K ro m (Returned (caller_pc t)) (SelectAdapterExit.staged r v) o /\
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p))) ->
  lreachable ge lo first l ->
  fragment (fun _ => result c) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c false l resume v)
    (rframe_pop rc ++ rsuccess rc Registers) pc first v0.
Proof.
  intros s t f lo l r result Ready Fixed Out Program Path Fit Account Return Root Excl Release Prior Keep Heap Lock Back
    (Pages & Scan & Aux) Limit Frame Loaded Area Map0 Bytes0 Final Exit Packet Words Prefix.
  pose proof Return as (_ & _ & _ & _ & _ & _ & _ & Address & Addr & _).
  pose proof Root as (High & Floor & TLS & Lim & Head & _). fold s t in High,Floor,TLS,Lim,Head,Address.
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Apart & _). fold s in Apart.
  destruct (BufferedBase.callers _ _ _ Ready) as (K0 & Outer).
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
  - intros v Map Bytes Clear D C XM SP BP Link Saved. exists l. split; [exact Prefix|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite Map0 in Map. rewrite Bytes0 in Bytes. fold t in Bytes.
    assert (Change : private_change s u v) by (intros p X;split; [apply Bytes;rewrite TLS;lia|now rewrite Map]).
    pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
    pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Change) as Kept.
    destruct (Words v Change Clear D C XM) as [Regs Pin].
    refine (BufferedReturn.resume E w md a mode ge cut rep c l resume v inner o K ro arr Ready Fixed Out Program Path
      eq_refl Excl Release Final Exit Fit Packet Return Root _ _ Regs Pin Kept _ _ _ _ _ Account).
    + exact (conj (eq_sym Address) (conj SP (conj BP (conj Saved Link)))).
    + intros p X. fold s t in X. rewrite Bytes by lia. apply Keep;lia.
    + exact (proj1 (BufferedLinks.links w md c t v Ready (Z.lt_le_incl _ _ High) TLS Top Prior
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept)) (metadata_at _ _ _ _ _ _ _ _ Kept))).
    + exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
    + unfold FixedSender.backed. now rewrite Map.
    + fold s. rewrite <- TLS,<- Lim,<- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes;lia.
    + refine (unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes). unfold top_link at 1. rewrite <- TLS. exact Link.
Qed.
(** A return outside a call's resume sequence runs in the body's own frame. *)
Lemma transport {rt code} (a : addresses rt code) c inner ge lo result lines pc l u
    (P Q : option target -> lconfig -> machine -> Prop) :
  BufferedBase.root c inner -> fragment (fun _ => result c) a inner ge lo P lines pc l u ->
  (forall dst next v, P dst next v -> Q dst next v) ->
  fragment_with BufferEntry.owned result a c ge lo Q lines pc l u.
Proof.
  intros Root. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run Imp; [now apply Imp|].
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Safe) Run]. split.
  - exists o. split; [exact Decode|]. intros p n need At. destruct (Safe p n need At) as [Own|Other]; [left|now right].
    exact (BufferedSegment.nested c inner [] [] inner u [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
  - intro h. specialize (Run h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|]; [|exact Run|contradiction].
    destruct Run as (l' & Reach & [[-> Rest]|(dst & At & End)]); exists l'; split; try assumption.
    + left. split; [reflexivity|now apply IH].
    + right. exists dst. split; [exact At|now apply Imp].
Qed.
