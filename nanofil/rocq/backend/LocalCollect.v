(** The collector can run while the adapter copies the arguments.
    The caller's saved links still lead to the objects that suspended
    functions need when they resume. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import SelectRouting Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AuditCompiler Amd64AuditInterface Amd64StaticUsesLines Amd64AuditWorld Amd64File Amd64Procedure
  Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Located LocatedAllocation Gimso SelectRep SelectStack
  SelectDriver SelectCall SelectPacket SelectFile SelectRoutes SelectRetained SelectHomes SelectImportLane SelectReturn
  SelectMap SelectLayout SelectWindows SelectInv SelectRuntime SelectPromotion SelectPromotionRoots
  SelectVariadicSave SelectImportFrame SelectSnapshotLayout SelectSnapshotStage SelectSnapshotLines SelectVariadicStep.
From Backend Require SelectCallee SelectFastTarget LocatedReplay SelectResult SelectSuspended SelectGenericSend SelectVariadicRoute
  SelectSnapshotEnter SelectNamedEntry SelectNamedFrame SelectSnapshotLive
  SelectGenericWords SelectSnapshotFrame SelectAdapterFrame SelectSnapshotPredict
  SelectMapActive SelectCollect SelectTrace SelectAuxOrigin SelectReserved SelectAuxRow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require BufferedBase BufferedPins BufferedScan BufferedBuffer FixedSender.

From Backend Require Import SelectFootprint.
Lemma collect w md rt public c l entry u (K : tracked) ro arrays callers first rest xs :
  let links := first::rest in let s := call_machine public in let m := lc_mem l in
  let J := scanned w K u (saved_origin u) m in
  let keep := small w K u m xs in
  validated md -> plain_module md -> no_dropped_reads md -> BufferedBase.setup w md public c -> honest w rt ->
  FixedSender.backed public u -> retained_on w md public l entry K ro arrays -> retained_on w md public l u K ro arrays ->
  helper_prefix public u -> mapped_slots w s K m u -> tls u = tls s -> top_link s u = top_link entry entry ->
  chain md (call_machine c) callers entry entry links -> Forall2 (SelectSuspended.caller md rt entry) callers links ->
  waiting_all w md K m ro entry callers links -> limit s - stack_slack + 8 <= stack entry ->
  (forall p, stack entry <= p < stack (call_machine c)+8 -> bytes u p = bytes entry p) ->
  retained_on w md public l u J ro arrays /\ retained_on w md public l u keep ro arrays /\
  mapped_slots w s J m u /\ waiting_all w md keep m ro entry callers links.
Proof.
  intros links s m J keep Valid Plain Reads Ready Honest Map Old Heap Prefix Slots TLS Head Chain Parents Wait LowE Same.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.preserve _ _ _ Public) as Pres.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & T & Lim & _). fold s in Less,T,Lim.
  destruct (BufferedBase.limits _ _ _ Public) as (_ & Apart & _). fold s in Apart.
  assert (TopU : top u = top_link s u) by (change (top_link u u = top_link s u); unfold top_link; now rewrite TLS).
  assert (NZU : top u <> 0) by (rewrite TopU; exact (proj1 (proj2 Prefix))).
  assert (Seen : forall p cap, roots (registered_frame w) p cap -> word_at u p <> 0 ->
      traced_slot w u (saved_origin u) (word_at u p) \/ aux_target w u (saved_origin u) (word_at u p)).
  { destruct Prefix as (_ & _ & _ & nodes & L). eapply SelectCollect.numbered_trace_by;
      [exact Pres|exact Heap|exact NZU|rewrite TopU; exact L]. }
  assert (Pins : forall i, pins (registered_frame w) i -> traced w K u (saved_origin u) m i).
  { destruct Prefix as (_ & _ & _ & nodes & L). intros i P. destruct (entry_frames _ _ _ Pres) as [B Roots].
    destruct (outside_at _ _ _ _ _ _ _ _ Heap) as [Bytes _ _ Linked Held].
    destruct (Held i P) as [Ki [obj F]]. fold s in L. rewrite <- TopU in L.
    pose proof (Amd64Checks.lower_range _ _ _ _ (SelectFootprint.headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) _ _ Ki F)).
    exact (proj1 (frozen_trace _ _ _ _ _ K m (saved_origin u) _ i Roots (metadata_at _ _ _ _ _ _ _ _ Heap) Linked Bytes
      (surviving_chain _ _ _ _ _ Linked NZU L) (BufferedPins.frozen_at _ _ _ Public i P)) ltac:(lia)). }
  assert (HPins : forall k i, handle_pins (registered_frame w) k i -> marked w K u (saved_origin u) m k i).
  { intros tag i P. destruct Prefix as (_ & _ & _ & nodes & L).
    destruct (entry_frames _ _ _ Pres) as [B Roots].
    destruct (outside_at _ _ _ _ _ _ _ _ Heap) as [Bytes _ _ Links _ _ Held].
    destruct (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) tag i (Held tag i P)) as [[RangeH _] _].
    destruct (proj1 (frozen_source _ _ _ _ _ (saved_origin u) _ i Roots (metadata_at _ _ _ _ _ _ _ _ Heap) Links Bytes
      (surviving_chain _ _ _ _ nodes Links NZU ltac:(rewrite TopU; exact L)) (BufferedScan.frozen_handles _ _ _ Public tag i P)) ltac:(lia)) as [Slot|Array]; [now left|right; now left]. }
  pose proof (proj1 (collecting _ _ _ _ _ _ _ _ _ Heap Seen Pins HPins)) as Traced.
  assert (Reduced : retained_on w md public l u (small w K u m xs) ro arrays).
  { refine (narrow_retained w md public l u K ro arrays (saved_origin u) (visible w K u m xs) (SelectRuntime.promoted w K u m xs) _
      (fun _ T => or_introl T) (fun _ _ T => or_introl T) Heap Seen Pins HPins).
    split.
    { intros owner obj location tag i SeenBy Ki Found Pos Cap.
      assert (Life : r_life obj = Memory.Live).
      { destruct (r_life obj) eqn:Life; [reflexivity|].
        pose proof (Amd64Checks.freed_end _ _ _ _ (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) _ _ Ki Found) Life).
        unfold Amd64Published.pointer_position in Pos. lia. }
      destruct SeenBy as [Trace|Carry]; [left; right; right|right; right]; exists owner,obj,location; auto 8. }
    intros owner obj location dest targetObj [Trace|Carry] Ki Found Pos Cap Target Life;
      [left; eapply through_shadow|right; eapply packet_edge]; eassumption. }
  pose proof (chain_above _ _ _ _ _ _ u Chain Same) as Here.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ u Chain Parents Same) as Now.
  assert (OriginU : saved_origin u = word_at u (top u+8)) by (unfold saved_origin; now rewrite (proj2 (Z.eqb_neq _ _) NZU)).
  assert (TopE : top u = top_link entry entry) by congruence.
  assert (ScanU : mapped_slots w s J m u).
  { destruct Slots as (Outer & Words & Rows & Cover).
    pose proof (proj1 (BufferedScan.suspended_shape w md rt c public callers entry u links (stack entry+8) Valid Ready (linked_origins _ _ Honest) Map
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Outer (metadata_at _ _ _ _ _ _ _ _ Heap) Here Now ltac:(fold s; lia) ltac:(fold s; unfold thread_reserve; lia))) as Shape.
    rewrite <- TopE in Shape.
    rewrite <- TopU in Words,Rows,Cover. unfold mapped_slots,J. rewrite <- TopU,OriginU.
    split; [exact Outer|]. split; [exact (proj2 (scan_small _ _ _ _ _ _ _ (conj Shape Words)))|].
    split; [|exact Cover]. eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact Shape|exact Rows].
    unfold stack. pose proof (get_reg_range S64 RSP s). lia. }
  pose proof (metadata_at _ _ _ _ _ _ _ _ Old) as OldMeta.
  assert (MetaU : metadata_kept w entry u).
  { intros z Z. destruct (OldMeta z Z), (metadata_at _ _ _ _ _ _ _ _ Heap z Z). split; congruence. }
  assert (SeenLinks : forall p, In p links -> linked_frame u (saved_origin u) p (word_at u (p+8))).
  { pose proof (chain_links _ _ _ _ _ _ Here) as L. rewrite <- TopE in L. unfold links in L |- *.
    destruct L as [Eq [Nonzero Tail]]. rewrite <- Eq in Tail |- *. intros q [<-|I].
    - rewrite <- OriginU. now constructor.
    - eapply SelectTrace.older; [exact (current _ _ _ NZU)|exact Tail|exact I]. }
  pose proof (waiting_change _ _ _ _ _ _ _ _ _ _ u m Chain Wait eq_refl (same_rows _ _) MetaU
    ltac:(intros; apply Same; lia)) as Original.
  set (PacketKeep := small w K u m xs).
  assert (WaitU : waiting_all w md PacketKeep m ro u callers links).
  { refine (SelectCollect.waiting_locals_by w md rt public c l u (saved_origin u) K ro arrays callers entry links PacketKeep
      Valid Pres Honest Heap Here Now Original _ _ _ _ (fun _ X => proj1 X)).
    - refine (SelectCollect.waiting_slots_by w md rt public l u (saved_origin u) K ro arrays callers links Pres Honest Heap
        (waiting_all_temps _ _ _ _ _ _ _ _ Original) _).
      exact (SelectTrace.suspended_word_by _ _ c _ _ _ _ (saved_origin u) Valid Plain Reads (fun p => BufferedBuffer.word _ _ _ _ Ready _ p (BufferedPins.backing _ _ _ _ Ready _ Map)) Here Now ltac:(lia) SeenLinks).
    - intros p InLinks. split; [now apply SeenLinks|].
      destruct Slots as (_ & _ & Rows). rewrite <- TopU in Rows. rewrite OriginU in SeenLinks.
      apply (proj1 (SelectAuxRow.mapped_rows _ _ _ _ _ _ _) Rows). now apply SeenLinks.
    - intros id0 [D Trace]. split; [exact D|now left].
    - intros tag i [D Trace]. split; [exact D|now left]. }
  assert (WaitJ : waiting_all w md PacketKeep m ro entry callers links).
  { eapply waiting_change; [exact Here|exact WaitU|reflexivity|apply same_rows| |intros; symmetry; apply Same; lia].
    intros z Z. destruct (MetaU z Z). split; congruence. }
  exact (conj Traced (conj Reduced (conj ScanU WaitJ))).
Qed.
