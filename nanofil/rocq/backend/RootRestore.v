(** The callee and the caller must agree on which return took place.
    The callee supplies one memory after releasing its local objects.
    We use that memory both to recover the saved [[root]] words and
    to advance the caller's IR. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportRoots SelectThunkExit
  SelectImportFrame SelectImport SelectImportEntry SelectImportResume SelectImportResult SelectReservation SelectRelease SelectImportPacket SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectRebind SelectMapChain SelectMapOuter SelectMapLocal SelectStubRoots SelectAuxDelivery.
From Backend Require SelectLocalState SelectLocalPrefix SelectLibraryRoom SelectLibraryLocals InitialCaps SelectBank.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootSaved RootScan RootCarry RootKind PacketRoot ImageOrigin ProviderRoot RootTrace ColdOrigin SelectIndirectExit.
Lemma adapter_older_holds w md c inner cs ls link v K ro arrays m' K' ro' arrays' (loan : Z -> Prop) :
  let s := call_machine c in let t := call_machine inner in
  let D := SelectStubRoots.snapshot md cs (link::ls) c inner (SelectRuntime.registered_frame w) loan K in
  PacketRoot.Generic.ready w md c -> stack t <= stack s -> SelectRuntime.metadata_kept w s t ->
  holds (SelectRuntime.registered_frame w) w c (call_memory inner) t K ro arrays ->
  linked_prefix t (SelectRuntime.top s) (SelectRuntime.top t) (link::ls) ->
  holds D (SelectRuntime.rebind w D) inner m' v K' ro' arrays' ->
  holds (SelectRuntime.registered_frame w) w c m' v K' ro' arrays'.
Proof.
  intros s t D Ready Low Meta [Old _ _ Links Held _ Handles] [Eq [NZ Tail]] [Bytes Slots Space Survive Returned Rows ReturnedH].
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & k & flags & _ & _ & _ & _ & _ & _ & _ & Roots & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Pins & HPins & _)).
  assert (Lift : forall i, SelectRuntime.frozen (SelectRuntime.private (SelectRuntime.registered_frame w)) s (Values.addr i) ->
    SelectRuntime.frozen (SelectRuntime.private D) t (Values.addr i)).
  { intros i Word. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (proj2 (frozen_source _ _ _ _ _ (SelectRuntime.saved_origin t) _ i Roots Meta Links Old
      (surviving_chain _ _ _ _ _ Links NZ Tail) Word) eq_refl) as (p & o & L & j & Item).
    exists p,o. split; [exact L|]. exists j. destruct Item as [(I & Span & Read)|A]; [left|now right].
    split; [exact I|]. split; [intros x X; left; now apply Span|exact Read]. }
  constructor.
  - intros x X. destruct (Old x X) as [A B], (Bytes x (or_introl X)) as [C E].
    exact (conj (eq_trans C A) (eq_trans E B)).
  - intros p cap Root. exact (Slots p cap (or_introl Root)).
  - intros x X. exact (Space x (or_introl X)).
  - intros p o Frame. change (SelectRuntime.top t = link) in Eq. subst link.
    pose proof (surviving_chain _ _ _ (SelectRuntime.saved_origin t) _ Links NZ Tail p o Frame) as Seen.
    destruct (Survive _ _ Seen) as (A & B & After), (Links _ _ Frame) as (C & E & Before).
    split; [exact (eq_trans A C)|]. split; [exact (eq_trans B E)|]. intros q Q.
    destruct (proj2 (proj1 (proj1 (proj1 (SelectMap.import_map _ _ _ _) Roots))) _ _ Frame) as (_ & _ & _ & _ & _ & _ & List & _).
    destruct (Before q Q) as [W M], (After q (surviving_storage w s t p o q (stack t+8) Links Meta Frame List ltac:(lia) Q)) as [W' M'].
    exact (conj (eq_trans W' W) (eq_trans M' M)).
  - intros i Pin. apply Returned. split; [exact (Lift i (proj1 (Pins i Pin)))|exact (Held i Pin)].
  - intros b B. exact (Rows b (or_introl B)).
  - intros h i Pin. apply ReturnedH. split; [exact (Lift i (proj1 (HPins h i Pin)))|exact (Handles h i Pin)].
Qed.

(** Both entries return directly to the instruction after the call.
    The caller recovers the same frame and the same protected slots
    before it reads either the result registers or the thread buffer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectProjection SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectImportRoots
  SelectImport SelectImportEntry SelectImportFrame SelectImportExit SelectStubRoots SelectIndirectLink.
From Backend Require SelectMapChain SelectMapOuter SelectRebind SelectAuxDelivery SelectRelease.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootSaved RootCarry RootKind ImageOrigin ProviderRoot PacketRoot ColdOrigin SelectIndirectExit.
From Backend Require Import SelectIndirectExit.
Lemma survive_links w c s v : SelectRuntime.metadata_kept w s v -> surviving s v ->
  callers_linked w (call_machine c) s s ->
  callers_linked w (call_machine c) s v.
Proof.
  intros Metadata Survive Old. unfold callers_linked in *. set (head := top_link s s) in *.
  assert (Word : forall p o, SelectRuntime.frame_chain s head (SelectRuntime.word_at s (head+8)) p o ->
    SelectRuntime.word_at v p = SelectRuntime.word_at s p /\ SelectRuntime.word_at v (p+8) = SelectRuntime.word_at s (p+8)).
  { intros p o C. destruct (Survive p o) as [A [B _]]; [|auto].
    unfold linked_frame,saved_origin. change (top s) with head. rewrite (proj2 (Z.eqb_neq head 0) ltac:(induction C; assumption)). exact C. }
  assert (Lift : forall p o, SelectRuntime.frame_chain v head (SelectRuntime.word_at v (head+8)) p o ->
    SelectRuntime.frame_chain s head (SelectRuntime.word_at s (head+8)) p o).
  { intros p o C. induction C as [Nonzero|p o C IH Nonzero].
    - pose proof (SelectRuntime.current s head (SelectRuntime.word_at s (head+8)) Nonzero) as First.
      rewrite (proj2 (Word _ _ First)). exact First.
    - rewrite (proj1 (Word _ _ IH)) in Nonzero.
      pose proof (SelectRuntime.parent _ _ _ _ _ IH Nonzero) as Next.
      rewrite (proj1 (Word _ _ IH)),(proj2 (Word _ _ Next)). exact Next. }
  intros p o C. destruct (Old _ _ (Lift _ _ C)) as (Above & Sep & Listed & Node). split; [exact Above|]. split; [exact Sep|]. split; [|rewrite (proj1 (Word _ _ (Lift _ _ C))); exact Node].
  replace (SelectRuntime.word_at v o) with (SelectRuntime.word_at s o); [exact Listed|].
  symmetry. apply read_at_agree. intros i I. cbn in I.
  assert (Meta : SelectRuntime.metadata w (o+i)) by (right; left; exists o,(SelectRuntime.word_at s o); split; [exact Listed|left; lia]).
  exact (proj1 (Metadata _ Meta)).
Qed.
Theorem restore_scoped w md os {rt} (a : addresses rt (output_lines os)) c root l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v (fast : bool) :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := Context base (ImageOrigin.lent c) k links (local_projection md cs links (lc_mem l) base entry) K ro arrays (args_of (callee b)) in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs links c inner (registered_frame w) loan K in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  RootSaved.setup w md c root -> callers_linked w (call_machine root) entry entry -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  active_frame w md os a root parent l before -> PacketRoot.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + pop = stack before ->
  chain md (call_machine root) cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ loan x) ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ metadata_kept w (call_machine c) before) ->
  local_objects f = [] ->
  SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m ->
  valid_context w F inner -> returned_at F (rebind w D) inner k v site o m fast ->
  (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)) ->
  (forall x, stack (call_machine root) <= x < stack base+8 -> bytes v x = bytes entry x) /\
  (forall h, active_frame w md os a root parent fresh (SelectRelease.released pop h v)) /\
  PacketRoot.backed c v /\ chain md (call_machine root) (lc_callers l) parent v ls /\
  exists K' ro' arrays', waiting_all w md K' m ro' v (lc_callers l) ls /\ typed (projection md cs links base entry) w K' m ro' v /\
    (forall st, SelectLocalState.live w md c (SelectImportResult.resume_at l site m st) v /\
      local_roots w md c (SelectImportResult.resume_at l site m st) v K' ro') /\
    retained_world w md c m v K' ro' arrays' /\ SelectMap.mapped_slots w base K' m v /\
    lock_state w (bytes v) (tls base) = released /\ SelectRuntime.preserves w (lc_mem l) m /\
    if fast then words_on w K' m ro' inner k v o else exists body, buffer_result w K' m ro' inner v (site_result site) body o.
Proof.
  intros base lf f inner links cs F pop loan D fresh Start PrivateLinks Plan Ctx Framed State Map Saved SP Chain Prior Away (Prev & Waiting & Images) Empty Local Context Return Stacks.
  pose proof (RootSaved.ready _ _ _ _ Start) as Ready.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Start)) as Less. fold base in Less.
  destruct (RootSaved.root _ _ _ _ Start) as (Adapter & (_ & _ & _ & _ & Tls0 & Lim0 & Top0 & _) & _). fold base in Tls0,Lim0,Top0.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan & ctx & k0 & flags & _ & _ & _ & _ & _ & _ & _ & Roots & _).
  pose proof (proj1 (proj1 (proj1 (SelectMap.import_map _ _ _ _) Roots))) as Shape0.
  destruct Return as (K' & ro' & arrays' & (_ & Stack & BP & Regs & Top) & Child & Words & Heap & Lock & Back & Limit & [[Shape Slots] More] & Held & Reserve).
  change (call_machine inner) with entry in Stack,BP,Regs,Top.
  change (outer F) with base in Limit,Shape,Slots. change (call_machine inner) with entry in Child.
  change (forall x, ImageOrigin.lent c x -> mapped v x = mapped base x) in Back. unfold ImageOrigin.lent in Back. rewrite Adapter in Back.
  pose proof Saved as (Tail & _ & Bound & _ & _ & Thread & Head & Base & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Eq & TLS).
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. unfold links in Prefix.
  rewrite Tls0 in TLS. assert (Hi : stack entry <= stack base) by lia.
  replace (top_link (call_machine root) (call_machine root)) with (top base) in Prefix by (unfold top_link; rewrite Tls0; now symmetry).
  pose proof (proj1 (proj2 Prefix)) as NZ.
  pose proof (adapter_older_holds w md c inner cs ls (frame_link rc parent) v K _ _ _ _ _ _
    loan Ready Hi (metadata_at _ _ _ _ _ _ _ _ Prior) (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive _ Hidden].
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base entry K (lc_mem l) v K' m _ TLS Hi Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base entry v (frame_link rc parent) ls Shape0
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Prior)) Prefix Survive _
      (metadata_intact _ _ _ _ _ _ _ Heap) Shape).
    unfold top_link in Top |- *. rewrite TLS in Top at 1. exact Top. }
  assert (Bytes : forall x, stack before <= x < stack base+8 -> bytes v x = bytes entry x).
  { intros x X. apply Private. right. split; [change (stack entry+8 <= x < stack base+8); lia|now apply Away]. }
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (suspended_floor _ _ _ Frame (proj1 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Floor.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Tail)) as Bound0. split; [intros;apply Bytes;lia|].
  split.
  { intro h. set (t := SelectRelease.released pop h v).
    assert (B : bytes t = bytes v) by apply SelectRelease.released_bytes.
    assert (M : mapped t = mapped v) by apply SelectRelease.released_map.
    assert (New : callers_linked w (call_machine root) entry t).
    { eapply keep_nodes_metadata with (u:=v) (c:=root); [intros x X;now rewrite B,M| |intros;now rewrite B].
      refine (survive_links w root entry v _ Survive PrivateLinks). intros x X.
      destruct (metadata_at _ _ _ _ _ _ _ _ Prior x X) as [P Q], (metadata_intact _ _ _ _ _ _ _ Heap x X) as [R S].
      change (bytes v x = bytes base x) in R. change (mapped v x = mapped base x) in S. exact (conj (eq_trans R (eq_sym P)) (eq_trans S (eq_sym Q))). }
    replace fresh with (mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l))
      by (unfold fresh,t,SelectRelease.released; destruct (pop >? 0); reflexivity).
    refine (restored_frame w md os a root l parent before ls pl rc entry entry t State (RootSaved.backing _ _ _ _ Start _ Map) (RootSaved.backing _ _ _ _ Start t ltac:(unfold PacketRoot.backed; now rewrite M))
      Plan Ctx Framed NZ Saved ltac:(intros; rewrite B; apply Bytes;lia) _ _ _ _ New Thread Head ltac:(rewrite Tls0,Lim0;unfold word_at; now rewrite B)).
    - unfold t. now rewrite SelectRelease.released_reg by easy.
    - unfold top_link. now rewrite B.
    - intros r Hr. unfold t. rewrite SelectRelease.released_reg by (destruct r; discriminate). now apply Regs.
    - unfold t. rewrite (SelectRelease.released_floor pop h v entry (stack before) ltac:(lia) Stack SP (get_reg_range S64 RSP before)).
      rewrite SelectRelease.released_reg,BP,Base by easy.
      destruct Frame as (BP0 & At & _). now rewrite At,BP0. }
  split; [exact Back|].
  split; [eapply chain_above; [exact Tail|intros; apply Bytes; lia]|].
  exists K',ro',arrays'. split.
  { refine (SelectLibraryLocals.restore_older_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ entry _
      (SelectImportResult.resume_frame_at site lf (lf_store lf),mkPending (site_result site) None) (frame_link rc parent) Prev Waiting _ _ _ _ Local).
    - intros x X. destruct (Images x X) as [A0 C], (metadata_intact _ _ _ _ _ _ _ Heap x X) as [E G].
      exact (conj (eq_trans E (eq_sym A0)) (eq_trans G (eq_sym C))).
    - intros x X. fold base in X. rewrite Bytes by lia. apply (proj1 (proj2 (proj2 (proj2 Saved)))). lia.
    - intros x cap Slot. exact (Typed x cap (or_intror Slot)).
    - intros d H. exact (Hidden d (or_intror H)). }
  split; [intros x cap Slot; exact (Typed x cap (or_intror (or_introl Slot)))|].
  split.
  { intro st. split; [intros Bad; now elim (Bad Empty)|now apply empty_locals]. }
  split; [|exact (conj Scan (conj Lock (conj Reserve Words)))].
  exists (mkLConfig lf (lc_callers l) m (lc_fuel l)). split; [reflexivity|].
  destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
  constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old|].
  - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
  - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
  - intros d B. destruct (hidden_at _ _ _ _ _ _ _ _ Prior d B) as [e F0]. exists e. now apply Stacks.
Qed.
