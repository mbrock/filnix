(** Both entries return directly to the instruction after the call.
    The caller recovers the same frame and the same protected slots
    before it reads either the result registers or the thread buffer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectProjection SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectImportRoots
  SelectImport SelectImportEntry SelectImportFrame SelectImportExit SelectStubRoots SelectIndirectLink.
From Backend Require SelectMapChain SelectMapOuter SelectRebind SelectAuxDelivery SelectRelease.
Import ListNotations.
Local Open Scope Z_scope.

(** An IR primitive has no callee frame to invalidate. It must still
    restore the caller and return its result on the chosen channel. *)
Definition returned_at F w inner k v site o m (fast : bool) :=
  let base := outer F in
  exists K ro arrays, restored inner k v /\ callers_linked w base (call_machine inner) v /\
    (if fast then words_on w K m ro inner k v o else exists body, buffer_result w K m ro inner v (site_result site) body o) /\
    retained w base m v K ro arrays /\ lock_state w (bytes v) (tls base) = released /\
    (forall x, loan F x -> mapped v x = mapped base x) /\ word_at v (tls base) = limit base /\
    returned_slots w F inner v K m /\
    holds (registered_frame w) w inner m v K ro arrays /\ SelectRuntime.preserves w (call_memory inner) m.

Lemma ordinary_return F w ge inner k v site o m (fast : bool) :
  (if fast then delivered_with F w ge inner k v o m else delivered_generic F w ge inner k v site o m) ->
  returned_at F w inner k v site o m fast.
Proof.
  intro Delivered. destruct fast.
  - destruct Delivered as (fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
    now exists K,ro,arrays.
  - destruct Delivered as (ys & conv & fr & fuel & ir & body & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest & Child & Words & Tail).
    exists K,ro,arrays. split; [exact Rest|]. split; [exact Child|]. split; [now exists body|exact Tail].
Qed.

(** A compiled callee may have its own stack objects. The caller
    recovers its frame from the rows it saved before the call. *)
Theorem restore_with_room w md os {rt} (a : addresses rt (output_lines os)) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v (fast : bool) :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs links c inner (registered_frame w) loan K in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + pop = stack before ->
  chain md base cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ loan x) ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  invocation_at l site -> SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLibraryLocals.scoped cs (lc_mem l) m) ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
    SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (local_space w)) m n) ->
  SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m ->
  valid_context w F inner -> returned_at F (rebind w D) inner k v site o m fast ->
  (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)) ->
  (forall h, active_frame w md os a c parent fresh (SelectRelease.released pop h v)) /\
  backed c v /\ chain md base (lc_callers l) parent v ls /\
  exists K' ro' arrays', waiting_all w md K' m ro' v (lc_callers l) ls /\ typed (projection md cs links base entry) w K' m ro' v /\
    (forall st, SelectLocalState.live w md c (SelectImportResult.resume_at l site m st) v /\
      local_roots w md c (SelectImportResult.resume_at l site m st) v K' ro') /\
    retained_world w md c m v K' ro' arrays' /\ SelectMap.mapped_slots w base K' m v /\
    lock_state w (bytes v) (tls base) = released /\ SelectRuntime.preserves w (lc_mem l) m /\
    if fast then words_on w K' m ro' inner k v o else exists body, buffer_result w K' m ro' inner v (site_result site) body o.
Proof.
  intros base lf f inner links cs F pop loan D fresh Ready Plan Ctx Framed State Map Saved SP Chain Prior Away (Prev & Waiting & Images) Site Locals Keep Room Local Context Return Stacks.
  destruct Return as (K' & ro' & arrays' & (_ & Stack & BP & Regs & Top) & Child & Words & Heap & Lock & Back & Limit & [[Shape Slots] More] & Held & Reserve).
  change (call_machine inner) with entry in Stack,BP,Regs,Top.
  change (outer F) with base in Limit,Shape,Slots. change (call_machine inner) with entry in Child.
  pose proof Saved as (Tail & _ & Bound & _ & _ & Thread & Head & Base & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Eq & TLS).
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. unfold links in Prefix.
  pose proof (proj1 (proj2 Prefix)) as NZ.
  pose proof (older_holds w md c inner cs ls (frame_link rc parent) v K _ _ _ _ _ _
    loan Ready High (metadata_at _ _ _ _ _ _ _ _ Prior) (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive _ Hidden].
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base entry K (lc_mem l) v K' m _ TLS High Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base entry v (frame_link rc parent) ls (SelectMapChain.initial_shape _ _ _ Ready)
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
  split.
  { intro h. set (t := SelectRelease.released pop h v).
    assert (B : bytes t = bytes v) by apply SelectRelease.released_bytes.
    assert (M : mapped t = mapped v) by apply SelectRelease.released_map.
    assert (New : callers_linked w base entry t).
    { eapply keep_links; [exact Ready|exact Child|intros x _; now rewrite B,M|intros; now rewrite B]. }
    replace fresh with (mkLConfig (with_store lf (refresh (lf_store lf) t)) (lc_callers l) (lc_mem l) (lc_fuel l))
      by (unfold fresh,t,SelectRelease.released; destruct (pop >? 0); reflexivity).
    refine (restored_frame w md os a c l parent before ls pl rc entry entry t State Map ltac:(unfold backed; now rewrite M)
      Plan Ctx Framed NZ Saved ltac:(intros; rewrite B; now apply Bytes) _ _ _ _ New Thread Head ltac:(unfold word_at; now rewrite B)).
    - unfold t. now rewrite SelectRelease.released_reg by easy.
    - unfold top_link. now rewrite B.
    - intros r Hr. unfold t. rewrite SelectRelease.released_reg by (destruct r; discriminate). now apply Regs.
    - unfold t. rewrite (SelectRelease.released_floor pop h v entry (stack before) ltac:(lia) Stack SP (get_reg_range S64 RSP before)).
      rewrite SelectRelease.released_reg,BP,Base by easy.
      destruct Frame as (BP0 & At & _). now rewrite At,BP0. }
  split; [exact Back|].
  split; [eapply chain_above; [exact Tail|intros; apply Bytes; lia]|].
  exists (K' : tracked),ro',arrays'. split.
  { refine (SelectLibraryLocals.restore_older_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ entry _
      (SelectImportResult.resume_frame_at site lf (lf_store lf),mkPending (site_result site) None) (frame_link rc parent) Prev Waiting _ _ _ _ Local).
    - intros x X. destruct (Images x X) as [A0 C], (metadata_intact _ _ _ _ _ _ _ Heap x X) as [E G].
      exact (conj (eq_trans E (eq_sym A0)) (eq_trans G (eq_sym C))).
    - intros x X. fold base in X. rewrite Bytes by lia. apply (proj1 (proj2 (proj2 (proj2 Saved)))). lia.
    - intros x cap Slot. exact (Typed x cap (or_intror Slot)).
    - intros d H. exact (Hidden d (or_intror H)). }
  split; [intros x cap Slot; exact (Typed x cap (or_intror (or_introl Slot)))|].
  split.
  { intro st. refine (SelectLibraryLocals.restore_locals_scoped w md os rt a c l site parent before v m st pl rc ls entry K' ro'
      State Site Locals Plan Ctx _ _ _ _ _ _).
    - rewrite BP,Base. exact (proj1 Frame).
    - destruct Frame as (_ & At & _). intros d [Range] _ _. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
      pose proof (proj1 (chain_bounds _ _ _ _ _ _ Prev)) as Upper. fold base in Upper.
      unfold at_slot in *. unfold base in *. rewrite Bytes by lia. apply (proj1 (proj2 (proj2 (proj2 Saved)))). lia.
    - exact Keep.
    - exact Room.
    - intros x cap Slot. exact (Typed x cap (or_intror Slot)).
    - intros d H. exact (Hidden d (or_intror H)). }
  split; [|exact (conj Scan (conj Lock (conj Reserve Words)))].
  exists (mkLConfig lf (lc_callers l) m (lc_fuel l)). split; [reflexivity|].
  destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
  constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old|].
  - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
  - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
  - intros d B. destruct (hidden_at _ _ _ _ _ _ _ _ Prior d B) as [e F0]. exists e. now apply Stacks.
Qed.

(** If the caller has finished declaring its local objects, it only
    needs the callee to preserve the rows it saved. *)
Theorem restore_scoped w md os {rt} (a : addresses rt (output_lines os)) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v (fast : bool) :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs links c inner (registered_frame w) loan K in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + pop = stack before ->
  chain md base cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ loan x) ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  invocation_at l site -> SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) = [] /\ SelectLibraryLocals.scoped cs (lc_mem l) m) ->
  SelectLibraryLocals.scoped (lc_callers l) (lc_mem l) m ->
  valid_context w F inner -> returned_at F (rebind w D) inner k v site o m fast ->
  (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)) ->
  (forall h, active_frame w md os a c parent fresh (SelectRelease.released pop h v)) /\
  backed c v /\ chain md base (lc_callers l) parent v ls /\
  exists K' ro' arrays', waiting_all w md K' m ro' v (lc_callers l) ls /\ typed (projection md cs links base entry) w K' m ro' v /\
    (forall st, SelectLocalState.live w md c (SelectImportResult.resume_at l site m st) v /\
      local_roots w md c (SelectImportResult.resume_at l site m st) v K' ro') /\
    retained_world w md c m v K' ro' arrays' /\ SelectMap.mapped_slots w base K' m v /\
    lock_state w (bytes v) (tls base) = released /\ SelectRuntime.preserves w (lc_mem l) m /\
    if fast then words_on w K' m ro' inner k v o else exists body, buffer_result w K' m ro' inner v (site_result site) body o.
Proof.
  intros base lf f inner links cs F pop loan D fresh Ready Plan Ctx Framed State Map Saved SP Chain Prior Away Frames Site Locals Keep.
  exact (restore_with_room w md os a c l site b xs o m parent before pl rc ls K ro arrays k entry symbol v fast
    Ready Plan Ctx Framed State Map Saved SP Chain Prior Away Frames Site Locals (fun H => proj2 (Keep H))
    (fun H Pending => False_rect _ (Pending (proj1 (Keep H))))).
Qed.

(** A library that preserves all hidden rows also preserves the
    narrower set of rows that the caller needs. *)
Corollary restore w md os {rt} (a : addresses rt (output_lines os)) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v (fast : bool) :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let pop := if fast then SelectRelease.packet_bytes inner else 0 in
  let loan := if fast then lent inner else reserved entry in
  let D := snapshot md cs links c inner (registered_frame w) loan K in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 + pop = stack before ->
  chain md base cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack before <= x < stack base+8 -> ~ loan x) ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro ->
  invocation_at l site -> SelectLocalState.live w md c l before ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) = [] /\ keeps_rows (plain (fun _ => False)) (lc_mem l) m) ->
  (forall i, saved_row (lc_callers l) i -> keeps_rows K (lc_mem l) m) ->
  valid_context w F inner -> returned_at F (rebind w D) inner k v site o m fast ->
  (forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Live) ->
    object_region d (m_regions m) = Some (mkRegion d e Stack Live)) ->
  (forall h, active_frame w md os a c parent fresh (SelectRelease.released pop h v)) /\
  backed c v /\ chain md base (lc_callers l) parent v ls /\
  exists K' ro' arrays', waiting_all w md K' m ro' v (lc_callers l) ls /\ typed (projection md cs links base entry) w K' m ro' v /\
    (forall st, SelectLocalState.live w md c (SelectImportResult.resume_at l site m st) v /\
      local_roots w md c (SelectImportResult.resume_at l site m st) v K' ro') /\
    retained_world w md c m v K' ro' arrays' /\ SelectMap.mapped_slots w base K' m v /\
    lock_state w (bytes v) (tls base) = released /\ SelectRuntime.preserves w (lc_mem l) m /\
    if fast then words_on w K' m ro' inner k v o else exists body, buffer_result w K' m ro' inner v (site_result site) body o.
Proof.
  intros base lf f inner links cs F pop loan D fresh Ready Plan Ctx Framed State Map Saved SP Chain Prior Away Frames Site Locals Keep Local.
  refine (restore_scoped w md os a c l site b xs o m parent before pl rc ls K ro arrays k entry symbol v fast
    Ready Plan Ctx Framed State Map Saved SP Chain Prior Away Frames Site Locals _ _).
  - intro Has. destruct (Keep Has) as [Done Rows]. split; [exact Done|].
    exact (SelectLibraryLocals.scope_rows _ (plain (fun _ => False)) _ _ (fun _ _ h => h) (fun _ _ => Rows)).
  - destruct Frames as (Prev & Waiting & _).
    destruct (SelectLibraryLocals.older_rows _ _ _ _ _ _ _ _ _ _ _ Prev Waiting) as [Hidden _].
    exact (SelectLibraryLocals.scope_rows _ K _ _ (fun i H => proj1 (Hidden i H)) Local).
Qed.
