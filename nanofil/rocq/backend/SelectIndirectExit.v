(** Both entries return directly to the instruction after the call.
    The caller recovers the same frame and the same protected slots
    before it reads either the result registers or the thread buffer. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectProjection SelectRuntime SelectFramed SelectContext SelectFramedSafety SelectImportRoots
  SelectImport SelectImportEntry SelectImportFrame SelectImportExit SelectStubRoots SelectIndirectLink.
From Backend Require SelectMapChain SelectMapOuter SelectRebind SelectAuxDelivery.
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
    holds (registered_frame w) w inner m v K ro arrays.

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

Theorem restore w md os {rt} (a : addresses rt (output_lines os)) c l site b xs o m parent before
    pl rc ls K ro arrays k entry symbol v (fast : bool) :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let inner := mkFunctionCall symbol (callee b) xs (lc_mem l) entry in
  let links := frame_link rc parent :: ls in let cs := waiting_calls l site in
  let F := import_context md c l site b k entry links K ro arrays in
  let D := snapshot md cs links c inner (registered_frame w) (reserved entry) K in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) v)) (lc_callers l) (lc_mem l) (lc_fuel l) in
  ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true ->
  active_frame w md os a c parent l before -> backed c before ->
  suspended md base (lc_callers l) parent before ls rc entry entry -> stack entry + 8 = stack before ->
  chain md base cs entry entry links -> retained_on w md c l entry K ro arrays ->
  (forall x, stack entry+8 <= x < stack base+8 -> ~ reserved entry x) ->
  valid_context w F inner -> returned_at F (rebind w D) inner k v site o m fast ->
  active_frame w md os a c parent fresh v /\ backed c v /\ chain md base (lc_callers l) parent v ls /\
  exists K' ro' arrays', typed (projection md cs links base entry) w K' m ro' v /\
    retained_world w md c m v K' ro' arrays' /\ SelectMap.mapped_slots w base K' m v /\
    lock_state w (bytes v) (tls base) = released /\
    if fast then words_on w K' m ro' inner k v o else exists body, buffer_result w K' m ro' inner v (site_result site) body o.
Proof.
  intros base lf f inner links cs F D fresh Ready Plan Ctx Framed State Map Saved SP Chain Prior Away Context Return.
  destruct Return as (K' & ro' & arrays' & (_ & Stack & BP & Regs & Top) & Child & Words & Heap & Lock & Back & Limit & [[Shape Slots] More] & Held).
  change (call_machine inner) with entry in Stack,BP,Regs,Top.
  change (outer F) with base in Limit,Shape,Slots. change (call_machine inner) with entry in Child.
  pose proof Saved as (Tail & _ & Bound & _ & _ & Thread & Head & Base & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Eq & TLS).
  pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. unfold links in Prefix.
  pose proof (proj1 (proj2 Prefix)) as NZ.
  pose proof (older_holds w md c inner cs ls (frame_link rc parent) v _ _ _ _ _ _ _
    (reserved entry) Ready High (metadata_at _ _ _ _ _ _ _ _ Prior) (outside_at _ _ _ _ _ _ _ _ Prior) Prefix Held) as Old.
  destruct Held as [Private Typed _ Survive].
  assert (Scan : SelectMap.mapped_slots w base K' m v).
  { split.
    2: { split; [exact Slots|]. refine (SelectAuxDelivery.resume_arrays w base entry K (lc_mem l) v K' m _ TLS High Survive
           (metadata_at _ _ _ _ _ _ _ _ Prior) (metadata_intact _ _ _ _ _ _ _ Heap) (proj2 (proj2 (proj2 Context))) _ More).
         unfold top_link in Top |- *. now rewrite TLS in Top. }
    refine (SelectMapOuter.returned_outer w base entry v (frame_link rc parent) ls (SelectMapChain.initial_shape _ _ _ Ready)
      (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Prior)) Prefix Survive _
      (metadata_intact _ _ _ _ _ _ _ Heap) Shape).
    unfold top_link in Top |- *. rewrite TLS in Top at 1. exact Top. }
  assert (Bytes : forall x, stack entry+8 <= x < stack base+8 -> bytes v x = bytes entry x).
  { intros x X. apply Private. right. split; [exact X|now apply Away]. }
  assert (Floor : stack v = get_reg S64 RBP v - depth rc).
  { rewrite Stack,SP,wrap_small by apply get_reg_range. rewrite BP,Base.
    destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
    destruct (body_frame _ _ _ _ _ Body) as (Frame & At & _). now rewrite At,Frame. }
  split; [exact (restored_frame w md os a c l parent before ls pl rc entry entry v State Map Back Plan Ctx Framed NZ Saved
    Bytes BP Top Regs Floor Child Thread Head Limit)|]. split; [exact Back|].
  split; [eapply chain_above; [exact Tail|intros; apply Bytes; lia]|].
  exists K',ro',arrays'. split; [intros x cap Slot; exact (Typed x cap (or_intror Slot))|].
  split; [|exact (conj Scan (conj Lock Words))].
  exists (mkLConfig lf (lc_callers l) m (lc_fuel l)). split; [reflexivity|].
  destruct Heap as [Hist Locks Caches Storage Data Apart Shadows Info].
  constructor; [exact Hist|exact Locks|exact Caches|exact Storage|exact Data| | |exact Info|exact Old].
  - exact (proj2 (SelectRebind.apart_same w _ _ _ _ _ _) Apart).
  - exact (proj2 (SelectRebind.rules_same w _ _ _ _ _ _) Shadows).
Qed.
