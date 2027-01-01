(** A nested call returns a single or double in XMM0. The callee
    loads the value through RAX and clears the exception flag there.
    The caller reads the low lane only after it checks that flag. *)
From Backend Require BufferedMoves.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64AuditCompiler Amd64Compiled Amd64Xmm Amd64File Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectCall SelectStack SelectResult
  SelectImportLane SelectDriver SelectInv SelectRelease SelectReservation SelectSpill SelectLanes.
From Backend Require SelectRuntime SelectRetained SelectForwardTrace LocatedReplay SelectMapLocal.
From Backend Require Import SelectRouting.
From Backend Require RootSaved RootRecovery RootMoves RootCut ColdOrigin ProviderRoot ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Return.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Lemma keep_access c root s l u next v : BufferedAccess.setup w md c root -> active_frame w md os a root s l u ->
  active md s next v -> lc_callers next = lc_callers l -> mapped v = mapped u ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> local_bytes s u v -> active_frame w md os a root s next v.
Proof.
  intros Ready State Active CS Map FnEq Bytes.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Apart & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)).
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & Thread & Limit & _).
  eapply keep_frame_metadata; [|lia|exact State|exact Active|exact CS|exact Map|exact FnEq|exact Bytes].
  apply (SelectRetained.private_metadata_by _ _ _ _ _ (BufferedAccess.preserve _ _ _ (BufferedAccess.public _ _ _ _ Ready))).
  exact (outer_change c s u v ltac:(unfold within;lia) Map Bytes).
Qed.

Definition keep_private c root s l u next v setup :=
  keep_access c root s l u next v (BufferedAccess.prepared _ _ _ _ setup).

(** The exception test and the copy from XMM0 preserve the caller's
    homes. A spill can overwrite a word, so we also prove that the
    destination slot holds no live [[capability]]. *)
Lemma save_lane c root lf cs m fuel parent caller pl v t p d out :
  let pm := lo_place lo (lf_fn lf) in let next := mkLConfig (with_store lf out) cs m fuel in
  let fresh := mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel in
  SelectLocalState.live w md c next v -> program_ok md ge -> BufferedBase.setup w md c root -> SelectRuntime.origin_links w rt ->
  In (IFunc (lf_fn lf)) md -> frame_ready next -> SelectForwardWindow.vacant (lf_fn lf) (lf_at lf) ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn lf) = Some pl -> allocated_context (Abi.module_symbols md) (lf_fn lf) pl = Some caller ->
  active_frame w md os a root parent fresh t -> FixedSender.backed c t -> SelectRetained.resident w md c next v ->
  bytes t = bytes v -> mapped t = mapped v -> get_reg S64 RBP t = get_reg S64 RBP v ->
  temp_is_w caller d = false -> In (d,lane_class p) (pm_temps pm) ->
  (match nm_find d (rc_reg caller) with
   | Some r => pm_home pm d = HReg r /\ (In r callee_saved_hregs -> exists e, In (r,e) (rc_saves caller))
   | None => exists e, slot (rc_cx caller) (KTmp d) = Some e /\ pm_home pm d = HSlot e end) ->
  changes (refresh (lf_store lf) t) out (pm_home pm d) -> out (pm_home pm d) = CWord (WInt (read_lane p XMM0 t)) ->
  forall g, exists u, moves a root lo next (extracted p g t) (rstore_key caller "rax" (KTmp d)) u /\
    BufferedCut.wide_post w md os a c root next v u.
Proof.
  intros pm next fresh Alive Program Ready Origins Member Control Empty Plan Ctx State Back Roots Bytes Map BP Wide Class Home Other Cell g.
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body). cbn [fresh lc_frame with_store lf_fn lf_store] in A,B,Body.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Body' : body pm caller parent (refresh (lf_store lf) t) (extracted p g t)).
  { eapply preserve_body; [|exact Body]. split; [reflexivity|]. split; [reflexivity|].
    intros r _ Ne. unfold extracted. now rewrite get_set_reg_other. }
  unfold rstore_key. destruct (nm_find d (rc_reg caller)) as [r|] eqn:Dest.
  - destruct Home as [Home Saved]. rewrite Home in Other,Cell. rewrite Wide. eexists. split.
    + eapply decoded_move with (i:=IMov S64 (SReg RAX) (home_register r));
        [auto|destruct r; reflexivity|intros; discriminate|reflexivity].
    + split; [exact Back|]. split.
      * exists parent. split; [|intros x Away; exact (f_equal (fun b => b x) Bytes)].
        eapply keep_private; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros x Away; reflexivity].
        exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        refine (register_write pm caller parent _ _ out r (get_reg S64 RAX (extracted p g t)) Body' Other _ Saved).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word.
      * split.
        -- eapply RootRecovery.register_roots; [|exact Roots|intros b E; now elim (proj2 (proj2 (proj2 Control)) b None)|exact Bytes|exact Map|destruct r,p; exact BP].
           exact (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready)).
        -- unfold SelectLocalState.live,SelectLocalState.installed_at,SelectLocalState.uninstalled_at.
           match goal with |- context[get_reg S64 RBP ?machine] =>
             assert (Base : get_reg S64 RBP machine = get_reg S64 RBP v) by (destruct r,p; exact BP);
             assert (Same : bytes machine = bytes v) by exact Bytes; now rewrite Base,Same end.
  - destruct Home as (e & At & Home). rewrite Home in Other,Cell.
    assert (Good : slot_ok caller parent t e).
    { assert (Eq : pm = allocated_placement (lf_fn lf) pl caller).
      { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
      rewrite Eq in Class,Home. exact (slots _ _ _ _ _ _ _ _ State pl caller d _ e Plan Ctx Class (or_introl (eq_sym Home))). }
    unfold slot_store,with_slot. rewrite At. eexists. split.
    + exact (save_slot a root lo next parent (bounds_at _ _ _ _ _ _ _ _ State) caller (extracted p g t) e "rax" RAX eq_refl
        ltac:(destruct Good; constructor; assumption) ltac:(destruct p; exact (proj1 Frame))).
    + split; [exact Back|].
      assert (Current : active_frame w md os a root parent next
        (set_bytes (write_at S64 (bytes t) (at_slot parent e) (get_reg S64 RAX (extracted p g t))) (extracted p g t))).
      { eapply keep_private; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|exact (private_slot _ _ _ _ _ Good Frame)].
        exists pl,caller. split; [exact Plan|]. split; [exact Ctx|].
        refine (spill pm caller parent _ _ out e (get_reg S64 RAX (extracted p g t)) Body' Other _
          (slot_range _ _ _ _ Good) (slot_align _ _ _ _ Good) (slot_clear _ _ _ _ Good)).
        rewrite Cell,wrap_small by apply get_reg_range. now rewrite extracted_word. }
      split.
      { exists parent. split; [exact Current|]. intros x Away. rewrite <- Bytes. apply (private_slot _ _ _ _ _ Good Frame).
        unfold top_link. now rewrite Bytes. }
      eapply BufferedMoves.adapter_scalar_roots with (z:=get_reg S64 RAX (extracted p g t));
        [exact Alive|exact Ready|exact Control|exact Empty|exact Roots|exact Plan|exact Ctx|exact Current|exact Frame|exact Good| |exact Bytes|exact Map|exact BP|reflexivity|exact Origins|exact Program|exact Member|exists d,(lane_class p); auto].
      change (forall cap, out (HSlot e) <> CCap cap). rewrite Cell. discriminate.
Qed.
End Return.
