(** A buffered call names two results. The caller's plan determines
    which words the copies read. Its allocation determines whether
    each address or integer goes to a register or a slot. The lower
    word of a pointer always goes to a slot. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectTerms SelectStack SelectCall SelectRelease
  SelectDriver SelectLet SelectInv ResultArea SelectBuffer.
From Backend Require Amd64ByteOpenLookup Amd64AllocatedDestination LocatedBindings LocatedSlots ResultRow
  SelectRuntime SelectBufferCall SelectParityItems SelectCursorItems SelectLoadForm
  SelectSavedSuspend SelectSavedReturn SelectSavedStatus SelectSavedCopies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module C := SelectSavedCopies.
Module S := SelectSavedSuspend.

Definition homes_for pm res := flat_map (fun nk => match snd nk with
  | P => [pm_home pm (fst nk);pm_lower pm (fst nk)]
  | _ => [pm_home pm (fst nk)] end) (LocatedBindings.destinations res).

(** A direct call and its definition agree on the tuple classes.
    This rules out the register convention and identifies every key
    that the emitter will pass to the copy loop. *)
Lemma shape md types g res args payload reads tag n ch :
  valid md = Some true -> In (IFunc g) md ->
  valid_inst md types (Call res (Global (fn_name g)) args) = true ->
  lower_inst (module_symbols md) payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  exists x y i j, res = CTuple [(x,i);(y,j)] /\ In ([i;j],n) ResultRow.large /\
    Abi.fast_result res = Some (Buffer n,ch).
Proof.
  intros V G Ok Lower.
  destruct (ResultRow.direct_call _ _ _ _ _ _ _ _ (fn_name g) tag (Buffer n) (fast_args args) V G Ok Lower
    ltac:(right; right; now left)) as (_ & _ & Ret & _).
  destruct (proj1 (ResultRow.large_result md g n V G) (Ret n eq_refl)) as (kinds & Fn & Row).
  assert (Fast : Abi.fast_result res = Some (Buffer n,ch)).
  { cbn [lower_inst] in Lower. destruct (call_symbol_signature _ _) as [sig|]; [|discriminate].
    destruct (direct_target _ _ _) as [target|]; [|discriminate].
    destruct (Abi.fast_result res) as [[proto channels]|]; [|discriminate].
    destruct (small_copy _ _ _ _); [discriminate|]. injection Lower. congruence. }
  pose proof (LocatedBindings.direct_signature (fn_name g) md) as Sig.
  rewrite (Amd64ByteOpenLookup.valid_member_direct _ _ V G) in Sig.
  cbn [valid_inst] in Ok. unfold func_sig in Ok. rewrite Sig in Ok.
  apply andb_prop in Ok as [Ok _]. apply andb_prop in Ok as [_ Ok]. apply andb_prop in Ok as [_ Ok].
  cbn [LocatedBindings.signature sig_ret] in Ok. rewrite Fn in Ok. unfold call_result_ok in Ok.
  apply orb_true_iff in Ok as [Bad|Ok]; [discriminate|].
  destruct res as [|d k|rs]; [discriminate Fast|discriminate Ok|].
  apply term_eqb_eq in Ok. injection Ok as Eq. rewrite <- (map_map snd eclass rs) in Eq.
  apply LocatedBindings.classes_equal in Eq. subst kinds.
  assert (Len : List.length rs = 2%nat).
  { rewrite <- (length_map snd rs). destruct Row as [E|[E|[E|[]]]]; injection E as <- _; reflexivity. }
  destruct rs as [|[x i] [|[y j] [|z zs]]]; try discriminate. exists x,y,i,j. auto.
Qed.

Section Homes.
Context {rt os} (a : addresses rt (output_lines os)) (w : SelectRuntime.world) (md : Syntax.module)
  (outer : function_call) (s : machine) (l : lconfig) (before t : machine) (pl : plan) (rc : rctx).
Let f := lf_fn (lc_frame l).
Let sy := module_symbols md.
Let pm := allocated_placement f pl rc.
Hypothesis V : valid md = Some true.
Hypothesis Member : In (IFunc f) md.
Hypothesis Plan : lower_function sy f = Some pl.
Hypothesis Alloc : allocated_context sy f pl = Some rc.
Hypothesis Ready : SelectRuntime.ready w md outer.
Hypothesis Frame : active_frame w md os a outer s l before.
Hypothesis Back : backed outer t.

Lemma slot_after d k off : In (d,k) (function_temps f) -> occupies pm d k (HSlot off) -> slot_ok rc s t off.
Proof.
  intros Def Occ. destruct (SelectInv.slots _ _ _ _ _ _ _ _ Frame _ _ d k off Plan Alloc Def Occ)
    as [Range Align Disp Low Limit Access Clear Origin]. constructor; try assumption.
  destruct (bounds_at _ _ _ _ _ _ _ _ Frame) as [High Same].
  apply all_mapped_spec. intros i I. cbn in I.
  apply (SelectBufferCall.mapped_stack w md outer Ready _ _ Back).
  unfold stack_slack,at_slot in *. lia.
Qed.

Lemma one d k : In (d,k) (temp_defs f) -> In d (materialized f (allocated_blocks pl)) ->
  (k = P \/ k = L) -> C.destination rc s t (KTmp d) (pm_home pm d) /\
  (k = P -> C.destination rc s t (KLower (KTmp d)) (pm_lower pm d)).
Proof.
  intros Def Live Kind. assert (Data : proof_class k = false) by (destruct Kind as [->| ->]; reflexivity).
  pose proof (LocatedBindings.inventory_in _ _ Def) as Inv.
  pose proof (proj1 (SelectCursorItems.saved md (Item O f pl rc Entry) V Member d k Inv Data Live)) as Kept.
  unfold SelectLoadForm.kept in Kept. cbn [fn lowered] in Kept.
  destruct (SelectParityItems.home _ _ _ _ _ _ _ V Member Plan Alloc Def Data) as [Class Place].
  split.
  - unfold pm. cbn [allocated_placement pm_home]. unfold temp_home. rewrite Kept.
    cbn [key_pm_loc]. unfold has_location in Place. destruct (nm_find d (rc_reg rc)) as [r|] eqn:Reg.
    + split; [|exact (saved_destination _ _ _ _ _ _ Alloc Reg)].
      cbn [rstore_key]. unfold temp_is_w. rewrite Reg,Class. destruct Kind as [->| ->]; reflexivity.
    + destruct (slot (rc_cx rc) (KTmp d)) as [off|] eqn:Slot; [|discriminate]. split.
      * cbn [rstore_key]. rewrite Reg. unfold slot_store,with_slot. now rewrite Slot.
      * apply (slot_after d k off Inv). left. unfold pm. cbn [allocated_placement pm_home].
        unfold temp_home. rewrite Kept. cbn [key_pm_loc]. now rewrite Reg,Slot.
  - intros ->. destruct (Amd64AllocatedDestination.selected_pointer_root _ _ _ _ _ _ V Member Plan
      (LocatedSlots.slot_context _ _ _ _ Alloc) Def) as (_ & off & Slot & _).
    unfold pm. cbn [allocated_placement pm_lower]. unfold lower_home. rewrite Kept,Slot. split.
    + cbn [rstore_key]. unfold slot_store,with_slot. now rewrite Slot.
    + apply (slot_after d P off Inv). right. split; [reflexivity|]. unfold pm.
      cbn [allocated_placement pm_lower]. unfold lower_home. now rewrite Kept,Slot.
Qed.

(** The source call contributes both names to the validator's table.
    The result action contributes the same names to the allocator's
    list of definitions, so neither name has a ghost home. *)
Theorem layout g b res args eb idx payload reads tag n ch :
  In (IFunc g) md -> In b (fn_blocks f) -> In (Call res (Global (fn_name g)) args) (b_insts b) ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi (S.actions g tag n args ch))) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  exists ks, ch = ChSlots ks /\ Forall2 (C.destination rc s t) ks (homes_for pm res) /\
    Z.of_nat (List.length (homes_for pm res)) = n.
Proof.
  intros G Block CallIn EB Emitted Lower.
  pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V Member Block)))
    _ CallIn) as Ok.
  destruct (shape _ _ _ _ _ _ _ _ _ _ V G Ok Lower) as (x & y & i & j & -> & Row & Fast).
  assert (Defs : incl [(x,i);(y,j)] (temp_defs f)).
  { intros p D. apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
    apply in_or_app. right. apply in_flat_map. eexists. split; [exact CallIn|exact D]. }
  assert (Kept : incl [x;y] (materialized f (allocated_blocks pl))).
  { intros d D. apply in_or_app. right. apply in_flat_map. exists eb. split; [exact EB|].
    apply in_or_app. right. apply in_flat_map. eexists. split; [exact Emitted|].
    destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-; injection Fast as <-; exact D. }
  assert (Kinds : (i = P \/ i = L) /\ (j = P \/ j = L)) by
    (destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-; auto).
  destruct (one x i (Defs _ (or_introl eq_refl)) (Kept _ (or_introl eq_refl)) (proj1 Kinds)) as [X XL].
  destruct (one y j (Defs _ (or_intror (or_introl eq_refl))) (Kept _ (or_intror (or_introl eq_refl)))
    (proj2 Kinds)) as [Y YL].
  destruct Row as [E|[E|[E|[]]]]; injection E as <- <- <-; injection Fast as <-.
  all: eexists; split; [reflexivity|]; split; [|reflexivity].
  all: cbn [homes_for LocatedBindings.destinations flat_map fst snd app];
    repeat (constructor; [solve [auto]|]); constructor.
Qed.
End Homes.

(** The caller saves its allocation before sending the arguments.
    The continuation now needs to establish the located return and
    the parent invariant only after the stack pointer is restored. *)
Theorem ordinary {rt os} (a : addresses rt (output_lines os)) {result : FileCall.exit_contract}
    w md outer parent c l before lf pl rc n site u ge lo post at_return t T K ro m target out
    g b res args eb idx payload reads tag ch :
  let f := lf_fn (lc_frame l) in let s := call_machine parent in let sy := module_symbols md in
  let pm := function_placement sy (lf_fn lf) in let hs := homes_for pm res in
  valid md = Some true -> In (IFunc f) md -> In (IFunc g) md ->
  In b (fn_blocks f) -> In (Call res (Global (fn_name g)) args) (b_insts b) ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi (S.actions g tag n args ch))) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  SelectRuntime.ready w md outer ->
  SelectSavedReturn.continuation w md os rt a outer parent c l before lf pl rc n (fast_args args) site u ->
  backed outer t -> reply T K ro m c n target t out ->
  SelectSavedReturn.restored md outer parent c l lf rc n (fast_args args) t ->
  (forall h k j, let y := SelectSavedStatus.checked k (released (packet n (fast_args args)) h t) in
    let z := released (buffer_bytes n) j (C.replay s t (base c+8) hs y) in
    mapped z = mapped t -> (exists ls, chain md (call_machine outer) (lc_callers l) s z ls) ->
    body pm rc s (C.install (refresh (lf_store lf) t) hs (C.cells out)) z ->
    exists next, lreachable ge lo at_return next /\ post None next z) ->
  exists ks, ch = ChSlots ks /\ fragment result a outer ge lo post
    (SelectSavedStatus.suffix rc n (fast_args args) ks) (S site) at_return t.
Proof.
  intros f s sy pm hs V Member G Block CallIn EB Emitted Lower Ready Cont Back Reply Restored Done.
  pose proof Cont as (_ & Frame & _ & Fn & _ & Plan & Alloc & _).
  destruct (layout a w md outer s l before t pl rc V Member Plan Alloc Ready Frame Back
    g b res args eb idx payload reads tag n ch G Block CallIn EB Emitted Lower) as (ks & Eq & Dest & Len).
  exists ks. split; [exact Eq|].
  refine (C.ordinary a w md outer parent c l before lf pl rc n (fast_args args) site u Ready Cont
    ge lo post at_return t ks hs T K ro m target out Back Reply Restored _ _ Done).
  all: unfold hs,pm,function_placement,sy; rewrite Fn,Plan,Alloc; assumption.
Qed.
