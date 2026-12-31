(** Clearing a local and writing its payload both change bytes in the
    active [[frame]]. We locate the slot that owns each changed byte
    to show that all temporary homes and saved words survive. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Located LocatedAllocation Gimso SelectRep SelectFragment SelectMoves
  SelectStack SelectReturn SelectLocalInit Amd64StaticUsesLines Amd64AuditCompiler Amd64File
  SelectDriver SelectInv SelectCopy SelectRetained.
From Backend Require SelectLocalApart SelectRuntime SelectMap SelectMapKeep SelectLocalRow SelectAuxLocal SelectAuxPrivate SelectLocalState.
From Backend Require Import SelectLocalPrivate.
From Backend Require RootLocalArrays RootSaved ColdOrigin ProviderRoot.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require BufferedLocalArrays.
Lemma after_private w md os {rt} (a : addresses rt (output_lines os)) c inner s f pl rc l st locals cs b rest j m fuel u v K ro arrays x n obj root :
  let pm := allocated_placement f pl rc in
  let next := at_inst f st locals cs b rest j m fuel in
  BufferedBase.setup w md c inner -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> lf_fn (lc_frame l) = f -> lc_callers l = cs ->
  active_frame w md os a inner s l u -> body pm rc s st u ->
  layout_ok f pl rc x n = true -> storage rc x = Some (obj,root) ->
  mapped v = mapped u -> (forall y, ~ SelectLocalApart.occupies s obj root y -> bytes v y = bytes u y) ->
  (forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  get_reg S64 RBP v = get_reg S64 RBP u -> stack v = stack u ->
  retained_on w md c next u K ro arrays -> excludes_locals (lc_frame next) K -> body_demands w md next u K ro ->
  suspended_demands w md c next u K ro ->
  SelectRuntime.origin_links w rt -> validated md -> In (IFunc f) md -> SelectMap.mapped_slots w (call_machine c) K m u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  SelectAuxPrivate.headers f pl rc s u -> SelectLocalState.live w md c next v ->
  (SelectRuntime.metadata_kept w u v -> SelectLocalHomes.local_homes w md c next v K ro) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros pm next Setup Plan Ctx Fn CS Active Body Check X Map Bytes Reg BP SP Heap Exclude [Old Forward] Wait Origins Valid MemberF Scanned Lock Heads Alive Homes.
  pose proof (area _ _ _ _ _ _ _ _ Active) as Area. rewrite Fn in Area.
  destruct (private_update _ _ _ _ _ _ _ _ _ _ _ Check X (Area _ _ Plan Ctx) Body Bytes Reg BP SP) as (New & Private & Home).
  assert (Pm : function_placement (Abi.module_symbols md) f = pm) by (unfold function_placement; now rewrite Plan,Ctx).
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.private_root _ _ _ _ Setup) as Parent.
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & TLS & Lim & Top & _).
  destruct (BufferedBase.limits _ _ _ Ready) as (_ & Sep & _).
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Count).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  assert (Bounds : within c s) by (split; lia).
  pose proof (outer_change _ _ _ _ Bounds Map Private) as Change.
  assert (After : active_frame w md os a inner s next v).
  { eapply keep_frame_metadata; [exact (private_metadata_by _ _ _ _ _ Preserve Change)|lia|exact Active| |now rewrite CS|exact Map|now rewrite Fn|exact Private].
    exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. fold pm in New. rewrite <- Pm in New. exact New. }
  split; [exact After|].
  - specialize (Homes (private_metadata_by _ _ _ _ _ Preserve Change)).
    exists K,ro,arrays. split; [eapply retained_change_by; eassumption|]. split; [exact (conj Exclude Homes)|]. split.
    + split.
      2: { split; [|exact (proj2 Forward)]. intros p q ptr Win d Low. cbn zeta.
           pose proof (proj1 Forward _ _ _ Win d Low) as Root.
           change (pm_lower (function_placement (Abi.module_symbols md) f) p = HSlot d) in Low. rewrite Pm in Low.
           pose proof (Home p P d (proj1 (proj2 Win)) (or_intror (conj eq_refl (eq_sym Low)))) as Word.
           rewrite BP,(proj1 (body_frame _ _ _ _ _ Body)). unfold contents,at_slot in Word.
           rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root. now rewrite Word. }
      intros y ptr Member Need Free Read d Low.
      change (pm_lower (function_placement (Abi.module_symbols md) f) y = HSlot d) in Low. rewrite Pm in Low.
      pose proof (Home y P d Member (or_intror (conj eq_refl (eq_sym Low)))) as Word.
      rewrite BP,(proj1 (body_frame _ _ _ _ _ Body)). unfold contents,at_slot in Word. unfold SelectRuntime.word_at. rewrite Word.
      rewrite <- Pm in Low. pose proof (Old y ptr Member Need Free Read d Low) as Root.
      rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root.
      eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact (private_metadata_by _ _ _ _ _ Preserve Change)].
    + split.
      { rewrite CS in Chain,Count.
        assert (Same : forall t, suspended_demands w md c next t K ro <-> suspended_demands w md inner next t K ro).
        { intros. unfold suspended_demands. cbv zeta. unfold top_link in *. now rewrite TLS,Top. }
        apply Same. apply Same in Wait.
        assert (Before : active md s next u).
        { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. change (body (function_placement (Abi.module_symbols md) f) rc s st u). now rewrite Pm. }
        eapply local_callers with (l:=next); [exact Chain|exact Count| |exact Before|exact (here _ _ _ _ _ _ _ _ After)|reflexivity|reflexivity|apply same_rows|exact Private|exact (private_metadata_by _ _ _ _ _ Preserve Change)|exact Wait].
        eapply higher_chain; [exact Chain|]. intros. apply Private. lia. }
      split.
      { pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
        refine (local_map_by w md os a c inner s next u v u pl rc K (Z.lt_le_incl _ _ Below) TLS
          (links _ _ _ _ _ _ _ _ Active) Preserve Origins Valid MemberF Plan Ctx After
          (body_frame _ _ _ _ _ Body) eq_refl Private Map (metadata_at _ _ _ _ _ _ _ _ Heap) Meta _ _ Scanned).
        { exact (BufferedLocalArrays.local_arrays w md c K ro f pl rc st locals cs b rest j m fuel s u v Ready Valid MemberF Plan Ctx
            (area _ _ _ _ _ _ _ _ After _ _ Plan Ctx) (entry_aligned _ _ _ _ _ _ _ _ Active)
            Bounds (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After)) Sep Meta Heads Alive Homes). }
        intros d (i & Range & ->) _ _ OldWord. eapply SelectMapKeep.classified_more with (K:=K) (m:=m); [exact Meta| |auto|].
        - intros y o Live Found. split; [exact Live|now exists o].
        - unfold contents. erewrite read_at_agree; [exact OldWord|]. intros byte J. apply Bytes.
          exact (proj2 (SelectLocalRow.outside_row _ _ _ _ _ _ _ s Valid MemberF Plan Ctx X) i byte Range J). }
      exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
Qed.
