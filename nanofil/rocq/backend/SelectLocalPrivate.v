(** Clearing a local and writing its payload both change bytes in the
    active [[frame]]. We locate the slot that owns each changed byte
    to show that all temporary homes and saved words survive. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Located LocatedAllocation Gimso SelectRep SelectFragment SelectMoves
  SelectStack SelectReturn SelectLocalInit Amd64StaticUsesLines Amd64AuditCompiler Amd64File
  SelectDriver SelectInv SelectCopy SelectRetained.
From Backend Require SelectLocalApart SelectRuntime SelectMap SelectMapKeep SelectLocalRow SelectAuxLocal SelectAuxPrivate SelectLocalState.
Import ListNotations.
Local Open Scope Z_scope.

Lemma local_byte f pl rc x size obj root s a :
  layout_ok f pl rc x size = true -> storage rc x = Some (obj,root) ->
  SelectLocalApart.occupies s obj root a ->
  exists d, local_slot rc (allocated_placement f pl rc) d = true /\ at_slot s d <= a < at_slot s d + 8.
Proof.
  unfold layout_ok. intros Test X [Inside|Inside]; rewrite X in Test;
    rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test;
    destruct Test as [[[[[[[[[[Pos Size] Fit] Align] Order] _] _] D] R] Words] _].
  2: { now exists root. }
  set (d := ls_aux obj) in *. set (p := ls_payload obj) in *.
  set (n := ls_padded obj / 8) in *.
  assert (Pad : ls_padded obj = 8*n) by (unfold n; pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)); lia).
  destruct (Z_lt_ge_dec a (at_slot s d+8)) as [First|Later]; [exists d; split; [exact D|lia]|].
  set (offset := a - (at_slot s d+8)). set (k := offset / 8).
  assert (Index : 8*k <= offset < 8*k+8).
  { unfold k. pose proof (Z.div_mod offset 8 ltac:(lia)). pose proof (Z.mod_pos_bound offset 8 ltac:(lia)). lia. }
  assert (Range : 0 <= k < 2*n) by (unfold offset in *; lia).
  assert (Word : forall i, 0 <= i < n ->
    local_slot rc (allocated_placement f pl rc) (p-8*i) = true /\
    local_slot rc (allocated_placement f pl rc) (d-8-8*i) = true).
  { intros i Bound. apply forallb_forall with (x:=Z.to_nat i) in Words; [|apply in_seq; lia].
    rewrite Z2Nat.id in Words by lia. now apply andb_true_iff. }
  unfold offset,at_slot in *. destruct (Z_lt_ge_dec k n).
  - exists (d-8-8*k). split; [exact (proj2 (Word k ltac:(lia)))|lia].
  - exists (p-8*(k-n)). split; [exact (proj1 (Word (k-n) ltac:(lia)))|lia].
Qed.

Lemma private_update f pl rc x size obj root s st u v :
  let pm := allocated_placement f pl rc in
  layout_ok f pl rc x size = true -> storage rc x = Some (obj,root) ->
  exit_area rc s u -> body pm rc s st u ->
  (forall a, ~ SelectLocalApart.occupies s obj root a -> bytes v a = bytes u a) ->
  (forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  get_reg S64 RBP v = get_reg S64 RBP u -> stack v = stack u ->
  body pm rc s st v /\ local_bytes s u v /\
  forall n k d, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> contents s v d = contents s u d.
Proof.
  intros pm Test X Area [Homes Frame] Keep Reg BP SP.
  assert (Home : forall n k d, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> contents s v d = contents s u d).
  { intros n k d Member Occ. destruct (Homes _ _ _ Member Occ) as (_ & _ & Align & _).
    apply read_at_agree. intros i Range. cbn in Range. apply Keep. intro Inside.
    destruct (local_byte _ _ _ _ _ _ _ _ _ Test X Inside) as (e & Check & Byte).
    destruct (local_slot_ok _ _ _ _ _ Check Area) as [Slot [Free _]].
    pose proof (slot_align _ _ _ _ Slot). apply (Free n k Member).
    replace e with d; [exact Occ|]. unfold at_slot in Byte.
    pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod e 8 ltac:(lia)). lia. }
  split.
  - destruct Frame as (Base & Stack & Thread & Saved & Words). constructor.
    + intros n k h Member Occ. specialize (Homes _ _ _ Member Occ). destruct h as [r|d|]; [now rewrite Reg|now rewrite (Home _ _ _ Member Occ)|exact I].
    + unfold frame. rewrite BP,SP. split; [exact Base|]. split; [exact Stack|]. split; [exact Thread|].
      split; [intros r InR Miss; rewrite Reg; now apply Saved|].
      intros a val At. rewrite <- (Words _ _ At). apply read_at_agree. intros i Range. cbn in Range. apply Keep. intro Inside.
      destruct (local_byte _ _ _ _ _ _ _ _ _ Test X Inside) as (e & Check & Byte).
      pose proof (slot_clear _ _ _ _ (proj1 (local_slot_ok _ _ _ _ _ Check Area)) a val At). lia.
  - split; [|exact Home]. intros a Outside. apply Keep. intro Inside.
    destruct (local_byte _ _ _ _ _ _ _ _ _ Test X Inside) as (e & Check & Byte).
    destruct (proj1 (local_slot_ok _ _ _ _ _ Check Area)) as [Range _ _ _ Limit _ _ Sep].
    rewrite (frame_top _ _ _ Frame) in Outside. unfold stack_slack in Outside.
    destruct (rc_framed rc); unfold at_slot in *; [specialize (Sep eq_refl)|]; lia.
Qed.

(** A write confined to one local leaves the caller's saved words
    and the collector's heap objects intact. *)
Lemma after_private w md os {rt} (a : addresses rt (output_lines os)) c s f pl rc l st locals cs b rest j m fuel u v K ro arrays x n obj root :
  let pm := allocated_placement f pl rc in
  let next := at_inst f st locals cs b rest j m fuel in
  SelectRuntime.ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> lf_fn (lc_frame l) = f -> lc_callers l = cs ->
  active_frame w md os a c s l u -> body pm rc s st u ->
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
  active_frame w md os a c s next v /\ resident w md c next v.
Proof.
  intros pm next Ready Plan Ctx Fn CS Active Body Check X Map Bytes Reg BP SP Heap Exclude [Old Forward] Wait Origins Valid MemberF Scanned Lock Heads Alive Homes.
  pose proof (area _ _ _ _ _ _ _ _ Active) as Area. rewrite Fn in Area.
  destruct (private_update _ _ _ _ _ _ _ _ _ _ _ Check X (Area _ _ Plan Ctx) Body Bytes Reg BP SP) as (New & Private & Home).
  assert (Pm : function_placement (Abi.module_symbols md) f = pm) by (unfold function_placement; now rewrite Plan,Ctx).
  assert (After : active_frame w md os a c s next v).
  { eapply keep_frame_local; [exact Ready|exact Active| |now rewrite CS|exact Map|now rewrite Fn|exact Private].
    exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. fold pm in New. rewrite <- Pm in New. exact New. }
  split; [exact After|].
  - pose proof (outer_change _ _ _ _ (bounds_at _ _ _ _ _ _ _ _ Active) Map Private) as Change.
    specialize (Homes (private_metadata _ _ _ _ _ Ready Change)).
    exists K,ro,arrays. split; [eapply retained_change; eassumption|]. split; [exact (conj Exclude Homes)|]. split.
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
      eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact (private_metadata _ _ _ _ _ Ready Change)].
    + split.
      { destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Count). rewrite CS in Chain,Count.
        assert (Before : active md s next u).
        { exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. change (body (function_placement (Abi.module_symbols md) f) rc s st u). now rewrite Pm. }
        eapply local_callers with (l:=next); [exact Chain|exact Count| |exact Before|exact (here _ _ _ _ _ _ _ _ After)|reflexivity|reflexivity|apply same_rows|exact Private|exact (private_metadata _ _ _ _ _ Ready Change)|exact Wait].
        eapply higher_chain; [exact Chain|]. intros. apply Private. lia. }
      split.
      { pose proof (private_metadata _ _ _ _ _ Ready Change) as Meta.
        refine (local_map w md os a c s next u v u pl rc K Ready Origins Valid MemberF Plan Ctx After
          (body_frame _ _ _ _ _ Body) eq_refl Private Map (metadata_at _ _ _ _ _ _ _ _ Heap) Meta _ _ Scanned).
        { exact (SelectAuxLocal.local_arrays w md c K ro f pl rc st locals cs b rest j m fuel s u v Ready Valid MemberF Plan Ctx
            (area _ _ _ _ _ _ _ _ After _ _ Plan Ctx) (entry_aligned _ _ _ _ _ _ _ _ Active)
            (bounds_at _ _ _ _ _ _ _ _ Active) (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After))
            (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md (call_machine c) (call_machine c))) Meta Heads Alive Homes). }
        intros d (i & Range & ->) _ _ OldWord. eapply SelectMapKeep.classified_more with (K:=K) (m:=m); [exact Meta| |auto|].
        - intros y o Live Found. split; [exact Live|now exists o].
        - unfold contents. erewrite read_at_agree; [exact OldWord|]. intros byte J. apply Bytes.
          exact (proj2 (SelectLocalRow.outside_row _ _ _ _ _ _ _ s Valid MemberF Plan Ctx X) i byte Range J). }
      exact (eq_trans (proj2 (SelectRuntime.private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
Qed.
