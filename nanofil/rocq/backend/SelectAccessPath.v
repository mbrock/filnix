(** Adding an offset to a pointer changes the address we check.
    The [[flight]] names the donor whose [[capability]] authorizes
    the access. The donor need not supply the address. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Fuse Amd64Word Located LocatedAllocation
  SelectFragment SelectCompare SelectWindows SelectAccessSource SelectAccessStep SelectAccessSetup SelectLiveness
  SelectDriver SelectRenew SelectFootprint LocatedEvidence SelectHalf Amd64Checks.
From Backend Require SelectInv LocatedReplay LocatedReuse.
Import ListNotations.
Local Open Scope Z_scope.

Definition access_flight_from p donor d z :=
  Flight d (SelectOffset.adjust_op (fst z)) (index_args p (fst z) (snd z)) (LowerOf (Tmp donor)).
Definition access_flight p d z := Flight d (SelectOffset.adjust_op (fst z)) (index_args p (fst z) (snd z)) (LowerOf (Tmp p)).

Definition prefix_code_from p donor d delta locs tail := match delta with
  | Some z => access_flight_from p donor d z :: locs ++ tail
  | None => tail
  end.
Definition prefix_code p d delta locs tail := match delta with
  | Some z => access_flight p d z :: locs ++ tail
  | None => tail
  end.

Lemma declarations_from lead p donor d delta gap q side n r al prior locs raw trail rest :
  prepared_insts lead = [] -> prepared_insts gap = [] -> prepared_insts locs = [] -> prepared_insts trail = [] ->
  (match raw with LocalAlloc _ _ => False | _ => True end) ->
  SelectLocalPrefix.declarations (lead ++ prefix_code_from p donor d delta gap
    (original_guard q d side n r al prior :: locs ++ raw :: trail ++ rest)) = SelectLocalPrefix.declarations rest.
Proof.
  intros Lead Gap Skip Trail Plain. rewrite (skip_declarations _ _ Lead).
  destruct delta; cbn [prefix_code_from].
  1: change (SelectLocalPrefix.declarations (gap ++ original_guard q d side n r al prior :: locs ++ raw :: trail ++ rest) = SelectLocalPrefix.declarations rest);
     rewrite (skip_declarations _ _ Gap).
  all: change (SelectLocalPrefix.declarations (locs ++ raw :: trail ++ rest) = SelectLocalPrefix.declarations rest); rewrite (skip_declarations _ _ Skip).
  all: destruct raw; try contradiction; exact (skip_declarations _ _ Trail).
Qed.

Definition access_declarations lead p := declarations_from lead p p.

Definition offset_value ge env delta amount := match delta with
  | None => amount = 0
  | Some z => index_value ge env z amount end.

Definition folded pm p d (delta : option (SelectOffset.adjustment * value)) := match delta with
  | Some _ => In (d,P) (pm_temps pm) /\ (forall k, In (d,k) (pm_temps pm) -> k = P) /\
      pm_home pm d = HGhost d false /\ pm_lower pm d = HGhost d true
  | None => d = p
  end.

Lemma ghosts_trans st mid last : only_ghosts st mid -> only_ghosts mid last -> only_ghosts st last.
Proof.
  intros (A & R & S) (B & T & U). split.
  - intros h cap Cell Nonnull. destruct (B _ _ Cell Nonnull) as [src Old]. exact (A _ _ Old Nonnull).
  - split; intro i; [now rewrite T|now rewrite U].
Qed.

(** A folded addition changes the pointer before the check runs.
    We ask about earlier checks only once we reach that new address. *)
Definition reuse_at w md ge c l side (prior : list name) :=
  prior_count side prior /\ (prior <> [] ->
    SelectInv.program_ok md ge /\ SelectRuntime.ready w md c /\ reached md ge c l /\ LocatedReplay.replay md ge c l).

Lemma checked_use pm p d delta gap q side n r al prior rest b j : folded pm p d delta ->
  In p (next_uses (Exec b (prefix_code p d delta gap (original_guard q d side n r al prior :: rest)) j)).
Proof.
  destruct delta as [[[] []]|]; try solve [intros; now left | intros; right; now left]. cbn [folded]. intros ->.
  cbn [prefix_code next_uses original_guard Validate.inst_uses]. unfold Validate.value_temps.
  rewrite flat_map_app. apply in_or_app. right. now left.
Qed.

Lemma donor_use pm p donor d delta gap q side n r al prior rest b j : folded pm p d delta ->
  (delta = None -> donor = p) ->
  In donor (next_uses (Exec b (prefix_code_from p donor d delta gap (original_guard q d side n r al prior :: rest)) j)).
Proof.
  intros Fold Direct. destruct delta as [[[] []]|]; try solve [cbn; auto].
  rewrite (Direct eq_refl). exact (checked_use pm p d None gap q side n r al prior rest b j Fold).
Qed.

(** Failure ends at the check itself. Success reaches the raw
    access with a proof of the address that the processor checked. *)
Theorem access_path_from ge md f st locals cs b gap locs rest j m fuel p donor d delta amount q x source y0 cap side n r al prior w c K ro arrays v lw :
  let lo := layout_of md in
  let pm := lo_place lo f in let addr := raw_address (index_base delta x) amount in
  let check := original_guard q d side n r al prior in
  let l := cursor f st locals cs b (prefix_code_from p donor d delta gap (check :: locs ++ rest)) j m fuel in
  reuse_at w md ge c l side prior -> heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  offset_value ge (view pm st) delta amount -> prepared_insts gap = [] -> prepared_insts locs = [] -> folded pm p d delta ->
  lookup p (view pm st) = Some (WPtr (mkPtr x source)) ->
  (delta = None -> donor = p) ->
  lookup donor (view pm st) = Some (WPtr (mkPtr y0 cap)) -> st (pm_lower pm donor) = CCap cap ->
  raw_address x 0 = x -> 0 < n -> In (q,A) (pm_temps pm) ->
  (forall k, In (q,k) (pm_temps pm) -> k = A) -> pm_home pm q = HGhost q false ->
  pm_temps pm = function_temps f ->
  (match side with Some bd => half_agrees bd m addr n cap r al | None => True end) /\
  forall result, access_res m addr cap n r al = Some result ->
  match result with
  | RVal _ => exists last, local_path ge lo [] l (cursor f last locals cs b rest j m fuel) /\
      only_ghosts st last /\ lookup q (view pm last) = Some (WPtr (mkPtr addr cap))
  | RTrap why => exists last, lreachable ge lo l last /\ lc_mem last = m /\ lfinal ge lo last (Trap why) /\
      forall lower, SelectTerms.guard_operand lo last lower cap
  | RUnchecked _ => True
  end.
Proof.
  intros lo pm addr check l [Count Earlier] Heap Root Offset Gap Skip Fold Input Direct Donor Lower Exact Size Member Unique Ghost Inventory.
  assert (Answer : exists result, access_res m addr cap n r al = Some result).
  { destruct Root as [Data|[(fn & -> & _)|[(opaque & -> & _)|(k & i & -> & _)]]]; [|now eexists|now eexists|now eexists].
    destruct Data as [[Root _]|(base & obj & Found & _ & _ & -> & _)];
      [destruct Root as [|base obj Found]; [now eexists|]|];
      destruct (ro base); cbn [object_cap access_res cap_access_res]; rewrite Found; now eexists. }
  destruct Answer as [result Answer].
  assert (Prefix : exists mid, local_path ge lo [] l (cursor f mid locals cs b (check :: locs ++ rest) j m fuel) /\
    only_ghosts st mid /\ lookup d (view pm mid) = Some (WPtr (mkPtr addr cap))).
  { destruct delta as [z|].
    - destruct Fold as (D & U & H & L).
      destruct (flight_binding_from ge lo f st locals cs b (gap ++ check :: locs ++ rest) j m fuel p donor d z amount x source y0 cap
        Offset Input Donor Lower D U H L) as (mid & Step & Keep & Read).
      exists mid. split; [|now split]. eapply rt_trans; [|exact (local_locations ge lo [] f mid locals cs b gap _ j m fuel Gap)].
      apply rt_step. split; [exact Step|]. split; [reflexivity|]. split; [reflexivity|]. intros name _ [<-|[]] off Slot.
      change (pm_lower pm d = HSlot off) in Slot. congruence.
    - specialize (Direct eq_refl). subst donor. rewrite Input in Donor. injection Donor as <- <-.
      cbn [folded] in Fold. subst d. exists st. split; [apply rt_refl|].
      split; [split; [intros h a Cell _; now exists h|now split]|]. unfold addr. cbn [index_base offset_value] in Offset |- *. now rewrite Offset,Exact. }
  destruct Prefix as (mid & Reach & Keep & Read).
  assert (Fits : raw_address addr 0 = addr).
  { unfold addr,raw_address. rewrite Z.add_0_r. apply Z.mod_mod. discriminate. }
  set (at_check := cursor f mid locals cs b (check :: locs ++ rest) j m fuel).
  set (fr := frame_of lo (lc_frame at_check)).
  assert (At : prior <> [] -> reuse_evidence_at w md ge c at_check /\ SelectRuntime.ready w md c /\ reached md ge c at_check).
  { intro Used. destruct (Earlier Used) as (Program & Ready & (ticks & init & first & Neg & Start & Run) & Replay).
    pose proof (SelectInv.replay_local _ _ _ _ _ _ _ Program Ready Replay Reach) as Current.
    destruct Program as (Valid & Plain & Reads & Env).
    split; [exact (LocatedReuse.current_reuse w md ge c at_check Valid Plain Reads Env (fun _ _ _ => Current))|].
    split; [exact Ready|]. exists ticks,init,first. split; [exact Neg|]. split; [exact Start|].
    eapply append_core; [exact Run|exact (local_run _ _ _ _ _ Reach)]. }
  assert (Agreement : (match side with Some bd => half_agrees bd m addr n cap r al | None => True end) /\
    inst_step ge fr m check = Some (bind_res q (Ops.checked_res result (WPtr (mkPtr addr cap))) (view pm mid) locals m)).
  { destruct side as [bd|].
    { destruct prior as [|a [|h tail]]; try discriminate. destruct (At ltac:(discriminate)) as (Evidence & Ready & Here).
      destruct (Evidence b (locs ++ rest) j q (HalfCheck bd 0 n r al) [a] d (mkPtr addr cap)
        Ready Here eq_refl eq_refl I Read) as [Safe Previous].
      apply Forall_cons_iff in Previous as [Old _]. exact (half_instruction ge fr m q d a bd n r al addr cap result Read Fits Answer Safe Old). }
    split; [exact I|]. apply (renewal_instruction ge fr m q d n r al prior addr cap result K ro arrays v lw
      Heap Root Size Read Fits Answer Count). intro Used. destruct (At Used) as (Evidence & Ready & Here).
    unfold check,original_guard in *. destruct prior as [|a [|h [|k tail]]]; [contradiction| | |cbn in Count; lia].
    - exact (Evidence b (locs ++ rest) j q (Renew 0 n r al) [a] d (mkPtr addr cap) Ready Here eq_refl eq_refl I Read).
    - exact (Evidence b (locs ++ rest) j q (RenewHull 0 n r al) [a;h] d (mkPtr addr cap) Ready Here eq_refl eq_refl I Read). }
  destruct Agreement as [Half Agreement]. split; [exact Half|]. intros other Eq. rewrite Answer in Eq. injection Eq as <-.
  unfold check,original_guard in Agreement. cbn zeta in Agreement.
  pose proof (check_binding ge lo f mid locals cs b (locs ++ rest) j m fuel q _ _ addr cap result
    Member Unique Ghost Agreement ltac:(destruct side,prior as [|a [|h tail]]; exact I)) as Test.
  destruct result as [[]|why|why]; [| |exact I].
  2: { eexists. split; [exact (local_run _ _ _ _ _ Reach)|]. split; [reflexivity|]. split; [exact Test|].
       intros lower _. exists d,addr. split; [|exact Read].
       destruct side,prior as [|a [|h [|k tail]]]; try reflexivity; cbn in Count; lia. }
  destruct Test as (last & Step & More & Value). exists last. split.
  - eapply rt_trans; [exact Reach|]. eapply rt_trans; [|exact (local_locations ge lo [] f last locals cs b locs rest j m fuel Skip)].
    apply rt_step. split; [exact Step|]. split; [reflexivity|]. split; [reflexivity|]. intros name Class [<-|[]].
    rewrite Inventory in Unique. specialize (Unique _ Class). discriminate.
  - split; [eapply ghosts_trans; eassumption|exact Value].
Qed.

Definition access_path ge md f st locals cs b gap locs rest j m fuel p d delta amount q x cap side n r al prior w c K ro arrays v lw :=
  fun reuse heap root offset skip trail fold input =>
    access_path_from ge md f st locals cs b gap locs rest j m fuel p p d delta amount q x cap x cap side n r al prior w c K ro arrays v lw
      reuse heap root offset skip trail fold input (fun _ => eq_refl) input.
