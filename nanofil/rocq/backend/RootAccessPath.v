(** A folded address calculation can move the IR past the current cut
    before a [[renew]]. The public call justifies the earlier check
    even though the processor reads the private frame. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Fuse Amd64Word Located LocatedAllocation
  SelectFragment SelectCompare SelectWindows SelectAccessSource SelectAccessStep SelectAccessSetup SelectLiveness
  SelectDriver SelectRenew SelectFootprint LocatedEvidence SelectHalf Amd64Checks.
From Backend Require SelectInv LocatedReplay LocatedReuse.
From Backend Require Import SelectAccessPath RootReuse.
Import ListNotations.
Local Open Scope Z_scope.

Definition reuse_at md ge l side (prior : list name) := prior_count side prior /\
  (prior <> [] -> exists c, SelectInv.program_ok md ge /\ SelectTyped.inputs_ok md c /\
    reached md ge c l /\ LocatedReplay.replay md ge c l).

Lemma replay_local md ge c l next results : SelectInv.program_ok md ge -> SelectTyped.inputs_ok md c ->
  LocatedReplay.replay md ge c l -> local_path ge (layout_of md) results l next -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & Plain & Reads & Env) [M _] Replay Path. revert Replay.
  induction Path as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. refine (OpenReplay.open_replay_member _ md ge c x y V Plain Reads Env M Old
    (OpenLocated.located_core _ _ _ _ _ Step) (Identity.persists_same _ _ Same) _ _); rewrite Same; apply Old.
Qed.

(** The preceding address calculation can change the current frame.
    The replay must justify the earlier checks at the guard itself. *)
Definition guard_at md ge l side prior := prior_count side prior /\
  (prior <> [] -> forall next, local_path ge (layout_of md) [] l next -> reuse_evidence_at md ge next).

Lemma ordinary_guard md ge l side prior : reuse_at md ge l side prior -> guard_at md ge l side prior.
Proof.
  intros [Count Earlier]. split; [exact Count|]. intros Used next Path.
  destruct (Earlier Used) as (c & Program & Ready & Run & Replay).
  destruct (replay_local _ _ _ _ _ _ Program Ready Replay Path) as (Fit & Empty & Witness).
  destruct Program as (Valid & Plain & Reads & Env).
  refine (RootReuse.current_reuse md ge next Valid Plain Reads Env _ Fit Empty _).
  - apply (reached_body md ge c next Valid Plain Reads Env (proj1 Ready)).
    destruct Run as (ticks & init & first & Neg & Start & Run). exists ticks,init,first.
    split; [exact Neg|]. split; [exact Start|]. eapply append_core; [exact Run|exact (local_run _ _ _ _ _ Path)].
  - intro Checked. destruct (Witness Checked) as (state & fuel & init & first & Start & Steps & Link & Inv).
    exists state. exact (conj Link (conj Inv (SelectTyped.bindings_inputs _ Valid ge c fuel init first Env Ready Start state Steps))).
Qed.

Definition supplies (source : Syntax.module -> genv -> lconfig -> option bound -> list name -> Prop) :=
  forall md ge l side prior, source md ge l side prior -> guard_at md ge l side prior.

(** Failure ends at the check itself. Success reaches the raw
    access with a proof of the address that the processor checked. *)
Theorem access_path_from source (proof : supplies source) ge md f st locals cs b gap locs rest j m fuel p donor d delta amount q x src y0 cap side n r al prior K ro arrays v lw :
  let lo := layout_of md in
  let pm := lo_place lo f in let addr := raw_address (index_base delta x) amount in
  let check := original_guard q d side n r al prior in
  let l := cursor f st locals cs b (prefix_code_from p donor d delta gap (check :: locs ++ rest)) j m fuel in
  source md ge l side prior -> heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  offset_value ge (view pm st) delta amount -> prepared_insts gap = [] -> prepared_insts locs = [] -> folded pm p d delta ->
  lookup p (view pm st) = Some (WPtr (mkPtr x src)) -> (delta = None -> donor = p) ->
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
  intros lo pm addr check l Evidence Heap Root Offset Gap Skip Fold Input Direct Donor Lower Exact Size Member Unique Ghost Inventory.
  destruct (proof _ _ _ _ _ Evidence) as [Count Earlier].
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
      destruct (flight_binding_from ge lo f st locals cs b (gap ++ check :: locs ++ rest) j m fuel p donor d z amount x src y0 cap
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
  assert (At : prior <> [] -> reuse_evidence_at md ge at_check) by (intro Used; exact (Earlier Used _ Reach)).
  assert (Agreement : (match side with Some bd => half_agrees bd m addr n cap r al | None => True end) /\
    inst_step ge fr m check = Some (bind_res q (Ops.checked_res result (WPtr (mkPtr addr cap))) (view pm mid) locals m)).
  { destruct side as [bd|].
    { destruct prior as [|a [|h tail]]; try discriminate.
      destruct (At ltac:(discriminate) b (locs ++ rest) j q (HalfCheck bd 0 n r al) [a] d (mkPtr addr cap)
        eq_refl eq_refl I Read) as [Safe Previous].
      apply Forall_cons_iff in Previous as [Old _]. exact (half_instruction ge fr m q d a bd n r al addr cap result Read Fits Answer Safe Old). }
    split; [exact I|]. apply (renewal_instruction ge fr m q d n r al prior addr cap result K ro arrays v lw
      Heap Root Size Read Fits Answer Count). intro Used. specialize (At Used).
    unfold check,original_guard in *. destruct prior as [|a [|h [|k tail]]]; [contradiction| | |cbn in Count; lia].
    - exact (At b (locs ++ rest) j q (Renew 0 n r al) [a] d (mkPtr addr cap) eq_refl eq_refl I Read).
    - exact (At b (locs ++ rest) j q (RenewHull 0 n r al) [a;h] d (mkPtr addr cap) eq_refl eq_refl I Read). }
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

Definition access_path_by source (proof : supplies source) ge md f st locals cs b gap locs rest j m fuel p d delta amount q x cap side n r al prior K ro arrays v lw :=
  fun reuse heap root offset skip trail fold input =>
    access_path_from source proof ge md f st locals cs b gap locs rest j m fuel p p d delta amount q x cap x cap side n r al prior K ro arrays v lw
      reuse heap root offset skip trail fold input (fun _ => eq_refl) input.

Definition access_path := access_path_by reuse_at ordinary_guard.
